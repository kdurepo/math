#!/usr/bin/env bash
set -euo pipefail
PIN=7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a
ROOT=$(git -C "${1:-.}" rev-parse --show-toplevel)
MODE=${2:-full}
OUT=${3:-$HOME/busy-eth-minimal}
HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
[[ "$MODE" == fast || "$MODE" == full ]] || { echo 'Use fast or full' >&2; exit 2; }
[[ -f "$HERE/BusyETH.lean" ]] || { echo 'Place BusyETH.lean next to this script' >&2; exit 2; }
git -C "$ROOT" cat-file -e "$PIN^{commit}" || git -C "$ROOT" fetch --depth=1 https://github.com/openai/math.git "$PIN"
mkdir -p "$OUT"
python3 - "$ROOT" "$PIN" "$OUT" "$MODE" "$HERE/BusyETH.lean" <<'PY'
from pathlib import Path
import re, subprocess, sys
root, pin, output, mode, busy = sys.argv[1:]
out = Path(output).resolve()
source = Path(busy).read_text()
def original(path):
    return subprocess.check_output(['git', '-C', root, 'show', f'{pin}:lean/{path}'], text=True)
(out/'lean-toolchain').write_text(original('lean-toolchain'))
config = original('lakefile.lean')
mathlib = re.search(r'require mathlib from git\s+"([^"]+)"\s+@\s+"([0-9a-f]{40})"', config)
if not mathlib:
    raise SystemExit('Could not identify pinned Mathlib dependency')
(out/'lakefile.lean').write_text(f'''import Lake
open Lake DSL
package BusyETHMinimal where
  leanOptions := #[⟨`autoImplicit, false⟩]
require mathlib from git "{mathlib[1]}" @ "{mathlib[2]}"
@[default_target] lean_lib OAI
''')
final = 'OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.Final'
sat = 'OAI.Algorithms.SubexponentialSAT.SAT'
start = sat if mode == 'fast' else final
pending = [start]
seen = set()
external = set()
while pending:
    mod = pending.pop()
    if mod in seen:
        continue
    path = mod.replace('.', '/') + '.lean'
    content = original(path)
    dest = out / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(content)
    seen.add(mod)
    for line in content.splitlines():
        match = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$', line)
        if match:
            for name in match[1].split('--',1)[0].split():
                if not re.fullmatch(r'[A-Za-z_][\w.]*', name):
                    continue
                if name.startswith('OAI.'):
                    pending.append(name)
                else:
                    external.add(name)
if mode == 'fast':
    marker = '-- All n: same upstream machine'
    if marker not in source:
        raise SystemExit('Unexpected BusyETH.lean layout')
    source = source.split(marker, 1)[0].replace(final, sat, 1)
    source += '''\n#print axioms count_preservation
#print axioms exact_decision
end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.BusyETH
'''
    name = 'BusyETHFast.lean'
else:
    name = 'BusyETH.lean'
(out/name).write_text(source)
print(f'{mode}: {len(seen)} upstream OAI modules copied from {pin}', flush=True)
print('External imports:', flush=True)
print('\n'.join(sorted(external)), flush=True)
PY
cd "$OUT"
if [[ ! -f lake-manifest.json ]]; then lake update; fi
lake exe cache get
if [[ "$MODE" == fast ]]; then
  lake build OAI.Algorithms.SubexponentialSAT.SAT
  lake env lean BusyETHFast.lean
  echo 'FAST: normalization proofs only; no ETH backend verification.'
else
  lake build OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.Final
  lake env lean BusyETH.lean
  echo 'FULL: Lean proof check completed; not an executable SAT benchmark.'
fi
