#!/usr/bin/env bash
# Reproduces .github/workflows/lefttosolve-lean-verify.yml locally.
#
#   FC_DIR=~/formal-conjectures bash lefttosolve/tools/check.sh main
#   FC_DIR=~/formal-conjectures bash lefttosolve/tools/check.sh support
#   FC_DIR=~/formal-conjectures bash lefttosolve/tools/check.sh all
#
# FC_DIR must be a checkout of google-deepmind/formal-conjectures at
# 9097e2f90e66d2f6244209cb1c07f7120d17ec53 whose `lake build
# FormalConjectures.Millennium.PvsNP` has already run.
#
# What it does, in order:
#   1. static gate  : lefttosolve/tools/lint.py on exactly what Lean will read
#                     (`#print` / `#eval` diagnostic lines stripped)
#   2. compile      : lake env lean on that artifact plus the axiom audit tail
#   3. audit        : every listed declaration must depend on axioms inside
#                     [propext, Classical.choice, Quot.sound] only, and the
#                     output must contain no `sorryAx` and no Lean error.
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$ROOT"
FC=${FC_DIR:-${RUNNER_TEMP:-/tmp}/formal-conjectures}
WORK=${WORK_DIR:-${RUNNER_TEMP:-/tmp}/lefttosolve-verify}
mkdir -p "$WORK"

AUDIT_MAIN=(
  MatrixBellmanFord.zero_exact
  MatrixBellmanFord.clause_implications
  MatrixBellmanFord.triple_implications
  MatrixBellmanFord.potential_telescopes
  MatrixBellmanFord.relaxation_preserves
  MatrixBellmanFord.all_sources_cost
  MatrixBellmanFord.example_sat
  MatrixBellmanFord.sat_transport
  MatrixBellmanFord.composed_cost
  MatrixBellmanFord.EdgeGraph.relax_apply_self
  MatrixBellmanFord.EdgeGraph.relax_self_sat
  MatrixBellmanFord.EdgeGraph.relax_preserves
  MatrixBellmanFord.EdgeGraph.relaxAll_le
  MatrixBellmanFord.EdgeGraph.walk_bound
  MatrixBellmanFord.EdgeGraph.walk_satVal
  MatrixBellmanFord.EdgeGraph.no_negative_cycle
  MatrixBellmanFord.EdgeGraph.fixpoint_sat
  MatrixBellmanFord.EdgeGraph.passes_length
  MatrixBellmanFord.EdgeGraph.encodeDC_sat_iff
  MatrixBellmanFord.EdgeGraph.bf_and_fw_cost
  MatrixBellmanFord.TwoSAT.Clause.sat_iff_edges
  MatrixBellmanFord.TwoSAT.mem_implEdges
  MatrixBellmanFord.TwoSAT.implEdges_length
  MatrixBellmanFord.TwoSAT.formula_iff_edges
  MatrixBellmanFord.TwoSAT.sat_imp_walk
  MatrixBellmanFord.TwoSAT.unsat_of_complement_walks
  MatrixBellmanFord.TwoSAT.sat_imp_consistent
  MatrixBellmanFord.Floyd.step_closed
  MatrixBellmanFord.Floyd.closed_potential
  MatrixBellmanFord.Floyd.run_le
  MatrixBellmanFord.Floyd.triple_loop_cost
  IntegratedResearch.conditional_disproof_projected_certificate
  IntegratedResearch.conditional_disproof_positive_conditions
  IntegratedResearch.conditional_disproof_summary
  IntegratedResearch.official_target_iff_certificate
  IntegratedResearch.positive_conditions_iff_certificate
  StructuralPNP.PNP_FROM_PROJECTED_CERTIFICATE
  StructuralPNP.forbidden_overlap_recurrence
  StructuralPNP.forbidden_intersection_exact
  StructuralPNP.forbidden_union_exact
  StructuralPNP.forbidden_vertex_exact
  StructuralPNP.existence_iff_noncoverage
  StructuralPNP.connected_remaining_inter
  StructuralPNP.connected_overlap_count_exact
  StructuralPNP.connected_region_count_exact
  StructuralPNP.connected_hybrid_count_exact
  StructuralPNP.connected_hybrid_decision_exact
  StructuralPNP.connected_independent_free_count
  ConnectedReduction.encoded_clause_exact
  ConnectedReduction.encoded_cnf_exact
  ConnectedReduction.connected_reduced_count_decision
  ConnectedReduction.connected_reduced_exact
  ConnectedReduction.connected_uniform_positive
  ConnectedReduction.connected_uniform_equality
  ConnectedReduction.connected_official_bridge
  ConnectedReduction.connected_uniform_of_equality
  ConnectedReduction.connected_uniform_iff_official
)

strip_diag() {
  # Drop diagnostic commands: they only print, and the gate refuses #print/#eval.
  grep -vE '^[[:space:]]*#(print|eval)[[:space:]]' "$1" || true
}

assemble() {  # $1 = output, $2.. = inputs in order
  local out=$1; shift
  : > "$out"
  local f
  for f in "$@"; do
    if [ ! -f "$f" ]; then echo "check.sh: missing input $f" >&2; return 1; fi
    strip_diag "$f" >> "$out"
    printf '\n' >> "$out"
  done
}

audit_tail() {  # $1 = output, $2.. = declaration names
  local out=$1; shift
  : > "$out"
  local n
  for n in "$@"; do printf '#print axioms %s\n' "$n" >> "$out"; done
}

run_lean() {  # $1 = file, $2 = log
  ( cd "$FC" && lake env lean "$1" ) > "$2" 2>&1 || true
}

audit_log() {  # $1 = log, $2 = label, $3.. = names
  python3 - "$@" <<'PY'
import re, sys
log, label, names = sys.argv[1], sys.argv[2], sys.argv[3:]
text = open(log, encoding="utf-8", errors="replace").read()
errors = [l for l in text.splitlines() if re.search(r"\berror\b", l)]
if errors:
    print("FAIL %s: Lean reported errors" % label)
    for l in errors[:40]:
        print("   " + l)
    sys.exit(1)
if "sorryAx" in text:
    print("FAIL %s: sorryAx appears in the axiom audit" % label)
    sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
ok = True
for n in names:
    m = re.search(r"(?m)^'" + re.escape(n) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", text)
    if not m:
        print("FAIL %s: no axiom line for %s" % (label, n))
        ok = False
        continue
    ax = {x.strip() for x in (m.group(1) or "").split(",") if x.strip()}
    extra = ax - allowed
    print(("PASS " if not extra else "FAIL ") + "%s %s -> [%s]" % (label, n, ", ".join(sorted(ax))))
    if extra:
        ok = False
sys.exit(0 if ok else 1)
PY
}

need_fc() {
  if [ ! -d "$FC/.git" ]; then
    echo "check.sh: no formal-conjectures checkout at $FC (set FC_DIR)" >&2
    echo "          git clone https://github.com/google-deepmind/formal-conjectures $FC" >&2
    echo "          git -C $FC checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53" >&2
    echo "          (cd $FC && lake exe cache get && lake build FormalConjectures.Millennium.PvsNP)" >&2
    exit 2
  fi
}

run_main() {
  need_fc
  local art="$WORK/PvsNP.lean" audit="$WORK/PvsNP-audit.lean"
  local audited="$WORK/PvsNP-audited.lean" log="$WORK/pvsnp-lean.txt"
  local -a sources=()
  while IFS= read -r line; do
    case "$line" in ''|'#'*) continue;; esac
    sources+=("$line")
  done < lefttosolve/sources.txt

  assemble "$art" "${sources[@]}"
  echo "== static gate =="
  python3 -I lefttosolve/tools/lint.py "$art" --mode pvsnp
  audit_tail "$audit" "${AUDIT_MAIN[@]}"
  cat "$art" "$audit" > "$audited"
  echo "== compile + axiom audit =="
  run_lean "$audited" "$log"
  audit_log "$log" PvsNP "${AUDIT_MAIN[@]}"
  echo "== evidence: $log =="
}

run_support() {
  need_fc
  local f name
  for f in lefttosolve/support/*.lean; do
    name=$(basename "$f" .lean)
    local art="$WORK/$name.lean" audit="$WORK/$name-audit.lean"
    local audited="$WORK/$name-audited.lean" log="$WORK/$name-lean.txt"
    case "$name" in
      StrongReductionAuto)
        local -a names=(StrongReduction.strongReduce_sat StrongReduction.strongReduce_ladder
                        StrongReduction.unitChain_residual_le StrongReduction.unitChain_size_le
                        StrongReduction.unitChain_unconditional_poly) ;;
      HotSATReduction)
        local -a names=(StrongReduction.strongReduce_sat StrongReduction.unitChain_satisfiable
                        StrongReduction.costPath StrongReduction.unitChain_restricted_poly) ;;
      Erdos64Probe)
        local -a names=(Erdos64Probe.probe_four Erdos64Probe.petersen_min_degree
                        Erdos64Probe.petersen_no_four_cycle Erdos64Probe.petersen_eight_cycle) ;;
      *)
        echo "check.sh: no audit list for support file $name" >&2; return 1 ;;
    esac
    assemble "$art" "$f"
    echo "== static gate: $name =="
    python3 -I lefttosolve/tools/lint.py "$art" --mode core
    audit_tail "$audit" "${names[@]}"
    cat "$art" "$audit" > "$audited"
    echo "== compile + axiom audit: $name =="
    run_lean "$audited" "$log"
    audit_log "$log" "$name" "${names[@]}"
    echo "== evidence: $log =="
    grep -E "depends on axioms|does not depend on any axioms" "$log" || true
  done
}

case "${1:-all}" in
  main) run_main ;;
  support) run_support ;;
  all) run_main; run_support ;;
  *) echo "usage: check.sh [main|support|all]" >&2; exit 2 ;;
esac
