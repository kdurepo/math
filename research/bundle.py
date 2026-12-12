"""Assemble a local checker input. Never submit or inject proof placeholders."""
from pathlib import Path
import sys

def body(path):
    return '\n'.join(line for line in Path(path).read_text().splitlines()
                     if not line.startswith(('import ', 'public import ', '#print axioms ', 'module'))
                     and line != '@[expose] public section')

target = Path('proofs/ComplexityTheory.P_ne_NP.lean')
source = target.read_text()
if 'import PSubsetNP' in source:
    source = '\n'.join([
        'import Mathlib', 'import FormalConjectures.Millennium.PvsNP',
        'import FormalConjecturesForMathlib.Computability.Complexity',
        '-- PSubsetNP from AItoBit/p-subset-np @ beaeee15c37af6efac518426e117861c00ff3acc',
        'section Certificate', body(sys.argv[1]), 'end Certificate',
        body('BusyETHCompose.lean'), body(target)])
if 'theorem OMA.disproof' not in source:
    raise ValueError('missing disproof target')
Path(sys.argv[2]).write_text(source+'\n')
