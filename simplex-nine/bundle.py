"""Build the standalone Lean proof."""
from pathlib import Path
from generate import render

root = Path(__file__).resolve().parent
pid = 'monostable-homogeneous-simplex-dimension-nine'
statement = (root / 'Statement.lean').read_text()
proof = statement
parts = ['Matrix','Energy','Trees','Cases','Geometry','Main']
for part in parts:
    source = (root / (part + '.lean')).read_text() if part != 'Cases' else '\n'.join(render())
    proof += '\n' + '\n'.join(line for line in source.splitlines() if not line.startswith('import ')) + '\n'
assert 'theorem main : ¬ monostableExists' in proof
path = root / 'physics' / 'proofs' / (pid + '.lean')
path.parent.mkdir(parents=True, exist_ok=True)
path.write_text(proof)
print(path.relative_to(root), path.stat().st_size)
