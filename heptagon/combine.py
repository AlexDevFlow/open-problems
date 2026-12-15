"""Combine the proof modules in dependency order for a clean kernel replay."""
from pathlib import Path
import sys
root = Path(__file__).parent
order = 'Mass Moment Centroid Curve Angular Energy Rotation Comparison Taylor Regular Cyclic Ordered Force SevenBody Cartesian'.split()
seen = {'Mathlib'}
out = ['import Mathlib', '']
for name in order:
    lines = (root / f'{name}.lean').read_text().splitlines()
    out.append(f'/- {name}.lean -/')
    for line in lines:
        if line.startswith('import '):
            assert line.split()[1] in seen
        else:
            out.append(line)
    seen.add(name)
    out.append('')
dest = Path(sys.argv[1]) if len(sys.argv)>1 else root / 'Heptagon.lean'
dest.write_text('\n'.join(out))
