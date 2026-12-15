"""Check all eight partial bounds and their auxiliary calculations offline.

Use Python 3.12 and NumPy 2.2.6. The endpoints imported from the literature
are recorded alongside the computed bounds. They are not rederived here.
"""
from pathlib import Path
from fractions import Fraction as F
import subprocess,sys,json,time
base=Path(__file__).resolve().parent
targets={'animals/polycubes':('6.5542',None),'animals/polyhexes':('4.8049',None),
         'animals/polyiamonds':('2.8578','3.6107186'),'charge':(None,'0.9111'),
         'contact':('1.5517',None),'oriented':('0.636893',None),
         'cubic/bond':('0.2113',None),'cubic/site':('0.2522',None)}
for folder,(lower,upper) in targets.items():
    path=base/folder
    start=time.monotonic()
    out=json.loads(subprocess.check_output([sys.executable,'-I','-B','run.py'],cwd=path))
    if out!=json.loads((path/'claim.json').read_text()):raise ValueError(folder)
    a,b=map(F,out['interval'])
    if a>b or (lower and a<=F(lower)) or (upper and b>=F(upper)):
        raise ArithmeticError(folder)
    print(folder,out['interval'],'passed in',round(time.monotonic()-start,1),'seconds',flush=True)
for check in ['animals/audit.py','cubic/audit.py','oriented/check.py','contact/check.py','charge/check.py']:
    subprocess.run([sys.executable,'-B',check],cwd=base,check=True)
print("PASS: eight partial-bound calculations and five auxiliary checks.",flush=True)
