"""Compile and run the complete local proof. Requires GMP and C++17."""
import os
from pathlib import Path
import subprocess
import tempfile
from endpoint import verify

base = Path(__file__).resolve().parent
flags = []
for prefix in ['/opt/homebrew/opt/gmp','/usr/local/opt/gmp']:
    if (Path(prefix)/'include/gmpxx.h').exists():
        flags = ['-I'+prefix+'/include','-L'+prefix+'/lib']
        break
with tempfile.TemporaryDirectory() as work:
    app = Path(work)/'validate'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',*flags,
                    str(base/'validate.cpp'),'-lgmpxx','-lgmp','-o',app],check=True)
    log = subprocess.check_output([app],text=True)
    verify(log)
    print(log.splitlines()[-1])
