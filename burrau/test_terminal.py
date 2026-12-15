"""Regression checks that deliberately spoil each class of terminal hypothesis."""
from pathlib import Path
import re
from endpoint import verify

record = Path(__file__).with_name("certificate.log").read_text()
verify(record)
for label,broken in [
        ("time", re.sub(r"tick=\d+", "tick=1",record)),
        ("position radius",re.sub(r"E=\d+", "E="+str(2**360),record)),
        ("velocity radius",re.sub(r"F=\d+", "F="+str(2**360),record)),
        ("radial direction", re.sub(r"v=(-?\d+)",lambda m:"v="+str(-int(m[1])),record)),
        ("orbital handedness",re.sub(r"axis 1 q=(-?\d+) v=(-?\d+)",
            lambda m:f"axis 1 q={-int(m[1])} v={-int(m[2])}",record)),
        ("missing body",re.sub(r"body 3 axis 0 .*","",record))]:
    try:
        verify(broken)
    except (ValueError,ArithmeticError):
        print("Rejected",label)
    else:
        raise AssertionError(label)
