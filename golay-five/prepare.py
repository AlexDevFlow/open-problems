"""Validate the three published seeds and write inputs for edit.cpp."""
import argparse
import hashlib
from pathlib import Path
import re
from zipfile import ZipFile

SHA256 = "4f24d639d4198a0fa87981e86833297d63bddd79f802e821d1c48cb93810e70f"
SEEDS = {"golay_43cx_depth6_a.qasm": (43, 6),
         "golay_43cx_depth6_b.qasm": (43, 6),
         "golay_45cx_depth5.qasm": (45, 5)}


def prepare(src, expected):
    h, layers = [], []
    depth = [0] * 23
    for line in src.splitlines():
        if line.startswith("h "):
            h.append(int(re.findall(r"\d+", line)[0]))
        if line.startswith("cx "):
            a, b = map(int, re.findall(r"\d+", line))
            d = max(depth[a], depth[b])
            if d == len(layers):
                layers.append([])
            layers[d].append((a, b))
            depth[a] = depth[b] = d + 1
    if len(h) != 11 or len(set(h)) != 11 or (sum(map(len, layers)), len(layers)) != expected:
        raise ValueError("Unexpected seed dimensions")

    code = [1 << i for i in h]
    lines = [" ".join(map(str, h))]
    for d, layer in enumerate(layers):
        for a, b in layer:
            code = [x ^ (((x >> a) & 1) << b) for x in code]
            lines.append(f"{d} {a} {b}")
    g = sum(1 << i for i in [0, 2, 4, 5, 6, 10, 11])
    if any((x & (g << j)).bit_count() % 2 for x in code for j in range(12)):
        raise ValueError("Golay parity check failed")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="Supplement ZIP from Zenodo 24938991")
    archive = parser.parse_args().archive
    if hashlib.sha256(archive.read_bytes()).hexdigest() != SHA256:
        raise SystemExit("Expected the original supplement with SHA-256 " + SHA256)
    out = Path(__file__).resolve().parent / "inputs"
    out.mkdir(exist_ok=True)
    with ZipFile(archive) as z:
        for name, dims in SEEDS.items():
            data = prepare(z.read("supplement/" + name).decode(), dims)
            (out / (name + ".in")).write_text(data)
            print(name, "passed")
