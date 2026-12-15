#!/bin/sh
set -eu
cd "$(dirname "$0")"
pandoc README.md -f markdown+tex_math_dollars -t latex -o body.tex
tectonic --keep-logs heptagon.tex
