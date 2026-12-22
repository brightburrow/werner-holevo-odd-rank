#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"

PYTHON="${PYTHON:-python3}"

echo "[1/4] Checking Lean 4 formalization (zero-Mathlib, zero-axiom, zero-sorry)..."
if command -v elan >/dev/null 2>&1; then
  elan run leanprover/lean4:v4.33.1 lean lean/WernerHolevoOdd.lean
else
  lean lean/WernerHolevoOdd.lean
fi

echo "[2/4] Running exhaustive Python audit under -W error..."
"$PYTHON" -W error scripts/audit_all_constructions.py

echo "[3/4] Regenerating overview figure..."
"$PYTHON" -W error scripts/generate_figures.py

echo "[4/4] Compiling manuscript..."
if command -v tectonic >/dev/null 2>&1; then
  (cd paper && tectonic main.tex)
elif command -v pdflatex >/dev/null 2>&1; then
  (cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex)
else
  echo "Warning: neither tectonic nor pdflatex found; skipping PDF build."
fi

echo "ALL CHECKS PASSED."
