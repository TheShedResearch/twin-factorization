#!/usr/bin/env bash
# Run in project A root after copying new files into its Rev4Core subdirectory.
# Requires pinned Lean on PATH and compiled Mathlib dependencies under .lake/packages.
set -euo pipefail
lean --version
mkdir -p .review-check/Rev4Core
export LEAN_PATH="$PWD/.review-check:$(printf '%s:' "$PWD"/.lake/packages/*/.lake/build/lib/lean)"
for m in Weighted MultiTwin DivAll PRank ReviewRank ReviewDivisorRank ReviewGrid ReviewDivisorGrid ReviewGrowth; do
  echo "Checking $m"
  lean -o ".review-check/Rev4Core/$m.olean" "Rev4Core/$m.lean"
done
lean Rev4Core/ReviewAxioms.lean
