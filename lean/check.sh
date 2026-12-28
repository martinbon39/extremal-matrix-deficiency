#!/usr/bin/env bash
# Clean build of our files, axioms of the final theorems, kernel replay of every module.
# Run `lake exe cache get` first. Usage: ./check.sh > build.log 2>&1
set -euo pipefail
cd "$(dirname "$0")"
echo '$ rm -rf .lake/build && lake build'
rm -rf .lake/build
time lake build --no-ansi -v | grep -E 'Built ExtremalDeficiency|warning|error|Build completed'
echo; echo '$ lake env lean Axioms.lean'
lake env lean Axioms.lean
# One module per run: leanchecker 4.36.0 segfaults when given several, also on Mathlib modules.
for m in Statement Basic Game Extension Family Main FormalPapers; do
  echo; echo "\$ lake env leanchecker ExtremalDeficiency.$m"
  lake env leanchecker "ExtremalDeficiency.$m"
  echo "ok"
done
