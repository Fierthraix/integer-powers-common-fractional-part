#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
export LOCAL_BUILD=$(mktemp -d build/fresh.XXXXXX)
echo "Fresh build $LOCAL_BUILD"
bash lean.sh --version | grep 'version 4.36.0,'
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b' -- *.lean; then
  exit 1
fi
for f in Conjugates PowerRatio PowerModuli ThreePowers IntegralDifferences MixedRatio MixedUniqueness MixedDegree MixedReduction CubicSign Signature Shape Candidates GapPairs Coordinates Inside Outside PrimitiveList Necessity PairsExist Classification BaseRoots AllBases; do
  echo "$f.lean"
  bash lean.sh -o "$LOCAL_BUILD/$f.olean" "$f.lean"
done
bash lean.sh Audit.lean > "$LOCAL_BUILD/axioms.txt"
python3 -I -B audit.py "$LOCAL_BUILD/axioms.txt"
if [[ -e axioms.txt ]]; then cmp axioms.txt "$LOCAL_BUILD/axioms.txt"; fi
bash lean.sh Examples.lean > "$LOCAL_BUILD/examples.txt"
cmp examples.txt "$LOCAL_BUILD/examples.txt"
echo "Axiom and example checks passed."
