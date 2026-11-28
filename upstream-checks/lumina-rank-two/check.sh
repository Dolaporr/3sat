#!/usr/bin/env bash
# Usage: bash check.sh /path/to/mathlib-at-the-pinned-commit
set -euo pipefail

mathlib=$(cd "${1:?pass the Mathlib checkout directory}" && pwd)
sources=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$sources/../.." && pwd)
expected_mathlib=0df444a360eaa60ab8c11dca51a86af692955474
test "$(git -C "$mathlib" rev-parse HEAD)" = "$expected_mathlib"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT

upstream=7b767c50338aa96ea4de366c9ad25de4127a2669
gh api "repos/LuminaBench/solved-conjectures/contents/solves/rank-two-prime-power/Proof.lean?ref=$upstream" \
  --jq .content | base64 -d > "$build/RankTwo.lean"
(cd "$build" && sha256sum -c <<< 'd43866697e97b92c1579ab9a6bfa96c7cb1fd27b09a22da167888c3f2395a155  RankTwo.lean')

cd "$mathlib"
mapfile -t imports < <(sed -n 's/^import //p' "$build/RankTwo.lean")
lake exe cache get "${imports[@]}"
cp "$root/lean/UnreadModularPins.lean" "$build/"
for unit in PinCertificates LocalParityPackets ParityPacketInduction TwoParityCertificates SharpTwoParityExample; do
  cp "$sources/$unit.lean" "$build/"
done
for unit in RankTwo UnreadModularPins PinCertificates LocalParityPackets ParityPacketInduction TwoParityCertificates SharpTwoParityExample; do
  LEAN_PATH="$build" lake env lean -DwarningAsError=true --root="$build" \
    -o "$build/$unit.olean" "$build/$unit.lean"
done
