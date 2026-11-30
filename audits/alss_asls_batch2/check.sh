#!/bin/sh
set -eu
upstream=$1
lean=$2
root=$(cd "$(dirname "$0")/../.." && pwd)
modules=$(mktemp -d)
trap 'rm -rf "$modules"' EXIT
export LEAN_PATH="$modules"
(cd "$upstream/lean" && "$lean" -o "$modules/LangtonsAntArithRefinement.olean" LangtonsAntArithRefinement.lean)
cd "$root/lean"
for module in SixSlotResidues SixSlotMixedMask SixSlotStoreStamp SixSlotSingleMarkerMul SixSlotMarkerRegression; do
  "$lean" -DwarningAsError=true -o "$modules/$module.olean" "$module.lean"
done
cd "$root/upstream-checks/six-slot-store"
"$lean" -DwarningAsError=true SingleMarkerBridge.lean
