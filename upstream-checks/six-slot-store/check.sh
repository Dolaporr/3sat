#!/bin/sh
set -eu
upstream=$(cd "${1:?supply the pinned upstream checkout}" && pwd)
test "$(git -C "$upstream" rev-parse HEAD)" = ad930a1143146fc5b3d5acd822425d61b4aff4d2
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$here/../.." && pwd)
modules=$(mktemp -d)
trap 'rm -rf "$modules"' EXIT
export LEAN_PATH="$modules"
(cd "$upstream/lean" && lean -o "$modules/LangtonsAntArithRefinement.olean" LangtonsAntArithRefinement.lean)
(cd "$project/lean" &&
  lean -o "$modules/SixSlotResidues.olean" SixSlotResidues.lean &&
  lean -o "$modules/SixSlotSingleMarkerMul.olean" SixSlotSingleMarkerMul.lean)
(cd "$here" && lean SingleMarkerBridge.lean)
