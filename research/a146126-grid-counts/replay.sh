#!/usr/bin/env bash
set -eu
src="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cd "$src"
export LEAN_PATH="$out:$LEAN_PATH"
for mod in Grow Good Marking Balance Recurrence Residual TwiceLog BoardCoefficient WindowMultiplicity GridRecurrence PairFilter; do
  lean -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -o "$out/$mod.olean" "$mod.lean"
done
