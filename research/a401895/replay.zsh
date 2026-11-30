#!/bin/zsh
set -eu
here=${0:A:h}
: ${OMA_FC:?Set OMA_FC to the pinned formal-conjectures checkout and add elan to PATH.}
cd "$OMA_FC"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
libs=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$here:$here/carry:$here/smallcuts:$libs"
for mod in TilingBounds TilingFilter TilingWords ExactTile DeepComplete Flags FourthBlock DeepWord; do
  lean -M 7000 -o "$here/$mod.olean" "$here/$mod.lean"
done
for file in "$here"/DeepCert*.lean "$here"/DeepHeads.lean "$here"/NearTiling.lean "$here"/NearWords.lean "$here"/OneExtra.lean "$here"/smallcuts/SmallCore.lean "$here"/smallcuts/SmallWord.lean "$here"/smallcuts/SmallCert*.lean "$here"/smallcuts/SmallCuts.lean "$here"/smallcuts/AllCuts.lean "$here"/smallcuts/PhysicalCuts.lean "$here"/carry/FiberBound.lean "$here"/carry/WordBridge.lean "$here"/carry/Overlap.lean; do
  lean -M 7000 -o "${file%.lean}.olean" "$file"
done
