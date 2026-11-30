#!/bin/zsh
set -eu
here=${0:A:h}
: ${OMA_FC:?Set OMA_FC to the pinned formal-conjectures checkout.}
cd "$OMA_FC"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
libs=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$here:$libs"
cd "$here"
for m in Statement Common HannaSomosShift Obstruction Residue Denominator Parity SecondBlock SecondOdd SecondRational SecondDyadic DyadicWeights SecondFamily ParityBlock ParityTree ParityNumerator ParityWeighted ParityImpulse ParityNormalize ParityAggregate ParityTail ParityDigits ParityCorrection ParityRootWeight ParityCriterion ParityZeros ModEightRational EvenFamily BinaryDigits; do
  lean -o "$m.olean" "$m.lean"
done
