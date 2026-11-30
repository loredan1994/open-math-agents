#!/bin/zsh
set -eu
here=${0:A:h}
: ${OMA_FC:?Set OMA_FC to the pinned formal-conjectures checkout.}
cd "$OMA_FC"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
libs=$(lake env printenv LEAN_PATH)
cd "$here/Standalone"
export LEAN_PATH="$PWD:$libs"
lean --version
lean -o OMAStatements/S_mo_290487.olean OMAStatements/S_mo_290487.lean
lean -o Unrefined.olean Unrefined.lean
lean Audit.lean
