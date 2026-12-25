#!/bin/bash
# export.sh SOURCE MODULE OUT root,root,... : the slices the bridge scripts take, from SOURCE/MODULE.lean over Mathlib
# v4.36.0: OUT-full.wxf with the proofs, and OUT-statements.wxf with the theorems as axioms. OUT-tables and OUT-olean
# hold what is made on the way.
#     export.sh $BRIDGE CompositionCount ccs PureMath.CompositionCount.source_eq,PureMath.CompositionCount₂.source_eq
#     export.sh $BRIDGE MultisetCoefficient mcs Nat.multichoose_eq
#     DEPENDS=$BRIDGE/IntegerConversion export.sh $BRIDGE CongruentQ cq PureMath.CongruentQ.of_remainder,...
# BRIDGE is formal/bridge in PureMath's repository, by its absolute path: it has the Lean files for PureMathBridge's scripts and
# all they import. DEPENDS names the modules MODULE imports, in order, each by its absolute path, or as FOLDER/MODULE beside
# this file. LEANEXPORT names the executable compiled from Native/export/leanexport.c.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); source=$(cd "$1" && pwd); module=$2; out=$3; roots=$4
mkdir -p "$(dirname "$out")"; out=$(cd "$(dirname "$out")" && pwd)/$(basename "$out")
mkdir -p "$out-olean"
cd "${MATHLIB:-$HOME/Library/Wolfram/ApplicationData/LeanLink/Mathlib/v4.36.0}"
export BRIDGE_OLEAN="$out-olean"
for m in ${DEPENDS:-} "$source/$module"; do
    case $m in /*) ;; *) m=$here/$m ;; esac
    BRIDGE_SOURCE=${m%/*} BRIDGE_MODULE=${m##*/} lake env sh -c 'LEAN_PATH="$LEAN_PATH:$BRIDGE_OLEAN" lean -R "$BRIDGE_SOURCE" -o "$BRIDGE_OLEAN/$BRIDGE_MODULE.olean" "$BRIDGE_SOURCE/$BRIDGE_MODULE.lean"'
done
BRIDGE_MODULE=$module BRIDGE_ROOTS=${roots//,/ } lake env sh -c 'LEAN_PATH="$LEAN_PATH:$BRIDGE_OLEAN" leanexport "$BRIDGE_MODULE" -- $BRIDGE_ROOTS' | "$LEANEXPORT" convert "$out-tables"
"$LEANEXPORT" slice "$out-tables" "$out-statements.wxf" --axiomatize-theorems "$roots"
"$LEANEXPORT" slice "$out-tables" "$out-full.wxf" "$roots"
