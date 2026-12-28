#!/usr/bin/env bash
# Verification loop for the modular Lean development.
#
# NOTE: `lake build` works here again (it was broken in an earlier session; the
# failure was a stale `.lake` state).  Prefer
#       lake build            # what the editor's Lean LSP runs
# and use this script only for the per-module error/sorry tally.
# It compiles the modules in dependency order, writing each `.olean` into
# `.lake/build/lib/lean/` (which `lake env` puts on LEAN_PATH).  Run from `lean/`.
#
# Usage:  ./check.sh          (all modules)
#         ./check.sh Sigma    (only modules whose name matches)
set -u
cd "$(dirname "$0")"

LAKE=/home/aditya/.elan/bin/lake
LIB=".lake/build/lib/lean"
mkdir -p "$LIB/Erdos470"

# dependency order
MODULES=(Defs Sigma Parity QuasiMiss Fringe Regime2 CentreBridge CentreNecessity BatchSeed ThmR BatchCentre Esymm Assembly AssemblyT2 TopScale TinyLeaves Discharge Sunit74 Disjoint BhvLoc Rmax71 TopJ Base47 ShiftChain Pres L42Cells2 Wiring Rmid71 Cap276 TopShift Final Trichotomy L42A2Rest Rmid71D Base47Prime GendHseg Strip4477 Pres4 PresTails PmaxInst KsumHpre ResidueCore L42A2Rest3 GrowthM GrowthM2 Powerful4 ThreeStrip F2Plug T4Char BoundaryN FamSlack FamSlackBracket FitExc PowGe5 BaseEnum BaseEnumAlt GendCentre F1Gen T4CharAlt MidMix H5Restructure FitExcAlt FamCondFull Rmid71D2 EnumProp StepCost53 StepCost53b StepCost53c StepCost53d StepCost53e StepCost53f1 StepCost53f2 StepCost53f3 StepCost53f4 StepCost53f5 StepCost53f6 StepCost53f7 StepCost53f8 StepCost53g StepCost53h0 StepCost53h1 StepCost53h2 StepCost53h3 StepCost53h4 StepCost53h5 StepCost53h6 StepCost53h7 StepCost53h8 StepCost53h9 StepCost53h10 StepCost53h11 StepCost53h12 StepCost53h13 StepCost53h14 StepCost53h15 StepCost53h16 StepCost53h17 StepCost53h18 StepCost53h19 StepCost53h20 StepCost53h21 StepCost53h21b StepCost53h21c StepCost53h21d StepCost53h21e StepCost53h22 StepCost53h23 StepCost53h24 StepCost53h25 StepCost53h25b StepCost53h25c StepCost53h25d StepCost53h26 Delta1QD ExactSumFinal FamApp StarFin WindowGrid0 WindowGrid1 WindowGrid2 WindowGrid3 WindowGrid4 WindowGrid5 WindowGrid6 WindowGrid7 CheckerPrime CheckerPrimeFull FinalAssembly Cores0 Cores1 Cores2 Cores3 Cores4 Cores5 Cores6 Cores7 Cores8 Cores9 Cores10 Cores11 Cores12_1 Cores13 Cores14 Cores15 Cores16 Cores17 Cores18 Cores19_1 Cores19_2 Cores19_3 Cores19_4 Cores19_5 Cores19_6 Cores20 Cores21 Cores22 Cores23 Cores24 Cores25 Cores26 Cores27 Cores28 Cores29 Cores30 Cores31 Cores32 Cores33 Cores34 FinalFitExc F1F2 F2Rec AdaptiveTop GrowthN KsumStep TwoPrime Rmid71DTail L42A2Rest2 Regime1Base Omega3 Omega4 Lifting Slack Lemma42 MasterEq BetaA1 Qprime L42A2 StripBeta L42A1Bal L42Bal2 PrimDiv PrimForcing L42Next Mirror Rmid RmidBase RmidResid JumpA1 SeedEmergence Rmax RmaxLift Margin1 L42Cells Vacuity T4 T4Tiny T4Leaves Main Contradiction)

filter="${1:-}"
fail=0
total_sorry=0
for m in "${MODULES[@]}"; do
  [ -z "$filter" ] || [[ "$m" == *"$filter"* ]] || continue
  src="Erdos470/$m.lean"
  echo "=== $src"
  out=$(timeout 900 "$LAKE" env lean -o "$LIB/Erdos470/$m.olean" "$src" 2>&1)
  errs=$(printf '%s\n' "$out" | grep -c "error")
  sry=$(printf '%s\n' "$out" | grep -c "declaration uses \`sorry\`")
  printf '%s\n' "$out" | grep -E "error|declaration uses" | head -20
  echo "    errors: $errs   sorries: $sry"
  total_sorry=$((total_sorry + sry))
  [ "$errs" = "0" ] || fail=1
done

# root module
if [ -z "$filter" ] || [[ "Root" == *"$filter"* ]]; then
  echo "=== Erdos470.lean"
  out=$(timeout 900 "$LAKE" env lean -o "$LIB/Erdos470.olean" Erdos470.lean 2>&1)
  errs=$(printf '%s\n' "$out" | grep -c "error")
  sry=$(printf '%s\n' "$out" | grep -c "declaration uses \`sorry\`")
  printf '%s\n' "$out" | grep -E "error|declaration uses" | head -20
  echo "    errors: $errs   sorries: $sry"
  total_sorry=$((total_sorry + sry))
  [ "$errs" = "0" ] || fail=1
fi

echo
echo "total open declarations (sorry): $total_sorry"
exit $fail
