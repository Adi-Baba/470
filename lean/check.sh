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
MODULES=(Defs Sigma Parity QuasiMiss Fringe Regime2 Regime1Base Omega3 Omega4 Lifting Lemma42 Main Contradiction)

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
