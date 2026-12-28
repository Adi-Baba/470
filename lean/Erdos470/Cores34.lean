import Erdos470.Cores21
import Erdos470.CheckerPrimeFull
import Erdos470.Cores33
import Mathlib.Tactic

namespace Erdos470


/-!
# Wave19_03: the six Checker′ primed tuple cores (CheckerPrimeFull §6/§11)

* `w18MidTupleGapA'_f/B'_f` — from GAP-REPLAY (`w19Gap1000PrimeA/B_proved`,
  `wave19_03_gap1000.lean`: replayed h7–h25 leaves in size-free `D/1000`
  form at tuples) + B-MID (`w19BMIDPrimeA/B_proved`, `wave19_03_bmidA/B.lean`:
  family-excess route, math wave18_14 §5), via CheckerPrimeFull's own
  `w18MidTupleGapA'_f_of_components`/`...B'...`.
* `w18MidTupleWindowA'_f/B'_f` — WINDOW-GRID components
  (`w19WindowGridPrimeA/B_proved`, `wave19_03_windowA/B.lean`: excess
  routes — missing-prime excess-at-`r` with exact B-values, PV-full
  excess prime, one threshold-vacuous shape; math wave18_19 §1–§3),
  via `w18MidTupleWindowA'_f_of_grid`/`...B'...`.
* `w18MidTupleDelta1A'_f/B'_f` — tuple Δ=1 sentinel
  (`w19Delta1TuplePrimeA/B_proved` in `wave19_03_helpers.lean`; the
  integrated FinalAssembly discharges these independently).

Headline consequence: `w21_w8FitExc_of_checkerprime_f` modulo exactly
`w18ExactSumCoreR_cpf` and `w17DeltaWindowQ` (both discharged in the
integrated tree per FinalAssembly); with those, `w8FitExc` is
unconditional modulo the integrated tree's own discharge proofs.
-/


open Finset

theorem w19MidTupleGapA'_proved : w18MidTupleGapA'_f :=
  w18MidTupleGapA'_f_of_components w19Gap1000PrimeA_proved w19BMIDPrimeA_proved

theorem w19MidTupleGapB'_proved : w18MidTupleGapB'_f :=
  w18MidTupleGapB'_f_of_components w19Gap1000PrimeB_proved w19BMIDPrimeB_proved

theorem w19MidTupleWindowA'_proved : w18MidTupleWindowA'_f :=
  w18MidTupleWindowA'_f_of_grid w19WindowGridPrimeA_proved

theorem w19MidTupleWindowB'_proved : w18MidTupleWindowB'_f :=
  w18MidTupleWindowB'_f_of_grid w19WindowGridPrimeB_proved

theorem w19MidTupleDelta1A'_proved : w18MidTupleDelta1A'_f :=
  w18Delta1TupleA'_of_tuple w19Delta1TuplePrimeA_proved

theorem w19MidTupleDelta1B'_proved : w18MidTupleDelta1B'_f :=
  w18Delta1TupleB'_of_tuple w19Delta1TuplePrimeB_proved

/-- Headline modulo exactly the two integrated residuals
(`w18ExactSumCoreR_cpf`, `w17DeltaWindowQ`), via CheckerPrimeFull
`w21_w8FitExc_of_cores`. -/
theorem w19_w8FitExc_of_cores_replay (hliftcore : w18ExactSumCoreR_cpf)
    (hwindowQ : w17DeltaWindowQ) : w8FitExc :=
  w21_w8FitExc_of_cores hliftcore
    w19MidTupleGapA'_proved w19MidTupleWindowA'_proved w19MidTupleDelta1A'_proved
    w19MidTupleGapB'_proved w19MidTupleWindowB'_proved w19MidTupleDelta1B'_proved
    hwindowQ

end Erdos470
