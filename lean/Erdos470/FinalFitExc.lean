import Erdos470.FinalAssembly
import Erdos470.Cores34
import Mathlib.Tactic

/-!
# H2 closure: `w8FitExc` unconditional

Assembly: `FinalAssembly.w22_w8FitExc_of_gap_window` (FinalAssembly.lean:333)
modulo the four primed tuple cores, discharged by the cores formalization
(`Cores34`: `w19MidTuple{Gap,Window}{A,B}'_proved`, scratch wave19_03).
CoreR and DeltaWindowQ hypotheses of the CheckerPrimeFull headline are
discharged inside FinalAssembly (StarFin + WindowGrid7 transports).
-/

namespace Erdos470

/-- **H2 (`w8FitExc`) — UNCONDITIONAL.** -/
theorem w23_w8FitExc : w8FitExc :=
  w22_w8FitExc_of_gap_window
    w19MidTupleGapA'_proved w19MidTupleWindowA'_proved
    w19MidTupleGapB'_proved w19MidTupleWindowB'_proved

end Erdos470
