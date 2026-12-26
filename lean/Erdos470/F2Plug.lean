import Erdos470.F2Rec
import Erdos470.Trichotomy
import Erdos470.F1F2

/-! Wave-12 W12-H plug-in: F2 (wave11 recursion) into Trichotomy's `w8F2`.

Exact statement forms (verified by grep/read):
- `Trichotomy.lean:344-345`
  `def w8F2 : Prop := ∀ {D : ℕ}, 100000000 < D → Odd D →
     (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 23) → sigma D + 1 = 2 * D → False`
- `F2Rec.lean:1324-1325`
  `theorem w11_f2_recursion {D : ℕ} (hbig : 100000000 < D) (hodd : Odd D)
     (hpmax : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 23) (hσD : sigma D + 1 = 2 * D) : False`

The forms are *identical* (same Nat equation `sigma D + 1 = 2 * D`, not
`sigma D = 2 * D - 1` over ℤ). Hence the adapter is definitional application;
no omega/linarith conversion is needed for `w8F2` itself. For the
`sigma D = 2 * D - 1` (Nat subtraction) phrasing we additionally reprove the
adapter via `w11_f2_of_sigma_eq_sub_one` / omega from `hbig`.

`w11_f2_recursion` itself cites `w9_support_mem_twelve` (F1F2.lean:770):
12 supports, exponents even ≥ 2. That recursion is integrated and is NOT
redone here.

Headline assembly: the corrected trichotomy discharge is
`w9_Rmax71_forall_corr (hF1 : w8F1) (hF2 : w8F2) (hLift : w9LiftHypCorr)
(hStep : w9StepCostHypCorr) ...` (F1F2.lean:464-469). The uncorrected
`w8_Rmax71_forall` (Trichotomy.lean:503) takes the FALSE Props `w8LiftHyp` /
`w8StepCostHyp` (disproved in F1F2.lean §1-2, replaced by the Corr versions),
so the meaningful plug-in is into `w9_Rmax71_forall_corr`. We also give the
literal `w8_Rmax71_forall` application for completeness, flagged as such.

Remaining hypotheses after plugging F2: `w8F1`, `w9LiftHypCorr`,
`w9StepCostHypCorr` only. ZERO sorry, no native_decide. -/

namespace Erdos470

/-- **Adapter (headline F2 plug)**: Trichotomy's `w8F2` from wave-11's
`w11_f2_recursion`. Statement forms match exactly, so this is direct
application. -/
theorem w12_w8F2_of_w11 : w8F2 :=
  fun hbig hodd hpmax hσD => w11_f2_recursion hbig hodd hpmax hσD

/-- Alias with the exact name requested (`w12_w8F2 : w8F2`). -/
theorem w12_w8F2 : w8F2 := w12_w8F2_of_w11

/-- `sigma D = 2 * D - 1` (Nat subtraction) phrasing, for matching any
statement stated in that form. Conversion is `omega` (`D > 10^8` gives
`2 * D ≥ 1`, so Nat subtraction agrees with `sigma D + 1 = 2 * D`). -/
theorem w12_no_sigma_eq_twoD_sub_one {D : ℕ} (hbig : 100000000 < D) (hodd : Odd D)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 23) (hσD : sigma D = 2 * D - 1) : False :=
  w11_f2_of_sigma_eq_sub_one hbig hodd hpmax hσD

/-- Same, proved directly from `w12_w8F2` by omega on the equation
(shows the two phrasings are interconvertible at `D > 10^8`). -/
theorem w12_no_sigma_eq_twoD_sub_one' {D : ℕ} (hbig : 100000000 < D) (hodd : Odd D)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 23) (hσD : sigma D = 2 * D - 1) : False :=
  w12_w8F2 hbig hodd hpmax (by omega)

/-- **Headline plug: Rmax71 modulo F1 + the two corrected Props only.**
F2 is discharged unconditionally by `w12_w8F2`; apply the integrated
corrected assembly `w9_Rmax71_forall_corr`. -/
theorem w12_Rmax71_forall (hF1 : w8F1)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    71 ≤ slack M D :=
  w9_Rmax71_forall_corr hF1 w12_w8F2 hLift hStep hM hodd hpmax hD h47 hDq
    hIlo hIhi

/-- `Psi'_M(D) ≥ 2D + 47` form of the plug (corrected assembly). -/
theorem w12_Psi_ge_twoD_add_47 (hF1 : w8F1)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    2 * D + 47 ≤ Psi M (D + 1) := by
  have h := w12_Rmax71_forall hF1 hLift hStep hM hodd hpmax hD h47 hDq hIlo hIhi
  have hz := w8_Psi_ge_of_slack71 h
  exact_mod_cast hz

/-- Literal application to the original (uncorrected) `w8_Rmax71_forall`.
NOTE: `w8LiftHyp` / `w8StepCostHyp` are FALSE as stated (F1F2.lean §1-2:
counterexamples with `M = D`); this is included only to record that the F2
slot of `w8_Rmax71_forall` is now dischargeable. The usable headline is
`w12_Rmax71_forall` above, via `w9_Rmax71_forall_corr`. -/
theorem w12_Rmax71_forall_w8 (hF1 : w8F1)
    (hLift : w8LiftHyp) (hStep : w8StepCostHyp) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    71 ≤ slack M D :=
  w8_Rmax71_forall hF1 w12_w8F2 hLift hStep hM hodd hpmax hD h47 hDq hIlo hIhi

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 6 printed theorems standard-3 only. -/
