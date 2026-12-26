import Erdos470.F2Plug
import Erdos470.Final
import Erdos470.GrowthM2
import Erdos470.Rmid71DTail
import Mathlib.Tactic

/-! Wave-16 W16-B: (Rmid71-D) e>10^8 branch + margin47 assembly
⇒ `w8FitMain` modulo `w8F1 + w9LiftHypCorr + w9StepCostHypCorr` and ONE
named enumeration Prop `w16RmidEnumProp`, mirroring wave-12's
`w12_Rmax71_forall` (F2Plug.lean:63).

Exact target (`Final.lean:257-262`, `w8FitMain`): three components
(1) Rmax71 Ψ′-form `2D+47 ≤ Psi M (D+1)` for `276 < D < q`, `D ∣ M`;
(2) (Rmid71*) `71 ≤ slack M e + q·Psi M (e/q+1)` for `e ∣ M`, `q ≤ e ≤ M`, `47 < e`;
(3) margin47 `w606Margin47 M q`.

What is proved here (no enumeration reproved, nothing hidden):
* **e>10^8 branch, q-free** (`w16_slack71_gt_1e8`): at `D > 10^8`, `D ∣ M`,
  `slack M D ≥ 71` (i.e. `Ψ'_M(D) ≥ 2D+47`) follows from the q-free
  lift-base / step-data inputs `w16MidLiftBase` / `w16MidStepData` — the
  exact conclusion shapes of `w9LiftHypCorr` / `w9StepCostHypCorr`
  WITHOUT their `D < q` context (which is precisely what blocks the
  mid-range `q ≤ D` application of `w12_Rmax71_forall`). Proof: lift case
  by integrated `w508_Psi_ge_twoD_add_47_lift` (RmaxLift) at the cofactor
  base (`Cap276` check is inside the base input, cf. F1F2 §4); residual
  case by Trichotomy §3 assembly (`w8_residual_of_stepdata`,
  `w8_exceptional_large/small`), whose gap arithmetic at `D > 10^8` is
  exactly the `Rmid71DTail` tail table re-exported below
  (`w903_excess_53/74/116/137/179/1910/2312/2915`, `w903_excess_mono`,
  `w903_47_over_1e8`); the `sigma D + 1 = 2D` subcase by the integrated
  `w12_w8F2`.
* **margin47 assembly** (`w16_margin47_of_enum`): at `e ∣ M`, `e < M`,
  `47 < qe`: if `q ≤ e` then `Ψ'_M(e) ≥ 2e+47` (enum slices below) gives
  margin via integrated `w112_margin47_point_of_direct` (GrowthM2);
  if `e < q` it is the named small-e slice of the enum Prop
  (integrated `Margin1` gives only `+2`, wave11_04_growthM2.md:55-56).
* Component (1) is `w12_Rmax71_forall` (F1 + LiftCorr + StepCorr, F2
  discharged) converted `slack ≥ 71 ⇒ Ψ′ ≥ 2D+47` (`w8_Psi_ge_of_slack71`).

The ONE named enum Prop `w16RmidEnumProp` (finite slicings not
kernel-decided here; shapes verbatim from wave8#01 / wave11_04 reports):
(Ecap)  Ψ′≥2e+47 at proper `q ≤ e ≤ 1081` — T0/cap enumeration
        (`w112Direct71Cap` shape, GrowthM2.lean:61; Cap276's
        `w7_slack71_of_le_276` needs `D < q`, does not cover `q ≤ e`);
(Edfs)  Ψ′≥2e+47 at proper `1081 < e ≤ 10^8` — wave8#01 pattern DFS
        (`wave8_01_Rmid71D.md` §2-3 via `Rmid71D.direct71_of_Psi_ge`;
        `w112Direct71Large` restricted to `≤ 10^8`);
(Elarge) q-free lift-base/step-data at proper `10^8 < e` — the mid-range
        analogue of the two corrected Props (wave9_03 tail gap inputs;
        consumed by the proved `w16_slack71_gt_1e8`);
(Etop)  the `e = M` point of (Rmid71*) (Ψ′ hypotheses are non-top only,
        GrowthM2.lean:34-36);
(EmarginSmall) margin47 point at `e < q` (Margin1-shaped slice).

ZERO sorry, no native_decide. -/

namespace Erdos470

/-! ## 1. q-free mid-range data shapes (HypCorr conclusions, no `D < q`) -/

/-- **q-free lift base** at `D`: some prime `p ∣ D` with cofactor
`d_p < 12p` and cofactor Ψ′ base `2d_p+47 ≤ Ψ'_{A}(d_p)`. Exact conclusion
shape of `w9LiftHypCorr` (F1F2.lean:375-377) minus the `D < q` context. -/
def w16MidLiftBase (M D : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p ∧
    2 * ((w8Cofactor D p : ℕ) : ℤ) + 47
      ≤ (Psi (w8Cofactor M p) (w8Cofactor D p + 1) : ℤ)

/-- **q-free step data** at `D`: exact conclusion shape of
`w9StepCostHypCorr` (F1F2.lean:386-400) minus the `D < q` context. -/
def w16MidStepData (M D : ℕ) : Prop :=
  ((∃ (T : Finset ℕ) (x c : ℕ → ℝ),
      (∀ i ∈ T, -1 < x i) ∧ (∀ i ∈ T, 0 ≤ c i) ∧
      (∀ i ∈ T, (41 / 20) * (D : ℝ) * x i ≤ c i) ∧
      Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ))
        ≤ ∑ i ∈ T, Real.log (1 + x i) ∧
      (∑ i ∈ T, c i) ≤ (Psi M (D + 1) : ℝ) - (sigma D : ℝ) ∧
      (∃ i ∈ T, (2 / 3 : ℝ) ≤ x i * c i))
    ∨ ((57 / 50 : ℝ) ≤ ((I D : ℚ) : ℝ) ∧
        2 * (D : ℝ) * (Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)))
          + (D : ℝ) * (3 * ((I D : ℚ) : ℝ) - 11 / 3)
          ≤ (Psi M (D + 1) : ℝ) - (sigma D : ℝ))
    ∨ (((w508Imin : ℝ)) ≤ ((I D : ℚ) : ℝ) ∧
        (12 / 5) * (D : ℝ) * (Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)))
          - (4 / 5) * (D : ℝ) + 3 * (D : ℝ) * (((I D : ℚ) : ℝ) - 1)
          ≤ (Psi M (D + 1) : ℝ) - (sigma D : ℝ)))

/-! ## 2. The e>10^8 branch: q-free lift / residual / trichotomy -/

/-- **Lift case at `D > 10^8`, q-free**: cofactor base ⇒ `slack M D ≥ 71`
via integrated `w508_Psi_ge_twoD_add_47_lift` (body of
`w9_lift_of_liftCorr`, F1F2.lean:410-423, without the `D < q` context). -/
theorem w16_lift71_of_midBase {M D : ℕ} (hM : M ≠ 0) (hD : D ∣ M) (hD0 : 0 < D)
    (hbase : w16MidLiftBase M D) : 71 ≤ slack M D := by
  obtain ⟨p, hp, _hpD, _hdlt, hbase⟩ := hbase
  obtain ⟨A, a, d, i, hA, hpA, hMeq, hDeq, hia, hdEq, hAEq⟩ :=
    w8_decomp hM (Nat.ne_of_gt hD0) hp hD
  rw [← hdEq, ← hAEq] at hbase
  have h := w508_Psi_ge_twoD_add_47_lift hA hp hpA hia hbase
  rw [hMeq, hDeq]
  unfold slack
  linarith [h]

/-- **Residual case at `D > 10^8`, q-free**: step data ⇒ `slack M D ≥ 71`
via Trichotomy §3 (`w8_residual_of_stepdata`, `w8_exceptional_large`,
`w8_exceptional_small`; body of `w9_residual_of_stepCorr`,
F1F2.lean:425-459, without the `D < q` context). The `41/20` mu-gap
arithmetic discharged at `D > 10^8` is the `Rmid71DTail` tail table
(`w903_excess_*`, re-exported in §3 below). -/
theorem w16_residual71_of_midStep {M D : ℕ} (_hD : D ∣ M) (hD0 : 0 < D)
    (hDgt : 100000000 < D) (hStepData : w16MidStepData M D) :
    71 ≤ slack M D := by
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hσge : D ≤ sigma D := by
    unfold sigma
    exact Finset.single_le_sum (fun e _ => Nat.zero_le e)
      (Nat.mem_divisors.mpr ⟨dvd_refl D, Nat.ne_of_gt hD0⟩)
  have hσposN : 0 < sigma D := by omega
  have hIeq : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
    unfold I; push_cast; ring
  have hIpos : (0 : ℝ) < ((I D : ℚ) : ℝ) := by
    rw [hIeq]
    exact div_pos (by exact_mod_cast hσposN) hDposR
  have hΔeq : (2 * (D : ℝ) - (sigma D : ℝ))
      = (D : ℝ) * (2 - ((I D : ℚ) : ℝ)) := by
    rw [hIeq]; field_simp
  have hDgtR : (100000000 : ℝ) < (D : ℝ) := by exact_mod_cast hDgt
  unfold w16MidStepData at hStepData
  rcases hStepData with hdata | hlarge | hsmall
  · obtain ⟨T, x, c, hx1, hcnn, hmu, hlogsum, hsumc, hstep⟩ := hdata
    have hresR := w8_residual_of_stepdata (D := (D : ℝ)) (I := ((I D : ℚ) : ℝ))
      (C := (Psi M (D + 1) : ℝ) - (sigma D : ℝ))
      (Δ := 2 * (D : ℝ) - (sigma D : ℝ)) T x c hDgtR hIpos hΔeq
      hx1 hcnn hmu hlogsum hsumc hstep
    exact w8_slack71_of_real rfl rfl hresR
  · obtain ⟨hI57, hdef⟩ := hlarge
    have hresR := w8_exceptional_large hDgtR hI57 hdef
    exact w8_slack71_of_real rfl (hΔeq.symm) hresR
  · obtain ⟨hImin, hdef⟩ := hsmall
    have hresR := w8_exceptional_small hDgtR hImin hdef
    exact w8_slack71_of_real rfl (hΔeq.symm) hresR

/-- **(Rmid71-D) e>10^8 branch, q-free trichotomy**: `D > 10^8`, `D ∣ M`,
`M` odd, `pmax ≤ 23`, `I M < 2`, and the q-free lift/step inputs at `D`
(in both trichotomy cases) imply `71 ≤ slack M D`, i.e.
`Ψ'_M(D) ≥ 2D + 47`. This is the mid-range (`q ≤ D`) analogue of
`w12_Rmax71_forall`: the only difference is that the lift/step inputs are
taken q-free (`w16MidLiftBase` / `w16MidStepData`, slice (Elarge) of
`w16RmidEnumProp` below) instead of from `w9LiftHypCorr` /
`w9StepCostHypCorr` at a `D < q` context. The `sigma D + 1 = 2D` subcase
is the integrated F2 (`w12_w8F2`, wave-12 plug via `w11_f2_recursion`). -/
theorem w16_slack71_gt_1e8 {M D : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23) (hD : D ∣ M)
    (hDgt : 100000000 < D) (hIhi : I M < 2)
    (hlift : w8LiftCase D → w16MidLiftBase M D)
    (hstep : w8ResidualCase D → w16MidStepData M D) :
    71 ≤ slack M D := by
  have hD0 : 0 < D := by omega
  rcases w8_lift_or_residual D with hl | hr
  · exact w16_lift71_of_midBase hM hD hD0 (hlift hl)
  · by_cases hσ2 : sigma D + 2 ≤ 2 * D
    · exact w16_residual71_of_midStep hD hD0 hDgt (hstep hr)
    · exfalso
      have hσ := w8_sigma_lt_twoD hM hD hD0 hIhi
      have hσeq : sigma D + 1 = 2 * D := by omega
      exact w12_w8F2 hDgt (Odd.of_dvd_nat hodd hD)
        (fun p hp hd => hpmax p hp (dvd_trans hd hD)) hσeq

/-- Ψ′ form of the e>10^8 branch: `2D + 47 ≤ Psi M (D + 1)` (Nat form). -/
theorem w16_Psi_ge_twoD_add_47_gt_1e8 {M D : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23) (hD : D ∣ M)
    (hDgt : 100000000 < D) (hIhi : I M < 2)
    (hlift : w8LiftCase D → w16MidLiftBase M D)
    (hstep : w8ResidualCase D → w16MidStepData M D) :
    2 * D + 47 ≤ Psi M (D + 1) := by
  have h := w16_slack71_gt_1e8 hM hodd hpmax hD hDgt hIhi hlift hstep
  have hz := w8_Psi_ge_of_slack71 h
  exact_mod_cast hz

/-! ## 3. Tail-table re-export (wave9_03 gap arithmetic, integrated in
`Rmid71DTail`): the excess `≥ 1/100` lemmas at the eight (Θ,y) grid
points, monotonicity in `y`, and `47/10^8 < 1/100`. These are the exact
arithmetic inputs consumed by `w8_residual_of_stepdata` at `D > 10^8`. -/

/-- The eight tail excess bounds of `Rmid71DTail` as one conjunction. -/
theorem w16_gap_tail_excess_table :
    ((1 / 100 : ℝ) ≤ (41 / 20 : ℝ) * Real.log ((5 / 3 : ℝ) / (259 / 250)) - (2 - 259 / 250)) ∧
    ((1 / 100 : ℝ) ≤ (41 / 20 : ℝ) * Real.log ((7 / 4 : ℝ) / (23 / 20)) - (2 - 23 / 20)) ∧
    ((1 / 100 : ℝ) ≤ (41 / 20 : ℝ) * Real.log ((11 / 6 : ℝ) / (129 / 100)) - (2 - 129 / 100)) ∧
    ((1 / 100 : ℝ) ≤ (41 / 20 : ℝ) * Real.log ((13 / 7 : ℝ) / (669 / 500)) - (2 - 669 / 500)) ∧
    ((1 / 100 : ℝ) ≤ (41 / 20 : ℝ) * Real.log ((17 / 9 : ℝ) / (176 / 125)) - (2 - 176 / 125)) ∧
    ((1 / 100 : ℝ) ≤ (41 / 20 : ℝ) * Real.log ((19 / 10 : ℝ) / (287 / 200)) - (2 - 287 / 200)) ∧
    ((1 / 100 : ℝ) ≤ (41 / 20 : ℝ) * Real.log ((23 / 12 : ℝ) / (1479 / 1000)) - (2 - 1479 / 1000)) ∧
    ((1 / 100 : ℝ) ≤ (41 / 20 : ℝ) * Real.log ((29 / 15 : ℝ) / (191 / 125)) - (2 - 191 / 125)) :=
  ⟨w903_excess_53, w903_excess_74, w903_excess_116, w903_excess_137,
    w903_excess_179, w903_excess_1910, w903_excess_2312, w903_excess_2915⟩

/-- Excess monotonicity in `y` (alias of integrated `w903_excess_mono`). -/
theorem w16_excess_mono {Th y y1 : ℝ} (hTh : Th ≠ 0) (hy : 0 < y) (hy1 : y ≤ y1)
    (hy1lt : y1 < 41 / 20) :
    (41 / 20 : ℝ) * Real.log (Th / y1) - (2 - y1)
      ≤ (41 / 20 : ℝ) * Real.log (Th / y) - (2 - y) :=
  w903_excess_mono hTh hy hy1 hy1lt

/-- `47/D < 1/100` at `D > 10^8` (alias of integrated `w903_47_over_1e8`,
stated at the boundary value `10^8`). -/
theorem w16_47_over_1e8 : (47 : ℝ) / 10 ^ 8 < 1 / 100 := w903_47_over_1e8

/-! ## 4. The ONE named enumeration Prop -/

/-- **(RmidEnumProp)** — the finite-slicing / residual-data Prop for the
mid range, in five slices (shapes verbatim from wave8#01 / wave11_04 /
wave9_03 reports; NOT kernel-decided here):
* (Ecap) `Ψ′≥2e+47` at proper `q ≤ e ≤ 1081` (T0/cap enumeration);
* (Edfs) `Ψ′≥2e+47` at proper `1081 < e ≤ 10^8` (wave8#01 pattern DFS);
* (Elarge) q-free lift-base/step-data at proper `e > 10^8` (wave9_03
  tail-gap inputs; consumed by the proved `w16_slack71_gt_1e8`);
* (Etop) (Rmid71*) RHS at the top point `e = M`;
* (EmarginSmall) margin47 point at `e < q`. -/
def w16RmidEnumProp : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → ∀ e ∈ M.properDivisors, q ≤ e →
    e ≤ 1081 → 2 * e + 47 ≤ Psi M (e + 1)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → ∀ e ∈ M.properDivisors, 1081 < e →
    e ≤ 100000000 → 2 * e + 47 ≤ Psi M (e + 1)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → ∀ e : ℕ, e ∣ M → e < M →
    100000000 < e → (w8LiftCase e → w16MidLiftBase M e) ∧
      (w8ResidualCase e → w16MidStepData M e)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M →
    (71 : ℤ) ≤ slack M M + (q : ℤ) * (Psi M (M / q + 1) : ℤ)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → ∀ e : ℕ, e ∣ M → e < M →
    47 < q * e → e < q →
    (47 : ℤ) ≤ (Psi (M * q) (q * e) : ℤ) - ((q * e : ℕ) : ℤ))

/-! ## 5. Assembly pieces -/

/-- **Ψ′ bound at a proper mid-range divisor from the enum Prop**:
case split `≤1081` (Ecap) / `≤10^8` (Edfs) / `>10^8` (Elarge via the
proved q-free branch `w16_slack71_gt_1e8`). -/
theorem w16_Psi_ge_of_enum (henum : w16RmidEnumProp) {M q e : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (heprop : e ∈ M.properDivisors) (hqe : q ≤ e) :
    2 * e + 47 ≤ Psi M (e + 1) := by
  have hadm' := hadm
  obtain ⟨_hq, _hqn, _hqodd, hM0, hoddM, _hdef, _hIlo, hIhi⟩ := hadm'
  have hpmax' : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23 := hpmax
  by_cases hcap : e ≤ 1081
  · exact henum.1 M q hadm hpmax e heprop hqe hcap
  · by_cases hdfs : e ≤ 100000000
    · exact henum.2.1 M q hadm hpmax e heprop (by omega) hdfs
    · have hdvd : e ∣ M := (Nat.mem_properDivisors.mp heprop).1
      have hlt : e < M := (Nat.mem_properDivisors.mp heprop).2
      have hdata := henum.2.2.1 M q hadm hpmax e hdvd hlt (by omega)
      exact w16_Psi_ge_twoD_add_47_gt_1e8 (Nat.ne_of_gt hM0) hoddM hpmax' hdvd
        (by omega) hIhi hdata.1 hdata.2

/-- **(Rmid71*) at a proper mid-range `e`** from the enum Prop:
Ψ′ bound ⇒ `slack M e ≥ 71` (`w112_slack71_of_Psi_ge`) ⇒ RHS (the
`q·Ψ′` term is nonnegative). Top point `e = M` is slice (Etop). -/
theorem w16_rmid71star_proper_of_enum (henum : w16RmidEnumProp) {M q e : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (heprop : e ∈ M.properDivisors) (hqe : q ≤ e) :
    (71 : ℤ) ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have hPsi := w16_Psi_ge_of_enum henum hadm hpmax heprop hqe
  have h71 := w112_slack71_of_Psi_ge hPsi
  have hnn : (0 : ℤ) ≤ (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by positivity
  linarith

/-- **margin47 assembly** (`w606Margin47`) from the enum Prop:
`e < q` is slice (EmarginSmall); `q ≤ e` (proper) goes through the Ψ′
bound `w16_Psi_ge_of_enum` and integrated
`w112_margin47_point_of_direct` (GrowthM2.lean:256). -/
theorem w16_margin47_of_enum (henum : w16RmidEnumProp) {M q : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M) : w606Margin47 M q := by
  have hadm' := hadm
  obtain ⟨hq, hqn, _hqodd, hM0, _hoddM, _hdef, _hIlo, _hIhi⟩ := hadm'
  intro e he helt h47qe
  by_cases hlt : e < q
  · exact henum.2.2.2.2 M q hadm hpmax e he helt h47qe hlt
  · have hqle : q ≤ e := by omega
    have hepos : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | hpos
      · have hz : q * 0 = 0 := Nat.mul_zero q
        omega
      · exact hpos
    have heprop : e ∈ M.properDivisors := Nat.mem_properDivisors.mpr ⟨he, helt⟩
    have hPsi := w16_Psi_ge_of_enum henum hadm hpmax heprop hqle
    exact w112_margin47_point_of_direct hq hqn (Nat.ne_of_gt hM0) he helt hepos hPsi

/-! ## 6. Headline -/

/-- **Headline (W16-B)**: `w8FitMain` modulo `w8F1 + w9LiftHypCorr +
w9StepCostHypCorr + w16RmidEnumProp`, mirroring `w12_Rmax71_forall`
(F2Plug.lean:63, which supplies component (1) with F2 already plugged).
Component (2) splits proper (enum Ψ′ slices + proved e>10^8 branch) /
top `e = M` (Etop slice); component (3) is `w16_margin47_of_enum`. -/
theorem w16_w8FitMain_of_F1 (hF1 : w8F1) (hLift : w9LiftHypCorr)
    (hStep : w9StepCostHypCorr) (henum : w16RmidEnumProp) : w8FitMain := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Rmax71 Ψ′-form, 276 < D < q: w12_Rmax71_forall + slack⇒Ψ′.
    intro M q hadm hpmax D hD _h47 hDq _h276
    obtain ⟨_hq, _hqn, _hqodd, hM0, hoddM, _hdef, hIlo, hIhi⟩ := hadm
    have hpmax' : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23 := hpmax
    have h47 : 47 < D := by omega
    have hslack := w12_Rmax71_forall hF1 hLift hStep (Nat.ne_of_gt hM0) hoddM
      hpmax' hD h47 hDq hIlo hIhi
    exact w8_Psi_ge_of_slack71 hslack
  · -- (2) Rmid71*: proper via enum, top via Etop slice.
    intro M q hadm hpmax e he hge hele _h47e
    by_cases hlt : e < M
    · have heprop : e ∈ M.properDivisors := Nat.mem_properDivisors.mpr ⟨he, hlt⟩
      exact w16_rmid71star_proper_of_enum henum hadm hpmax heprop hge
    · have heq : e = M := by omega
      subst heq
      exact henum.2.2.2.1 e q hadm hpmax
  · -- (3) margin47 assembly.
    intro M q hadm hpmax
    exact w16_margin47_of_enum henum hadm hpmax

end Erdos470

/- Axiom audit (coordinator, pre-transplant): printed theorems below;
expected standard-3 only [propext, Classical.choice, Quot.sound]. -/
/- Axiom audit (agent wave16_02): 10/10 theorems standard-3 only. -/
