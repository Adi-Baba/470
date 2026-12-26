import Erdos470.GrowthN
import Erdos470.F1F2
import Erdos470.AssemblyT2
import Erdos470.BatchCentre
import Mathlib.Tactic

/-!
# Wave-11 W11-D: GrowthM assembly (T2a discharge of `w904_growthN_of_growthM`'s
`hgrowthM` hypothesis)

The exact hypothesis form consumed by `GrowthN.w904_growthN_of_growthM` is
`∀ D ∈ M.properDivisors \ BM, D + 2 * A ≤ PsiStar M BM D + 1`
(with `BM` the seed batch and `A` the Base47′ seed width). Reading the proof of
`w904_growthN_of_growthM`: `hgrowthM` is applied at every proper `D ∣ M`
(`D < M` automatically), in both the `D ∣ M` branch and the `D = q·d'` branch
(at `d'`). So the full range `properDivisors \ BM` is genuinely consumed; the
separate point `D = M` at `N`-level goes through `hTopM`/`hceil`, not here.

Range split proved here:
* `D ≤ 47`: batch mass `47 + 2A ≤ (∑ BM) + 1` (the Base47′ `W0 ≥ 2A + 46`
  clause: for `A = 24/26/27` it reads `94/98/100 ≤ ∑ BM`) via integrated
  `ThmR.psiStarGrowth_of_small` (`∑ BM ≤ PsiStar`).
* `47 < D < q`: `(Rmax71)` `71 ≤ slack M D`, discharged from the four Props
  `w8F1`, `w8F2`, `w9LiftHypCorr`, `w9StepCostHypCorr` by integrated
  `F1F2.w9_Rmax71_forall_corr` (which internally uses Cap276
  `w7_slack71_of_le_276` at `D ≤ 276`, F1 on `276 < D ≤ 10^8`, and the
  corrected lift/step-cost at `D > 10^8`). Then `slack ≥ 71` gives
  `Psi M D ≥ D + 47` via integrated `AssemblyT2.slack_ge_iff_Psi_ge` at
  `K = 24`, and `PsiStar ≥ Psi` (tail `≥ 0`). For `A ≤ 24` this closes the
  range. For the exceptional Base47′ widths `A = 27/26` (patterns βa/βb),
  `Psi M D ≥ D + 47` is short by `2A - 48 = 6/4`: the tail route cannot fix
  this for a divisor batch `B1(X)` at `D > X` (tail is empty there), so the
  exceptional range needs the strengthened slack `2A + 23 ≤ slack M D`
  (77/75 forms, `Final.w8FitExc` transferred by `slack_mul_prime_of_lt`);
  that variant is `w11_growthM_below_q_of_exc_slack`.
* `q ≤ D < M`: **not** implied by the T2a components. `(Rmid71*)`
  `71 ≤ slack M D + q·Psi M (⌊D/q⌋+1)` (`Rmid71.lean`) is strictly weaker
  than the `PsiStar` growth needed here: the `q·Psi` term is exactly the
  room that the `N = Mq` decomposition in `w904` already accounts for, so
  importing it would double-count. `PsiStar` growth at `q ≤ D` therefore
  stays as an explicit residual `hlarge`, equivalently stated in the
  stronger `Ψ′`-alone (direct71, `Rmid71D.direct71_of_Psi_ge`) slack form
  `2A + 23 ≤ slack M D` in `w11_growthM_of_T2a_of_slack_large`.

ZERO sorry, no native_decide. Namespace `Erdos470`, names `w11*`.
-/

namespace Erdos470

open Finset

/-- **Point conversion**: `slack_M(D) ≥ 2A + 23` at a divisor `D ∣ M` implies
`PsiStar` growth at `D` for any batch `BM` (tail dropped). Via
`slack_ge_iff_Psi_ge`: `slack ≥ 2A+23 ⟺ Psi M D ≥ D + 2A - 1`. -/
theorem w11_growthM_point_of_slack {M D A : ℕ} {BM : Finset ℕ}
    (hM : M ≠ 0) (hD : D ∣ M) (hslack : 2 * (A : ℤ) + 23 ≤ slack M D) :
    D + 2 * A ≤ PsiStar M BM D + 1 := by
  have hiff := (slack_ge_iff_Psi_ge (N := M) (D := D) (K := A) hD hM).mp hslack
  have htail : Psi M D ≤ PsiStar M BM D := by
    unfold PsiStar
    omega
  have htailZ : (Psi M D : ℤ) ≤ (PsiStar M BM D : ℤ) := by exact_mod_cast htail
  have hZ : ((D + 2 * A : ℕ) : ℤ) ≤ ((PsiStar M BM D + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hZ

/-- **GrowthM below `q` from T2a (width `A ≤ 24`)**: the four Props
`w8F1`, `w8F2`, `w9LiftHypCorr`, `w9StepCostHypCorr` (the two w8 Props replaced
by their admissibility-context corrections, `F1F2.lean`) discharge `(Rmax71)`
at `47 < D < q`; `D ≤ 47` is the Base47′ batch-mass clause
`47 + 2A ≤ (∑ BM) + 1`. Cap276 (`D ≤ 276`) is inside
`w9_Rmax71_forall_corr`, cited there, not reproved here. -/
theorem w11_growthM_below_q_of_T2a (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr)
    {M q A : ℕ} {BM : Finset ℕ}
    (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2)
    (hBM : BM ⊆ M.properDivisors) (hA24 : A ≤ 24)
    (hmass : 47 + 2 * A ≤ (∑ s ∈ BM, s) + 1) :
    ∀ D ∈ M.properDivisors \ BM, D < q →
      D + 2 * A ≤ PsiStar M BM D + 1 := by
  intro D hD hDq
  obtain ⟨hDprop, -⟩ := Finset.mem_sdiff.mp hD
  obtain ⟨hDdvd, hDlt⟩ := Nat.mem_properDivisors.mp hDprop
  by_cases h47 : D ≤ 47
  · exact psiStarGrowth_of_small hBM hDlt (by omega)
  · have h47' : 47 < D := by omega
    have h71 : 71 ≤ slack M D :=
      w9_Rmax71_forall_corr hF1 hF2 hLift hStep hM hodd hpmax hDdvd h47' hDq
        hIlo hIhi
    have hslack : 2 * (A : ℤ) + 23 ≤ slack M D := by
      have hAZ : (A : ℤ) ≤ 24 := by exact_mod_cast hA24
      linarith
    exact w11_growthM_point_of_slack hM hDdvd hslack

/-- **Transfer of an `slack_{Mq}` fit to `slack_M` below `q`**: for `D < q`,
`slack (M*q) D = slack M D` (integrated `slack_mul_prime_of_lt`). This is the
bridge from `Final.w8FitExc` (`slack_{Mq} ≥ 77/75` at proper `D > 47`) to the
exceptional-width hypothesis below. -/
theorem w11_slackM_below_q_of_slackMq {M q A : ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0) (hMpos : 0 < M)
    (hfit : ∀ D ∈ (M * q).properDivisors, 47 < D →
      2 * (A : ℤ) + 23 ≤ slack (M * q) D) :
    ∀ D : ℕ, D ∣ M → 47 < D → D < q → 2 * (A : ℤ) + 23 ≤ slack M D := by
  intro D hDM h47 hDq
  have hqle : q ≤ M * q := Nat.le_mul_of_pos_left q hMpos
  have hDprop : D ∈ (M * q).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_trans hDM (dvd_mul_right M q), by omega⟩
  have h := hfit D hDprop h47
  rwa [slack_mul_prime_of_lt hq hqM hM hDq] at h

/-- **GrowthM below `q` at exceptional width**: same conclusion as
`w11_growthM_below_q_of_T2a` for arbitrary `A` (in particular `A = 27/26`),
assuming the strengthened slack `2A + 23 ≤ slack M D` at `47 < D < q`
(cf. `w11_slackM_below_q_of_slackMq` from the Fit₂₇/Fit₂₆ hypotheses).
`D ≤ 47` is again the batch-mass clause. -/
theorem w11_growthM_below_q_of_exc_slack {M q A : ℕ} {BM : Finset ℕ}
    (hM : M ≠ 0) (hBM : BM ⊆ M.properDivisors)
    (hmass : 47 + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hExc : ∀ D : ℕ, D ∣ M → 47 < D → D < q →
      2 * (A : ℤ) + 23 ≤ slack M D) :
    ∀ D ∈ M.properDivisors \ BM, D < q →
      D + 2 * A ≤ PsiStar M BM D + 1 := by
  intro D hD hDq
  obtain ⟨hDprop, -⟩ := Finset.mem_sdiff.mp hD
  obtain ⟨hDdvd, hDlt⟩ := Nat.mem_properDivisors.mp hDprop
  by_cases h47 : D ≤ 47
  · exact psiStarGrowth_of_small hBM hDlt (by omega)
  · have h47' : 47 < D := by omega
    exact w11_growthM_point_of_slack hM hDdvd (hExc D hDdvd h47' hDq)

/-- **GrowthM assembly (exact `hgrowthM` form of `w904_growthN_of_growthM`)**:
below-`q` range from `w11_growthM_below_q_of_T2a` (four Props + admissibility
+ `A ≤ 24` + batch mass; Cap276 inside `w9_Rmax71_forall_corr`), large range
`q ≤ D` from the explicit residual `hlarge`. This residual is not implied by
`(Rmid71*)` (see header); its slack form is `w11_growthM_of_T2a_of_slack_large`. -/
theorem w11_growthM_of_T2a (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr)
    {M q A : ℕ} {BM : Finset ℕ}
    (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2)
    (hBM : BM ⊆ M.properDivisors) (hA24 : A ≤ 24)
    (hmass : 47 + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hlarge : ∀ D ∈ M.properDivisors \ BM, q ≤ D →
      D + 2 * A ≤ PsiStar M BM D + 1) :
    ∀ D ∈ M.properDivisors \ BM, D + 2 * A ≤ PsiStar M BM D + 1 := by
  intro D hD
  rcases lt_or_ge D q with h | h
  · exact w11_growthM_below_q_of_T2a hF1 hF2 hLift hStep hM hodd hpmax hIlo
      hIhi hBM hA24 hmass D hD h
  · exact hlarge D hD h

/-- **GrowthM assembly, large range in `Ψ′`-alone slack form** (the
Rmid71-D residual form): at `q ≤ D`, assuming `2A + 23 ≤ slack M D`
(i.e. `Psi M (D+1) ≥ 2D + 2A - 1`; for `A = 24` this is
`Psi'_M(D) ≥ 2D + 47`, the hypothesis of integrated
`Rmid71D.direct71_of_Psi_ge`). Below `q` from the four Props as above. -/
theorem w11_growthM_of_T2a_of_slack_large (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr)
    {M q A : ℕ} {BM : Finset ℕ}
    (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2)
    (hBM : BM ⊆ M.properDivisors) (hA24 : A ≤ 24)
    (hmass : 47 + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hlargeSlack : ∀ D ∈ M.properDivisors \ BM, q ≤ D →
      2 * (A : ℤ) + 23 ≤ slack M D) :
    ∀ D ∈ M.properDivisors \ BM, D + 2 * A ≤ PsiStar M BM D + 1 := by
  intro D hD
  rcases lt_or_ge D q with h | h
  · exact w11_growthM_below_q_of_T2a hF1 hF2 hLift hStep hM hodd hpmax hIlo
      hIhi hBM hA24 hmass D hD h
  · obtain ⟨hDprop, -⟩ := Finset.mem_sdiff.mp hD
    have hDdvd : D ∣ M := (Nat.mem_properDivisors.mp hDprop).1
    exact w11_growthM_point_of_slack hM hDdvd (hlargeSlack D hD h)

/-- **GrowthN from T2a components**: direct consumption of
`w11_growthM_of_T2a_of_slack_large` by `w904_growthN_of_growthM`, with the
remaining `w904` hypotheses (`hA2`, overlap `hover`, top point `hTopM` at
`t = ⌈M/q⌉`) stated in their exact integrated forms. -/
theorem w11_growthN_of_T2a (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr)
    {M q A : ℕ} {BM : Finset ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hMpos : 0 < M)
    (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2)
    (hBM : BM ⊆ M.properDivisors) (hA24 : A ≤ 24)
    (hmass : 47 + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hlargeSlack : ∀ D ∈ M.properDivisors \ BM, q ≤ D →
      2 * (A : ℤ) + 23 ≤ slack M D)
    (hA2 : 2 * A ≤ ∑ s ∈ BM, s)
    (hover : q + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hTopM : M + 2 * ((q + 1) * A)
      ≤ cap M + q * PsiStar M BM ((M - 1) / q + 1) + 1) :
    ∀ D ∈ (M * q).properDivisors \ (BM ∪ BM.image (q * ·)),
      D + 2 * ((q + 1) * A)
        ≤ PsiStar (M * q) (BM ∪ BM.image (q * ·)) D + 1 :=
  w904_growthN_of_growthM hq hqM hMpos hBM hA2 hover
    (w11_growthM_of_T2a_of_slack_large hF1 hF2 hLift hStep (Nat.ne_of_gt hMpos)
      hodd hpmax hIlo hIhi hBM hA24 hmass hlargeSlack)
    hTopM

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 7 printed theorems standard-3 only. -/
