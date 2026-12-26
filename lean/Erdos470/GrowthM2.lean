import Erdos470.GrowthM
import Erdos470.Rmid71D
import Erdos470.Margin1
import Erdos470.Discharge
import Erdos470.Base47Prime
import Mathlib.Tactic

/-!
# Wave-11 W11-D (round 2): GrowthM assembly — large range `q ≤ D` via direct71

Supersedes the residual `hlargeSlack` of wave11_04 (`GrowthM.lean`
`w11_growthM_of_T2a_of_slack_large`, integrated) by discharging it from an
explicit Ψ′-alone hypothesis. Names are `w112*` because wave11_04's names
(`w11_growthM_of_T2a`, `w11_growthN_of_T2a`, …) are already integrated in
`GrowthM.lean`; on transplant this file replaces/extends that section.

Exact target (consumed by `GrowthN.w904_growthN_of_growthM`, line 137):
`∀ D ∈ M.properDivisors \ BM, D + 2 * A ≤ PsiStar M BM D + 1`.

Range split:
* `D ≤ 47`: batch mass (inside `w11_growthM_below_q_of_T2a`).
* `47 < D < q`: `w9_Rmax71_forall_corr` (four corrected Props; Cap276 inside).
* `q ≤ D < M` (NEW here): Ψ′-alone `Psi M (D+1) ≥ 2D + 47` — the hypothesis
  form of integrated `Rmid71D.direct71_of_Psi_ge` (wave8#01 pattern DFS:
  proved modulo enumerations for `1081 < e ≤ 10^8`, residual gap
  `e > 10^8`). Split into two explicit named hypotheses, neither reproved:
  - `w112Direct71Large M`: the >1081 range (DFS-proved segment + >1e8 gap).
  - `w112Direct71Cap M q`: the cap range `q ≤ D ≤ 1081` (T0/cap-276-lift
    enumeration; note integrated `w7_slack71_of_le_276` requires `D < q`,
    so it does NOT cover this range — hence explicit).
  Either gives `slack M D ≥ 71` (unfold `slack`), hence for `A ≤ 24`
  `PsiStar` growth at `D` (tail dropped), and `slack (M*q) D ≥ 71` via
  `direct71_of_Psi_ge`. It also gives the (Rmid71*)-proper form
  (`Discharge.w606Rmid71` restricted to proper `e`; the top `e = M` point
  is excluded — Ψ′ hypotheses are non-top only) and the `w606Margin47`
  point form at direct-eligible `e` (via `Psi_mul_prime_le`).

Exceptional widths `A = 26/27`: Ψ′ ≥ 2D+47 is short by `2A-48`; the
generalised point lemma (`w112_growthM_point_of_Psi_ge_gen`) takes
`2D + 2A ≤ Psi M (D+1) + 1` (i.e. `Psi'_M(D) ≥ 2D + 2A - 1`) directly, and
`w112_growthM_of_T2a_exc_direct` assembles it with the exc. below-`q`
slack (`w11_growthM_below_q_of_exc_slack`, Fit77/75 via
`w11_slackM_below_q_of_slackMq`).

ZERO sorry, no native_decide.
-/

namespace Erdos470

open Finset

/-- **Direct71, large range (explicit hypothesis, wave8#01 form)**:
`Ψ'_M(D) ≥ 2D + 47` at every proper divisor `D > 1081` (non-top automatic:
proper). Wave8#01's DFS proves this modulo enumerations for
`1081 < D ≤ 10^8`; the `D > 10^8` gap inequality has exactly this shape. -/
def w112Direct71Large (M : ℕ) : Prop :=
  ∀ D ∈ M.properDivisors, 1081 < D → 2 * D + 47 ≤ Psi M (D + 1)

/-- **Direct71, cap range (explicit hypothesis, T0 enumeration)**:
`Ψ'_M(D) ≥ 2D + 47` at every proper divisor `q ≤ D ≤ 1081`. -/
def w112Direct71Cap (M q : ℕ) : Prop :=
  ∀ D ∈ M.properDivisors, q ≤ D → D ≤ 1081 → 2 * D + 47 ≤ Psi M (D + 1)

/-- Combined Ψ′ bound at a large-range proper divisor, from the two
explicit hypotheses (case split at 1081). -/
theorem w112_Psi_ge_of_large_cap {M q D : ℕ}
    (hLarge : w112Direct71Large M) (hCap : w112Direct71Cap M q)
    (hDprop : D ∈ M.properDivisors) (hDq : q ≤ D) :
    2 * D + 47 ≤ Psi M (D + 1) := by
  rcases lt_or_ge D 1082 with h | h
  · exact hCap D hDprop hDq (by omega)
  · exact hLarge D hDprop (by omega)

/-- **Point conversion (general `A`)**: `Ψ'_M(D) ≥ 2D + 2A - 1` in `+1` form
implies `PsiStar` growth at `D` (tail dropped, `PsiStar ≥ Psi`). Via
`Psi_succ_dvd_wave2 : Psi M (D+1) = Psi M D + D`. -/
theorem w112_growthM_point_of_Psi_ge_gen {M D A : ℕ} {BM : Finset ℕ}
    (hM : M ≠ 0) (hD : D ∣ M) (h : 2 * D + 2 * A ≤ Psi M (D + 1) + 1) :
    D + 2 * A ≤ PsiStar M BM D + 1 := by
  have hsucc := Psi_succ_dvd_wave2 hD hM
  have htail : Psi M D ≤ PsiStar M BM D := by
    unfold PsiStar
    omega
  omega

/-- **Point conversion at threshold 47**: `Ψ'_M(D) ≥ 2D + 47` implies
`PsiStar` growth at width `A ≤ 24`. -/
theorem w112_growthM_point_of_Psi_ge {M D A : ℕ} {BM : Finset ℕ}
    (hM : M ≠ 0) (hD : D ∣ M) (hA24 : A ≤ 24)
    (h : 2 * D + 47 ≤ Psi M (D + 1)) :
    D + 2 * A ≤ PsiStar M BM D + 1 :=
  w112_growthM_point_of_Psi_ge_gen hM hD (by omega)

/-- **Ψ′ ≥ 2D+47 ⇒ slack_M(D) ≥ 71** (unfold `slack`; `slack = Ψ' - 2D + 24`). -/
theorem w112_slack71_of_Psi_ge {M D : ℕ}
    (h : 2 * D + 47 ≤ Psi M (D + 1)) : (71 : ℤ) ≤ slack M D := by
  unfold slack
  have hZ : ((2 * D + 47 : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast h
  push_cast at hZ
  linarith

/-- **Ψ′ ≥ 2D+47 ⇒ direct71 at `M*q`** (`Rmid71D.direct71_of_Psi_ge` shape):
`71 ≤ slack (M*q) D`. This is the `slack_{Mq}` fit consumed by
`Discharge.w606_slack71_Mbranch` on its `q ≤ D` branch. -/
theorem w112_direct71Mq_of_Psi_ge {M q D : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (h : 2 * D + 47 ≤ Psi M (D + 1)) :
    (71 : ℤ) ≤ slack (M * q) D :=
  direct71_of_Psi_ge hq hqM hM (by exact_mod_cast h)

/-- **(Rmid71\*) proper form from direct71**: for proper `e ≥ q`,
`71 ≤ slack M e + q·Ψ'_M(⌊e/q⌋)` (the `w606Rmid71` RHS at proper `e`;
slack alone already ≥ 71). Top point `e = M` is not claimed. -/
theorem w112_rmid71star_proper_of_direct {M q : ℕ}
    (hLarge : w112Direct71Large M) (hCap : w112Direct71Cap M q) :
    ∀ e ∈ M.properDivisors, q ≤ e →
      (71 : ℤ) ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  intro e heprop heq
  have hPsi := w112_Psi_ge_of_large_cap hLarge hCap heprop heq
  have h71 := w112_slack71_of_Psi_ge hPsi
  have hnn : (0 : ℤ) ≤ (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by positivity
  linarith

/-- **GrowthM at the large range `q ≤ D`, width `A ≤ 24`, from direct71**:
the two explicit hypotheses `w112Direct71Large` (>1081, incl. the >1e8
gap) and `w112Direct71Cap` (`q ≤ D ≤ 1081`, T0 enumeration). -/
theorem w112_growthM_large_of_direct71
    {M q A : ℕ} {BM : Finset ℕ}
    (hLarge : w112Direct71Large M) (hCap : w112Direct71Cap M q)
    (hM : M ≠ 0) (hA24 : A ≤ 24) :
    ∀ D ∈ M.properDivisors \ BM, q ≤ D →
      D + 2 * A ≤ PsiStar M BM D + 1 := by
  intro D hD hDq
  obtain ⟨hDprop, -⟩ := Finset.mem_sdiff.mp hD
  have hDdvd : D ∣ M := (Nat.mem_properDivisors.mp hDprop).1
  exact w112_growthM_point_of_Psi_ge hM hDdvd hA24
    (w112_Psi_ge_of_large_cap hLarge hCap hDprop hDq)

/-- **Bridge to the wave11_04 residual**: direct71 (large+cap) implies the
`hlargeSlack` hypothesis of integrated `w11_growthM_of_T2a_of_slack_large`
at width `A ≤ 24` (`2A+23 ≤ slack M D` at `q ≤ D`). -/
theorem w112_hlargeSlack_of_direct
    {M q A : ℕ} {BM : Finset ℕ}
    (hLarge : w112Direct71Large M) (hCap : w112Direct71Cap M q)
    (hA24 : A ≤ 24) :
    ∀ D ∈ M.properDivisors \ BM, q ≤ D → 2 * (A : ℤ) + 23 ≤ slack M D := by
  intro D hD hDq
  obtain ⟨hDprop, -⟩ := Finset.mem_sdiff.mp hD
  have h71 := w112_slack71_of_Psi_ge
    (w112_Psi_ge_of_large_cap hLarge hCap hDprop hDq)
  have hAZ : (A : ℤ) ≤ 24 := by exact_mod_cast hA24
  linarith

/-- **GrowthM assembly (exact `hgrowthM` form), `A ≤ 24`**: below-`q` from
the four corrected Props via `w11_growthM_below_q_of_T2a` (Cap276 inside
`w9_Rmax71_forall_corr`; `D ≤ 47` from the Base47′ mass clause `hmass`,
cf. `Base47Prime`/`Discharge.w606Base47` shapes); large range from
direct71 (`w112Direct71Large` + `w112Direct71Cap`). This is the
`w11_growthM_of_T2a` statement with the `hlarge` residual replaced by the
two named direct71 hypotheses. -/
theorem w112_growthM_of_T2a_direct (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr)
    {M q A : ℕ} {BM : Finset ℕ}
    (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2)
    (hBM : BM ⊆ M.properDivisors) (hA24 : A ≤ 24)
    (hmass : 47 + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hLarge : w112Direct71Large M) (hCap : w112Direct71Cap M q) :
    ∀ D ∈ M.properDivisors \ BM, D + 2 * A ≤ PsiStar M BM D + 1 := by
  intro D hD
  rcases lt_or_ge D q with h | h
  · exact w11_growthM_below_q_of_T2a hF1 hF2 hLift hStep hM hodd hpmax hIlo
      hIhi hBM hA24 hmass D hD h
  · exact w112_growthM_large_of_direct71 hLarge hCap hM hA24 D hD h

/-- **GrowthM assembly at exceptional width** (`A = 26/27`): below-`q`
from the strengthened slack (Fit77/75 transferred,
`w11_growthM_below_q_of_exc_slack`); large range from the generalised
Ψ′ hypothesis `Psi'_M(D) ≥ 2D + 2A - 1` (`+1` form) at `q ≤ D`. -/
theorem w112_growthM_of_T2a_exc_direct
    {M q A : ℕ} {BM : Finset ℕ}
    (hM : M ≠ 0) (hBM : BM ⊆ M.properDivisors)
    (hmass : 47 + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hExcBelow : ∀ D : ℕ, D ∣ M → 47 < D → D < q →
      2 * (A : ℤ) + 23 ≤ slack M D)
    (hLargePsi : ∀ D ∈ M.properDivisors \ BM, q ≤ D →
      2 * D + 2 * A ≤ Psi M (D + 1) + 1) :
    ∀ D ∈ M.properDivisors \ BM, D + 2 * A ≤ PsiStar M BM D + 1 := by
  intro D hD
  rcases lt_or_ge D q with h | h
  · exact w11_growthM_below_q_of_exc_slack hM hBM hmass hExcBelow D hD h
  · obtain ⟨hDprop, -⟩ := Finset.mem_sdiff.mp hD
    have hDdvd : D ∣ M := (Nat.mem_properDivisors.mp hDprop).1
    exact w112_growthM_point_of_Psi_ge_gen hM hDdvd (hLargePsi D hD h)

/-- **GrowthN from T2a + direct71** (plug-in to
`GrowthN.w904_growthN_of_growthM` verbatim): GrowthM from
`w112_growthM_of_T2a_direct`; remaining `w904` hypotheses (`hA2`, overlap
`hover`, top point `hTopM`) in exact integrated forms. -/
theorem w112_growthN_of_T2a_direct (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr)
    {M q A : ℕ} {BM : Finset ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hMpos : 0 < M)
    (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2)
    (hBM : BM ⊆ M.properDivisors) (hA24 : A ≤ 24)
    (hmass : 47 + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hLarge : w112Direct71Large M) (hCap : w112Direct71Cap M q)
    (hA2 : 2 * A ≤ ∑ s ∈ BM, s)
    (hover : q + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hTopM : M + 2 * ((q + 1) * A)
      ≤ cap M + q * PsiStar M BM ((M - 1) / q + 1) + 1) :
    ∀ D ∈ (M * q).properDivisors \ (BM ∪ BM.image (q * ·)),
      D + 2 * ((q + 1) * A)
        ≤ PsiStar (M * q) (BM ∪ BM.image (q * ·)) D + 1 :=
  w904_growthN_of_growthM hq hqM hMpos hBM hA2 hover
    (w112_growthM_of_T2a_direct hF1 hF2 hLift hStep (Nat.ne_of_gt hMpos)
      hodd hpmax hIlo hIhi hBM hA24 hmass hLarge hCap)
    hTopM

/-- **(margin47) point form from Ψ at `e`**: if `Psi M e ≥ e + 47` then
`Psi (M*q) (q*e) ≥ q*e + 47`, i.e. the `w606Margin47` RHS at `e`
(`47 ≤ Ψ_{Mq}(qe) - qe`). Via `Psi_mul_prime_le` at `qe - 1`:
`Ψ_{Mq}(qe) ≥ q·Ψ_M(e) ≥ q(e+47)`. The hypothesis shape is the
margin47-shape of integrated `Rmid71.rmid71_of_margin47_k1`
(`q + 47 ≤ Psi M q` at `e = q`). -/
theorem w112_margin47_point_of_Psi_ge {M q e : ℕ} (hq : q.Prime)
    (hqM : ¬ q ∣ M) (hM : M ≠ 0) (hepos : 1 ≤ e)
    (hPsi : e + 47 ≤ Psi M e) :
    (47 : ℤ) ≤ (Psi (M * q) (q * e) : ℤ) - ((q * e : ℕ) : ℤ) := by
  have hqpos : 0 < q := hq.pos
  have hqe : 0 < q * e := Nat.mul_pos hqpos (by omega)
  have hdecomp := Psi_mul_prime_le hq hqM hM (q * e - 1)
  rw [Nat.sub_add_cancel hqe] at hdecomp
  have hceil : (q * e - 1) / q + 1 = e := w904_ceilDiv_mul hqpos hepos
  rw [hceil] at hdecomp
  have hmul : q * (e + 47) ≤ q * Psi M e := Nat.mul_le_mul_left q hPsi
  have heq : q * (e + 47) = q * e + 47 * q := by ring
  have h47q : 47 ≤ 47 * q := by
    calc (47 : ℕ) = 47 * 1 := by ring
      _ ≤ 47 * q := Nat.mul_le_mul_left 47 hqpos
  have hle : q * e + 47 ≤ Psi (M * q) (q * e) := by omega
  have hZ : ((q * e + 47 : ℕ) : ℤ) ≤ (Psi (M * q) (q * e) : ℤ) := by
    exact_mod_cast hle
  push_cast at hZ
  push_cast
  linarith

/-- **(margin47) point form at a direct-eligible `e`**: if `e ∣ M`,
`e < M`, `1 ≤ e`, and `Ψ'_M(e) ≥ 2e + 47` (e.g. from
`w112Direct71Large`/`w112Direct71Cap` when `1081 < e` or `q ≤ e ≤ 1081`),
then `Psi M e ≥ e + 47` and margin47 holds at `e`. (At `e ≤ 47` or
`e < q ≤ 1081` the Ψ′ bound is a separate Margin1-shaped input; the
integrated `Margin1.margin1_of_M_lt_q` gives only `+2`.) -/
theorem w112_margin47_point_of_direct {M q e : ℕ} (hq : q.Prime)
    (hqM : ¬ q ∣ M) (hM : M ≠ 0) (he : e ∣ M) (_heM : e < M) (hepos : 1 ≤ e)
    (hPsi1 : 2 * e + 47 ≤ Psi M (e + 1)) :
    (47 : ℤ) ≤ (Psi (M * q) (q * e) : ℤ) - ((q * e : ℕ) : ℤ) := by
  have hsucc := Psi_succ_dvd_wave2 he hM
  have hPsi : e + 47 ≤ Psi M e := by omega
  exact w112_margin47_point_of_Psi_ge hq hqM hM hepos hPsi

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 12 printed theorems standard-3 only. -/
