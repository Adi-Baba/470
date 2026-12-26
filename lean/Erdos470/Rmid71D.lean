import Erdos470.Rmid71
import Mathlib.Tactic

/-!
# Wave-8 W8-A: (Rmid71-D) components

Imports `Erdos470.Rmid71` (hence `JumpA1`, `RmidResid`, `RmidBase`, `Rmid`).

Exact residual (wave7_01 §6): direct71 at doubling targets
`1081 < e < M`, `co = M/e > 23`, predecessor `s < e/2`, `s ≥ q`:
`Psi M (e+1) + q * Psi M (e/q+1) ≥ 2e+47`.

Proved here:
* `direct71_of_Psi_ge`: Ψ′-alone suffices — if `Psi M (e+1) ≥ 2e+47`
  then `slack (M*q) e ≥ 71` (the `q`-term in `direct71_iff_psi` is
  nonnegative). This is the form used by the wave-8 pattern DFS
  (`wave8_01_dfs_psi.py`): for `1081 < e ≤ 10^7` (and beyond, per the
  10^8 run logged alongside) the capped-pattern statement
  `Psi'_beta(e) ≥ 2e+47` holds under the necessary conditions
  `prod_lo < 2`, `prod_sup > 2*q0/(q0+1)`, `beta ≠ v(e)`-without-sentinel
  (see wave8_01_Rmid71D.md §2–3), hence direct71 at every doubling
  target in that range, with no use of `co > 23` or doubling.
* `direct71_of_Psi_pred_ge`: predecessor form — for consecutive
  `s < e`, `Psi M (e+1) = Psi M (s+1) + e` (`Psi_succ_of_consecutive`),
  so `Psi M (s+1) ≥ e+47` also suffices. (JUMP71 at `(s,e)` implies
  this a fortiori, since its `q`-term uses `⌊s/q⌋ ≤ ⌊e/q⌋`.)
* `Psi_ge_sigma_add_sigma_sub_sigma_gcd` (union bound): for
  `s ∣ M`, `e ∣ M`, `Psi M (max s e + 1) ≥ sigma s + sigma e − sigma (gcd s e)`.
  Proved via disjoint union of divisor sets of `s` and `e` minus their
  intersection (divisors of `gcd`). This is the union bound tested in
  `wave8_01_union.py` (insufficient alone in general — 3 failures in
  parametric families — recorded in the report; the DFS route above
  is the one that closes `e ≤ 10^7`).
-/

namespace Erdos470

/-- **Ψ′-alone ⇒ direct71**: if `2e+47 ≤ Ψ'_M(e)` then
`71 ≤ slack (M*q) e`. -/
theorem direct71_of_Psi_ge {M q e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (h : 2 * (e : ℤ) + 47 ≤ (Psi M (e + 1) : ℤ)) :
    71 ≤ slack (M * q) e := by
  rw [direct71_iff_psi hq hqM hM]
  have hqnn : (0 : ℤ) ≤ (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by positivity
  linarith

/-- **Predecessor Ψ′ ⇒ direct71 at a doubling target**: if `s < e` are
consecutive divisors of `M` and `Ψ'_M(s) ≥ e+47`, then direct71 holds
at `e` (since `Ψ'_M(e) = Ψ'_M(s) + e`). -/
theorem direct71_of_Psi_pred_ge {M q s e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (hcons : ConsecutiveDivisors M s e)
    (h : (e : ℤ) + 47 ≤ (Psi M (s + 1) : ℤ)) :
    71 ≤ slack (M * q) e := by
  have hsucc : Psi M (e + 1) = Psi M (s + 1) + e := Psi_succ_of_consecutive hcons
  apply direct71_of_Psi_ge hq hqM hM
  rw [hsucc]
  push_cast
  linarith

/-- **Union bound**: `sigma s + sigma e − sigma (gcd s e) ≤ Ψ'_M(max s e)`
for `s, e ∣ M` (in ℕ, stated with the subtraction on the left as
`sigma (gcd s e) + (sigma s + sigma e − sigma (gcd s e)) ≤ …` avoided by
using the inequality form `sigma s + sigma e ≤ Psi M (max s e + 1) + sigma (gcd s e)`). -/
theorem Psi_ge_union_sigma {M s e : ℕ} (hM : M ≠ 0) (hs : s ∣ M) (he : e ∣ M) :
    sigma s + sigma e ≤ Psi M (max s e + 1) + sigma (Nat.gcd s e) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hM (Nat.eq_zero_of_zero_dvd hs)
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hM (Nat.eq_zero_of_zero_dvd he)
  have hg0 : Nat.gcd s e ≠ 0 := by
    have h1 : 0 < Nat.gcd s e := Nat.gcd_pos_of_pos_left e (Nat.pos_of_ne_zero hs0)
    omega
  have hspos : 0 < s := Nat.pos_of_ne_zero hs0
  have hepos : 0 < e := Nat.pos_of_ne_zero he0
  have hsub : s.divisors ∪ e.divisors ⊆ M.divisors := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Nat.mem_divisors]
    rcases hx with hx | hx
    · exact ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) hs, hM⟩
    · exact ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) he, hM⟩
  have hlt : ∀ x ∈ s.divisors ∪ e.divisors, x < max s e + 1 := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · have hxs : x ≤ s := Nat.le_of_dvd hspos (Nat.dvd_of_mem_divisors hx)
      omega
    · have hxe : x ≤ e := Nat.le_of_dvd hepos (Nat.dvd_of_mem_divisors hx)
      omega
  have hinter : s.divisors ∩ e.divisors = (Nat.gcd s e).divisors := by
    ext x
    simp only [Finset.mem_inter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hxs, -⟩, hxe, -⟩
      exact ⟨Nat.dvd_gcd hxs hxe, hg0⟩
    · rintro ⟨hxg, -⟩
      exact ⟨⟨dvd_trans hxg (Nat.gcd_dvd_left s e), hs0⟩,
        ⟨dvd_trans hxg (Nat.gcd_dvd_right s e), he0⟩⟩
  have h1 := Finset.sum_union_inter (s₁ := s.divisors) (s₂ := e.divisors) (f := id)
  rw [hinter] at h1
  simp only [id_eq] at h1
  have hle : (s.divisors ∪ e.divisors).sum id ≤ Psi M (max s e + 1) :=
    Psi_ge_sum hsub hlt
  simp only [id_eq] at hle
  show (∑ x ∈ s.divisors, x) + (∑ x ∈ e.divisors, x)
      ≤ Psi M (max s e + 1) + (∑ x ∈ (Nat.gcd s e).divisors, x)
  omega

end Erdos470
