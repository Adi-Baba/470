import Erdos470.RmidResid
import Mathlib.Tactic

/-!
# Wave-5 W5-03 (R1): margin1 for q > 97 — proved components

Imports integrated `Erdos470.RmidResid` (hence `RmidBase`).

Components (exact setting: M odd deficient, q prime > pmax(M),
2q/(q+1) < I(M) < 2, encoded in Nat form as `q * d < sigma M` and
`sigma M + d = 2 * M` with `1 ≤ d`, where `d = d(M) = 2M - sigma M`;
the equivalence `2q/(q+1) < sigma M / M ↔ q * d < sigma M` is elementary
cross-multiplication, cf. wave5_03_margin1.md §2):

* `Psi_eq_sigma_of_lt`: if `M < q` then `Psi M q = sigma M`
  (all divisors of M are `< q`).
* `margin1_of_M_lt_q`: if `M < q`, `q` an odd prime, `M` odd,
  `sigma M + d = 2M`, `1 ≤ d`, `q * d < sigma M`, then `q + 2 ≤ Psi M q`.
  I.e. margin1 holds unconditionally in the case `q > M`
  (the hypothetical margin failure would force `d(M) = 1`, and then
  admissibility `q < sigma M = 2M - 1` with both odd gives
  `sigma M ≥ q + 2`).
* `Psi_add_eq_sigma_of_second_lt`: if every proper divisor of M is `< q`
  (equivalently `M / pmin < q`, i.e. `⌊M/q⌋ < pmin`), then
  `Psi M q + M = sigma M`.
* `d_le_two_and_M_le_of_second_lt`: in that case, if margin1 fails
  (`Psi M q ≤ q + 1`) and `q ≥ 5`, then `d ≤ 2` and `M ≤ q + 2`.
  Hence a margin failure with `⌊M/q⌋ < pmin` forces
  `d(M) ∈ {1, 2}` and `M = q + 2` (M = q is excluded since q ∤ M).
-/

namespace Erdos470

/-- If `M < q`, every divisor of `M` is `< q`, so `Psi M q = sigma M`. -/
theorem Psi_eq_sigma_of_lt {M q : ℕ} (hM : M ≠ 0) (h : M < q) :
    Psi M q = sigma M := by
  unfold Psi sigma
  apply Finset.sum_congr rfl
  intro d hd
  have hdM : d ∣ M := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < M := Nat.pos_of_ne_zero hM
  have hdle : d ≤ M := Nat.le_of_dvd hdpos hdM
  rw [if_pos (by omega)]

/-- **Margin1 holds when `q > M`** (odd case). The admissibility
hypotheses are encoded as `sigma M + d = 2 * M`, `1 ≤ d`,
`q * d < sigma M` (equivalent to `2q/(q+1) < I(M) < 2` for `d = 2M - sigma M`). -/
theorem margin1_of_M_lt_q {M q d : ℕ} (hM : 0 < M) (hq : q.Prime) (hqodd : Odd q)
    (hMlt : M < q) (hσd : sigma M + d = 2 * M) (hd1 : 1 ≤ d)
    (hqd : q * d < sigma M) :
    q + 2 ≤ Psi M q := by
  rw [Psi_eq_sigma_of_lt (by omega) hMlt]
  -- d = 1: q * d < sigma M ≤ 2M - 1 < 2q, and q ≥ 3
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    obtain ⟨k, hk⟩ := hqodd
    omega
  have hd_eq : d = 1 := by
    by_contra hne
    have hd2 : 2 ≤ d := by omega
    have h1 : q * 2 ≤ q * d := Nat.mul_le_mul_left q hd2
    have h2 : sigma M ≤ 2 * M := by omega
    omega
  subst hd_eq
  simp at hqd
  -- sigma M = 2M - 1 is odd, q odd, q < sigma M  =>  q + 2 ≤ sigma M
  have hσ : sigma M + 1 = 2 * M := by omega
  obtain ⟨a, ha⟩ := hqodd
  omega

/-- If every proper divisor of `M` is `< q`, then
`Psi M q + M = sigma M` (the divisors `< q` are all divisors except `M`). -/
theorem Psi_add_eq_sigma_of_second_lt {M q : ℕ} (hM : M ≠ 0) (hq : 1 ≤ q) (hqM : q ≤ M)
    (hsecond : ∀ d : ℕ, d ∣ M → d < M → d < q) :
    Psi M q + M = sigma M := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have hmem : M ∈ M.divisors := Nat.mem_divisors.mpr ⟨dvd_refl M, hM⟩
  have hset : M.divisors.filter (fun d => d ≤ q - 1) = M.divisors.erase M := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hdmem, hdle⟩
      have hdM : d ∣ M := (Nat.mem_divisors.mp hdmem).1
      have hdne : d ≠ M := by
        intro heq
        subst heq
        omega
      exact ⟨hdne, hdmem⟩
    · rintro ⟨hdne, hdmem⟩
      have hdM : d ∣ M := (Nat.mem_divisors.mp hdmem).1
      have hdltM : d < M := by
        have hdle : d ≤ M := Nat.le_of_dvd hMpos hdM
        omega
      have := hsecond d hdM hdltM
      exact ⟨hdmem, by omega⟩
  have hPsi : Psi M q = ∑ d ∈ M.divisors.erase M, d := by
    have hqeq : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hqeq]
    rw [Psi_eq_sum_filter M (q - 1), hset]
    simp only [id_eq]
  have hsum := Finset.add_sum_erase M.divisors id hmem
  simp only [id_eq] at hsum
  have hsig : (∑ d ∈ M.divisors, d) = sigma M := rfl
  rw [hsig] at hsum
  omega

/-- **Arithmetic core (ℤ form)**: `sigma + d = 2M`, `q * d < sigma`,
`M ≤ q + d + 1`, `5 ≤ q`, `1 ≤ d` imply `d ≤ 2`. -/
theorem d_le_two_aux {M q d σ : ℤ} (hσd : σ + d = 2 * M) (hqd : (q : ℤ) * d < σ)
    (hMle : M ≤ q + d + 1) (hq : 5 ≤ q) (hd : 1 ≤ d) : d ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hd3 : (3 : ℤ) ≤ d := by omega
  have hmul : (3 : ℤ) * (q - 1) ≤ d * (q - 1) :=
    mul_le_mul_of_nonneg_right hd3 (by omega)
  nlinarith

/-- **Margin failure in the `⌊M/q⌋ < pmin` case forces `d ≤ 2`, `M ≤ q + 2`.**
Hypotheses: `Psi M q + M = sigma M` (from `Psi_add_eq_sigma_of_second_lt`),
`sigma M + d = 2 * M`, `1 ≤ d`, `q * d < sigma M`, `q ≤ M`, `5 ≤ q`,
`M` odd, `q` odd, and margin1 failure `Psi M q ≤ q + 1`. -/
theorem d_le_two_and_M_le_of_second_lt {M q d : ℕ} (hq : 5 ≤ q) (hqM : q ≤ M)
    (hMle : Psi M q + M = sigma M) (hσd : sigma M + d = 2 * M) (hd1 : 1 ≤ d)
    (hqd : q * d < sigma M) (hf : Psi M q ≤ q + 1)
    (hModd : Odd M) (hqodd : Odd q) :
    d ≤ 2 ∧ M ≤ q + 2 := by
  have hM1 : M ≤ q + d + 1 := by omega
  have hdz : (d : ℤ) ≤ 2 := by
    have h1 : ((sigma M : ℤ) + (d : ℤ) = 2 * (M : ℤ)) := by exact_mod_cast hσd
    have h2 : (q : ℤ) * (d : ℤ) < (sigma M : ℤ) := by exact_mod_cast hqd
    have h3 : (M : ℤ) ≤ (q : ℤ) + (d : ℤ) + 1 := by exact_mod_cast hM1
    have h4 : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have h5 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
    exact d_le_two_aux h1 h2 h3 h4 h5
  have hd2 : d ≤ 2 := by exact_mod_cast hdz
  refine ⟨hd2, ?_⟩
  obtain ⟨a, ha⟩ := hModd
  obtain ⟨b, hb⟩ := hqodd
  omega

end Erdos470
