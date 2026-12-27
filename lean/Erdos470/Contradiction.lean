import Erdos470.Defs
import Erdos470.Fringe
import Mathlib.Tactic

/-!
# The (R) proof by contradiction — scaffolding, locks, and the residual

This module organizes the density bound `(R)` (§1.3 of `PROOF_STATUS.md`, notes
`research/PROOF_NOTES/04_density_bound_R.md`) as a **proof by contradiction**.
Assume a counterexample exists and take the **first** window divisor `D` at which
`(★)` fails (`BadFirst`).  The architecture:

* **Lock 3** (`badFirst_ppBelow`): the failure forces the prime-power budget down,
  `ppBelow M D < D − 24`, where `ppBelow M D` is the sum of the **prime-power**
  divisors of `M` below `D` (every prime power is a distinct divisor, so their sum
  lower-bounds `Ψ_M(D)`).  `badFirst_ge25` is the elementary window: no violation
  at `D ≤ 24`.  `badFirst_doubling`: at the previous divisor `a` (where `(★)`
  holds by firstness) the counterexample must jump: `2a < D`.
* **Lock 1** (`I_div_mono`, `I_lt_two_of_Deficient`, `I_gt_of_admissible`): the
  abundancy index `I(n) = σ(n)/n` is monotone under divisibility, deficiency reads
  `I < 2`, admissibility reads `I > 2q/(q+1)`.  For a counterexample `I` is trapped
  in a narrow window just below `2` — which is what forces small prime factors.
* **Inventory claim** (`inventoryClaim`): the sole remaining number-theoretic input:
  in the residual regime (`25 ≤ D < q`) an odd deficient admissible carrier `M`
  has its divisors below `D` sum to at least `D − 24` (equivalently `(★)`:
  `Ψ'_M(D) ≥ 2D − 24`).  This is the density bound `(R)`, and it is the one open
  hypothesis.  (The earlier `ppBelow` form was **false** — counterexample
  `M = 57015 = 3²·5·7·181`, `D = 181`, where `ppBelow = 24 < 157 = D − 24`.)

  **Correction 2026-12-26 (wave-1 swarm #01, exact):** `inventoryClaim` as stated (under
  `p_min ≤ 23` / residual `25 ≤ D < q`) is **FALSE**: squarefree
  `M` = product of `3,29,31,…,163`, `q = 167` is admissible but
  `Ψ'_M(29) = 33 < 34 = 2·29 − 24`.  The conditional theorems below remain proved, but the
  hypothesis route is vacuous in that regime; the corrected targets are `(R_max)`
  (`p_max ≤ 23`) and the deferred-divisor assembly `(Rmid)/(Rdef)` (see `PROOF_STATUS.md` C5).

`star_of_inventory` + `no_BadFirst_of_inventory` assemble the contradiction;
`inv_warm_dvd3` proves the first unconditional slice of the inventory claim
(`3 ∣ M`, `D = p ≤ 27`).  Everything here is proved with **0 `sorry`**; the open
mathematical content of `(R)` is isolated in exactly one hypothesis.
-/

open Finset Nat

namespace Erdos470
namespace Contradiction

/-- A prime power: some prime `r` to a positive power `k`. -/
def isPPow (e : ℕ) : Prop := ∃ r k, Nat.Prime r ∧ 1 ≤ k ∧ e = r ^ k

noncomputable local instance : DecidablePred isPPow := fun _ => Classical.propDecidable _

/-- The sum of the prime-power divisors of `M` strictly below `D`. -/
noncomputable def ppBelow (M D : ℕ) : ℕ :=
  ((M.divisors.filter (fun e => e < D ∧ isPPow e)).sum id)

/-- **First-violation data**: `M` odd, deficient, `q` an admissibility prime
(`2 − I(M) < 2/(q+1)`) above the largest prime factor `p` of `M`, and `D ∣ M` with
`D < q` a window divisor at which `(★)` **fails** (`hfail`). -/
structure BadFirst where
  M : ℕ
  D : ℕ
  p : ℕ
  q : ℕ
  hM : 0 < M
  hodd : Odd M
  hp : Nat.Prime p
  hq : Nat.Prime q
  hpq : p < q
  hpmax : ∀ r : ℕ, r ∣ M → Nat.Prime r → r ≤ p
  hdef : Deficient M
  hadm : 2 - I M < 2 / ((q : ℚ) + 1)
  hDv : D ∣ M
  hDq : D < q
  hfail : (Psi M (D + 1) : ℤ) < (2 : ℤ) * D - 24

section PsiBasics

/-- `Ψ_M(D+1) = Ψ_M(D) + D` whenever `D ∣ M`, `M ≠ 0`. -/
lemma Psi_succ_dvd {M D : ℕ} (hD : D ∣ M) (hM : M ≠ 0) :
    Psi M (D + 1) = Psi M D + D := by
  unfold Psi
  have key : (∑ d ∈ M.divisors, if d < D + 1 then d else 0)
      = ∑ d ∈ M.divisors, ((if d < D then d else 0) + if d = D then d else 0) := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rcases lt_trichotomy d D with h | h | h
    · have h1 : d < D + 1 := by omega
      have h2 : ¬ d = D := by omega
      rw [if_pos h1, if_pos h, if_neg h2]
      omega
    · rw [h]
      have h1 : D < D + 1 := by omega
      have h2 : ¬ D < D := by omega
      rw [if_pos h1, if_neg h2, if_pos rfl]
      omega
    · have h1 : ¬ d < D + 1 := by omega
      have h2 : ¬ d < D := by omega
      have h3 : ¬ d = D := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]
  rw [key, Finset.sum_add_distrib]
  have hs : (∑ d ∈ M.divisors, if d = D then d else 0) = D := by
    rw [Finset.sum_ite_eq']
    rw [if_pos (Nat.mem_divisors.mpr ⟨hD, hM⟩)]
  rw [hs]

/-- The window sum is at least `D` itself when `D ∣ M`, `M > 0`. -/
lemma D_le_Psi_succ {M D : ℕ} (hD : D ∣ M) (hM : 0 < M) :
    (D : ℤ) ≤ (Psi M (D + 1) : ℤ) := by
  have hmem : D ∈ M.divisors := Nat.mem_divisors.mpr ⟨hD, Nat.ne_of_gt hM⟩
  have h := Finset.single_le_sum
    (f := fun d : ℕ => ((if d < D + 1 then d else 0 : ℕ) : ℤ))
    (fun _ _ => Nat.cast_nonneg _) hmem
  calc (D : ℤ)
      = ((if D < D + 1 then D else 0 : ℕ) : ℤ) := by
        simp
    _ ≤ ∑ d ∈ M.divisors, ((if d < D + 1 then d else 0 : ℕ) : ℤ) := h
    _ = (Psi M (D + 1) : ℤ) := by
        unfold Psi
        rw [Nat.cast_sum]

end PsiBasics

section Lock1

/-- The reciprocal form of `I(n) = σ(n)/n`. -/
lemma I_recip {n : ℕ} (hn : 0 < n) : I n = ∑ d ∈ n.divisors, ((d : ℚ)⁻¹) := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsum : (sigma n : ℚ) = ∑ d ∈ n.divisors, (n : ℚ) / (d : ℚ) := by
    have h' : ∑ d ∈ n.divisors, (n / d : ℕ) = sigma n := by
      have := Nat.sum_div_divisors n (fun x : ℕ => x)
      simpa [sigma] using this
    rw [← h', Nat.cast_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    obtain ⟨hdv, _⟩ := Nat.mem_divisors.mp hd
    rw [Nat.cast_div hdv (Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdv hn).ne')]
  have hdn : ∑ d ∈ n.divisors, ((d : ℚ)⁻¹)
      = (∑ d ∈ n.divisors, (n : ℚ) / (d : ℚ)) / (n : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    obtain ⟨hdv, hne⟩ := Nat.mem_divisors.mp hd
    have hd0 : (d : ℚ) ≠ 0 := by
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdv hn
      exact_mod_cast hdpos.ne'
    field_simp [hd0, hnq]
  unfold I
  rw [hsum, ← hdn]

/-- **Lock 1**: `A ∣ M ⟹ I(A) ≤ I(M)`. -/
lemma I_div_mono {A M : ℕ} (h : A ∣ M) (hM : 0 < M) : I A ≤ I M := by
  have hA : A ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at h
    omega
  have hsub : A.divisors ⊆ M.divisors := by
    intro e he
    obtain ⟨hev, _⟩ := Nat.mem_divisors.mp he
    exact Nat.mem_divisors.mpr ⟨hev.trans h, Nat.ne_of_gt hM⟩
  calc I A = ∑ d ∈ A.divisors, ((d : ℚ)⁻¹) := I_recip (Nat.pos_of_ne_zero hA)
    _ ≤ ∑ d ∈ M.divisors, ((d : ℚ)⁻¹) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    _ = I M := (I_recip hM).symm

/-- Deficiency in `I`-language. -/
lemma I_lt_two_of_Deficient {M : ℕ} (h : Deficient M) (hM : 0 < M) : I M < 2 := by
  unfold Deficient deficiency at h
  have hz : (sigma M : ℤ) < 2 * M := by linarith
  unfold I
  rw [div_lt_iff₀ (by positivity : (0:ℚ) < (M : ℚ))]
  exact_mod_cast hz

/-- Admissibility in `I`-language: `I(M) > 2q/(q+1)`. -/
lemma I_gt_of_admissible {M q : ℕ} (h : 2 - I M < 2 / ((q : ℚ) + 1)) :
    (2 * q : ℚ) / ((q : ℚ) + 1) < I M := by
  have h2 : ((2 : ℚ) * q) / ((q : ℚ) + 1) = 2 - 2 / ((q : ℚ) + 1) := by
    field_simp
    ring
  linarith

end Lock1

section Lock3

/-- The prime-power divisor sum is a lower bound for `Ψ_M(D)`. -/
lemma ppBelow_le_Psi (M D : ℕ) : (ppBelow M D : ℤ) ≤ (Psi M D : ℤ) := by
  have h : ppBelow M D ≤ Psi M D := by
    unfold ppBelow Psi
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum (fun e _ => ?_)
    by_cases he : e < D ∧ isPPow e
    · rw [if_pos he, if_pos he.1]
      exact le_rfl
    · rw [if_neg he]
      split <;> omega
  exact_mod_cast h

/-- **Lock 3**: a violation forces the prime-power budget down. -/
lemma badFirst_ppBelow (h : BadFirst) :
    (ppBelow h.M h.D : ℤ) < (h.D : ℤ) - 24 := by
  have hpsi : (Psi h.M (h.D + 1) : ℤ) = (Psi h.M h.D : ℤ) + h.D := by
    exact_mod_cast Psi_succ_dvd h.hDv (Nat.ne_of_gt h.hM)
  have : (Psi h.M h.D : ℤ) < (h.D : ℤ) - 24 := by linarith [h.hfail, hpsi]
  exact lt_of_le_of_lt (ppBelow_le_Psi h.M h.D) this

/-- The elementary window: no violation at `D ≤ 24`. -/
lemma badFirst_ge25 (h : BadFirst) : 25 ≤ h.D := by
  have := D_le_Psi_succ h.hDv h.hM
  by_contra hlt
  have h2 : (2 : ℤ) * h.D - 24 ≤ (h.D : ℤ) := by linarith
  linarith [h.hfail]

/-- **Lock 3 refinement (doubling).**  At the previous divisor `a` of `M` — the
largest one below `D`, where `(★)` holds — a violation must jump: `2a < D`. -/
lemma badFirst_doubling (h : BadFirst) (a : ℕ) (ha : a ∈ h.M.divisors) (haD : a < h.D)
    (hmax : ∀ e ∈ h.M.divisors, e < h.D → e ≤ a)
    (ha_ok : ((2 : ℤ) * a - 24) ≤ (Psi h.M (a + 1) : ℤ)) :
    (2 : ℤ) * a < (h.D : ℤ) := by
  have had : a ∣ h.M := (Nat.mem_divisors.mp ha).1
  have hpsi_a : (Psi h.M (a + 1) : ℤ) = (Psi h.M a : ℤ) + a := by
    exact_mod_cast Psi_succ_dvd had (Nat.ne_of_gt h.hM)
  have hge : ((a : ℤ) - 24) ≤ (Psi h.M a : ℤ) := by linarith [ha_ok, hpsi_a]
  have hn : ∑ e ∈ h.M.divisors, (if e < h.D then e else 0)
      = (∑ e ∈ h.M.divisors, (if e < a then e else 0)) + a := by
    have hpt : ∀ e ∈ h.M.divisors, (if e < h.D then e else 0)
        = (if e < a then e else 0) + (if e = a then e else 0) := by
      intro e he
      rcases lt_trichotomy e a with h2 | h2 | h2
      · have hD2 : e < h.D := lt_trans h2 haD
        rw [if_pos hD2, if_pos h2, if_neg (Nat.ne_of_lt h2)]
        omega
      · rw [h2]
        rw [if_pos haD, if_neg (Nat.lt_irrefl a), if_pos rfl]
        omega
      · by_cases hltD : e < h.D
        · exfalso
          have := hmax e he hltD
          omega
        · have hne : ¬ e = a := by omega
          rw [if_neg hltD, if_neg (by omega), if_neg hne]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have hs : (∑ e ∈ h.M.divisors, if e = a then e else 0) = a := by
      rw [Finset.sum_ite_eq']
      rw [if_pos ha]
    rw [hs]
  have hkey : (Psi h.M h.D : ℤ) = (Psi h.M a : ℤ) + a := by
    unfold Psi
    exact_mod_cast hn
  have hDp : (Psi h.M (h.D + 1) : ℤ) = (Psi h.M h.D : ℤ) + h.D := by
    exact_mod_cast Psi_succ_dvd h.hDv (Nat.ne_of_gt h.hM)
  have hlt' : (Psi h.M h.D : ℤ) < (h.D : ℤ) - 24 := by linarith [h.hfail, hDp]
  linarith [hkey, hge]

end Lock3

section Assembly

/-- **The inventory claim** — the sole remaining mathematical content of `(R)`:
in the residual regime an odd deficient admissible carrier has its divisors below
**⚠ AUDIT 2026-12-27: FALSE AS STATED in residual regime (Psi'_M(29)=33<34 cert; module header). Do not cite as proved.**
`D` sum to at least `D − 24` (the density bound `(R)`). -/
def inventoryClaim : Prop :=
  ∀ (M D p q : ℕ), 0 < M → Odd M → Nat.Prime p → Nat.Prime q → p < q →
    (∀ r : ℕ, r ∣ M → Nat.Prime r → r ≤ p) →
    Deficient M → (2 - I M < 2 / ((q : ℚ) + 1)) →
    D ∣ M → D < q → 25 ≤ D →
    ((D : ℤ) - 24 ≤ (Psi M D : ℤ))

/-- `(★)` for every window divisor of an admissible carrier, from the inventory claim. -/
theorem star_of_inventory (hinv : inventoryClaim)
    {M D p q : ℕ} (hM : 0 < M) (hodd : Odd M) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hpmax : ∀ r : ℕ, r ∣ M → Nat.Prime r → r ≤ p) (hdef : Deficient M)
    (hadm : 2 - I M < 2 / ((q : ℚ) + 1)) (hD : D ∣ M) (hDq : D < q) :
    ((2 : ℤ) * D - 24 ≤ (Psi M (D + 1) : ℤ)) := by
  rcases Nat.lt_or_ge D 25 with h25 | h25
  · have := D_le_Psi_succ hD hM
    linarith
  · have hge := hinv M D p q hM hodd hp hq hpq hpmax hdef hadm hD hDq h25
    have hDp : (Psi M (D + 1) : ℤ) = (Psi M D : ℤ) + D := by
      exact_mod_cast Psi_succ_dvd hD (Nat.ne_of_gt hM)
    linarith

/-- **The contradiction**: the inventory claim eliminates every counterexample. -/
theorem no_BadFirst_of_inventory (hinv : inventoryClaim) (h : BadFirst) : False := by
  have hstar := star_of_inventory hinv h.hM h.hodd h.hp h.hq h.hpq
    h.hpmax h.hdef h.hadm h.hDv h.hDq
  exact absurd h.hfail (by linarith [hstar])

/-- **First unconditional slice of the inventory claim** (`d = 1` warm-up): if
`3 ∣ M` and `D = p` is prime with `3 < p ≤ 27`, the prime power `3` alone covers the
budget, so `(★)` holds at `p`. -/
theorem inv_warm_dvd3 (M p : ℕ) (hM : 0 < M) (h3 : 3 ∣ M) (_hp : Nat.Prime p) (hgt : 3 < p)
    (hle : p ≤ 27) (hD : p ∣ M) : ((2 : ℤ) * p - 24 ≤ (Psi M (p + 1) : ℤ)) := by
  have hpB : ((p : ℤ) - 24) ≤ (ppBelow M p : ℤ) := by
    have h3pp : isPPow 3 := ⟨3, 1, Nat.prime_three, by omega, by simp⟩
    have hmem : 3 ∈ (M.divisors.filter (fun e => e < p ∧ isPPow e)) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h3, Nat.ne_of_gt hM⟩, ⟨hgt, h3pp⟩⟩
    have : (3 : ℕ) ≤ ppBelow M p := by
      unfold ppBelow
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    have : (p : ℤ) ≤ 27 := by exact_mod_cast hle
    linarith
  have hpsi := ppBelow_le_Psi M p
  have hDp : (Psi M (p + 1) : ℤ) = (Psi M p : ℤ) + p := by
    exact_mod_cast Psi_succ_dvd hD (Nat.ne_of_gt hM)
  linarith

end Assembly

end Contradiction
end Erdos470
