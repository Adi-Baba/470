import Erdos470.Regime2
import Erdos470.Final
import Mathlib.Tactic

/-!
W13-C (GEND sigma-gap centre): abstract residue-hole components.

1. `w13_exists_mod_eq_two`: any `p` consecutive integers contain one `= 2 [MOD p]`.
2. `w13_centre_length_lt`: if every `x = 2 [MOD p]` is a hole of `Sumset B`,
   a centred interval `[A, W-A] subseteq Sumset B` (`W = sum B`, `2A <= W`)
   has length `< p`, i.e. `W + 1 < 2A + p`.
3. `w13_centre_gt_p_of_W_ge`: consequently `A > p` once `W >= 3p - 1`
   (the `A*_full > pmax` mechanism for the sigma-gap digit argument:
   in the application `p` is the gap prime, `W = cap M`, and residue
   `2 [MOD p]` is a hole because the low base-`p` digit lies in
   `Sumset U.divisors`, which does not contain `2` for odd `U` --
   see `w13_two_not_mem_sumset_of_odd`).
4. `w13_no_centred_of_gap`: general-`s` form of the integrated
   `no_centered_of_gap` (`GendHseg`, only `s = 2U-1`): subset sums of a
   batch `B` with total `s + p` avoiding the open gap `(s, p)`
   (`s + 1 < p`) admit no centred interval at all (`2A <= s+p`).
   Application: `B = B1(p)`, `s = sigma(U)`.
-/

namespace Erdos470

open Finset

/-- Any `p` consecutive integers contain one congruent to `2` modulo `p`
    (`2 < p`). -/
theorem w13_exists_mod_eq_two {A p W : ℕ} (hp2 : 2 < p) (hlen : A + p - 1 ≤ W) :
    ∃ x : ℕ, A ≤ x ∧ x ≤ W ∧ x % p = 2 := by
  have hp0 : 0 < p := by omega
  have hinj : Set.InjOn (fun i => (A + i) % p) (Finset.range p) := by
    intro i hi j hj hij
    have hi : i < p := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj : j < p := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have hmod : (A + i) % p = (A + j) % p := hij
    have h2 : i % p = j % p := by
      have hmodeq : A + i ≡ A + j [MOD p] := hmod
      exact Nat.ModEq.add_left_cancel' A hmodeq
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
    exact h2
  have hcard : ((Finset.range p).image (fun i => (A + i) % p)).card = p := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (Finset.range p).image (fun i => (A + i) % p) ⊆ Finset.range p := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp0)
  have heq : (Finset.range p).image (fun i => (A + i) % p) = Finset.range p :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have h2mem : 2 ∈ (Finset.range p).image (fun i => (A + i) % p) := by
    rw [heq]; exact Finset.mem_range.mpr hp2
  obtain ⟨i, hi, hi2⟩ := Finset.mem_image.mp h2mem
  have hi_lt : i < p := Finset.mem_range.mp hi
  exact ⟨A + i, by omega, by omega, hi2⟩

/-- **Residue-hole length bound.** If every `x % p = 2` is outside
    `Sumset B`, then a centred interval `[A, (sum B) - A] subseteq Sumset B`
    with `2A <= sum B` satisfies `(sum B) + 1 < 2A + p` (length `< p`). -/
theorem w13_centre_length_lt {B : Finset ℕ} {A p : ℕ} (hp2 : 2 < p)
    (hhole : ∀ x : ℕ, x % p = 2 → x ∉ Sumset B)
    (hsub : Set.Icc A ((∑ s ∈ B, s) - A) ⊆ Sumset B) (h2A : 2 * A ≤ ∑ s ∈ B, s) :
    (∑ s ∈ B, s) + 1 < 2 * A + p := by
  by_contra hcon
  have hcon : 2 * A + p ≤ (∑ s ∈ B, s) + 1 := by omega
  -- hcon: 2A + p <= W + 1, so A + p - 1 <= W - A
  have hlen : A + p - 1 ≤ (∑ s ∈ B, s) - A := by omega
  obtain ⟨x, hxA, hxW, hxmod⟩ := w13_exists_mod_eq_two hp2 hlen
  exact hhole x hxmod (hsub ⟨hxA, hxW⟩)

/-- Corollary: the centre constant exceeds `p` once the total is large:
    `3p - 1 <= W` forces `p < A`. -/
theorem w13_centre_gt_p_of_W_ge {B : Finset ℕ} {A p : ℕ} (hp2 : 2 < p)
    (hhole : ∀ x : ℕ, x % p = 2 → x ∉ Sumset B)
    (hsub : Set.Icc A ((∑ s ∈ B, s) - A) ⊆ Sumset B) (h2A : 2 * A ≤ ∑ s ∈ B, s)
    (hW : 3 * p - 1 ≤ ∑ s ∈ B, s) : p < A := by
  have hlt := w13_centre_length_lt hp2 hhole hsub h2A
  omega

/-- `2` is not a subset sum of a finset of odd naturals. -/
theorem w13_two_not_mem_sumset_of_odd {S : Finset ℕ} (hS : ∀ t ∈ S, Odd t) :
    2 ∉ Sumset S := by
  intro hmem
  simp only [Sumset, Set.mem_setOf_eq] at hmem
  obtain ⟨T, hT, hsum⟩ := hmem
  have hsub1 : T ⊆ {1} := by
    intro t ht
    have htodd := hS t (hT ht)
    have htle : t ≤ 2 := by
      have h := Finset.single_le_sum (f := fun x : ℕ => x)
        (fun i _ => Nat.zero_le i) ht
      omega
    obtain ⟨k, hk⟩ := htodd
    simp only [Finset.mem_singleton]
    omega
  have hle : (∑ t ∈ T, t) ≤ ∑ t ∈ ({1} : Finset ℕ), t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun i _ _ => Nat.zero_le i)
  simp at hle
  omega

/-- **General-`s` B1 gap lemma** (generalises `no_centered_of_gap`,
    which is the case `s = 2U - 1`). If `Sumset B` avoids the open gap
    `(s, p)` with `s + 1 < p` and `sum B = s + p`, there is no centred
    interval `[A, (sum B) - A] subseteq Sumset B` with `2A <= sum B`. -/
theorem w13_no_centred_of_gap {B : Finset ℕ} {s p A : ℕ}
    (hgap : s + 1 < p) (hW : (∑ t ∈ B, t) = s + p)
    (hno : ∀ x : ℕ, s < x → x < p → x ∉ Sumset B) (h2A : 2 * A ≤ s + p) :
    ¬ Set.Icc A ((∑ t ∈ B, t) - A) ⊆ Sumset B := by
  intro hsub
  by_cases hA : A ≤ s
  · have hmem : p - 1 ∈ Sumset B := hsub ⟨by omega, by omega⟩
    exact hno (p - 1) (by omega) (by omega) hmem
  · by_cases hAp : A < p
    · have hmem : A ∈ Sumset B := hsub ⟨le_refl A, by omega⟩
      exact hno A (by omega) hAp hmem
    · omega

/-! ## Repaired H5 (wave13#03 §5): exclude GENDend, direct branch for GEND -/

/-- **GENDend** (`M = U·p^α`, `p > σ(U)+1` last prime): the σ-gap-at-end
configuration in which `A ≤ pmax` emergence provably fails (digitwise
Minkowski argument, `wave13_03_gend.md` Thm B1/F1). -/
def w13GENDend (M : ℕ) : Prop :=
  ∃ U p α : ℕ, M = U * p ^ α ∧ 1 ≤ α ∧ p.Prime ∧ Nat.Coprime U p ∧
    Odd U ∧ sigma U + 1 < p ∧ ∀ r : ℕ, r.Prime → r ∣ M → r ≤ p

/-- **Repaired H5-centre** (`w8CentreTopJ` with `¬GENDend` antecedent):
the literal `w8CentreTopJ`/`centre_hypothesis` (ht88 form) is FALSE on
GEND instances with small `q` (conditional on an odd almost-perfect `U`);
under `¬GENDend` the B1 obstruction disappears. Capstone restructure
(replacing `w8CentreTopJ` by this + `w13GENDdirect`) is wave-14 work. -/
def w13CentreTopJ' : Prop :=
  ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
    (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime →
    (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
    88 ≤ cap M - dnat M * q → ¬ w13GENDend M →
    ∃ (A X J PJ PJ1 : ℕ) (S : Finset ℕ),
      M ≠ 0 ∧ (∀ p ∈ S, p.Prime ∧ p ∣ M) ∧
      Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
        ⊆ Sumset (divisorBatchLE M X) ∧
      2 * A ≤ ∑ s ∈ divisorBatchLE M X, s ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ PJ →
        D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1) ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ < D → D ≤ PJ1 →
        (∀ T ∈ S.powersetCard J, (∏ p ∈ T, p) < D) ∧
        D + 2 * A ≤ E S J
          + (∑ T ∈ (S.powersetCard (J + 1)).filter
              (fun T => (∏ p ∈ T, p) ≤ PJ), ∏ p ∈ T, p) + 1) ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ1 < D →
        D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1) ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q

/-- **GEND direct branch** (R-C): for GEND instances with `dq ≤ cap`, the
Main-Lemma leaf needs the point membership `dq ∈ Σ(M)` (then the
complement trick closes `Mq`); centre cannot work (F1/F2). -/
def w13GENDdirect : Prop :=
  ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M → q.Prime →
    (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M → w13GENDend M →
    dnat M * q ∈ Sumset M.properDivisors

end Erdos470
