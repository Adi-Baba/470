import Erdos470.CentreBridge
import Erdos470.CentreNecessity
import Mathlib.Tactic.IntervalCases

/-!
Wave2 skeptic vacuity lemma (scratch only): the seed+growth hypotheses of
`CentreBridge.centre_of_seed_and_growth` (and its `_Psi` / `_base_doubling`
variants, which share the same seed hypothesis) are jointly unsatisfiable
for any strictly monotone enumeration `a` of a finset of naturals all of
whose elements are `1` or `>= 29`, with `a 0 = 1`, `29 <= a 1`, and at
least 3 enumerated terms.  This is the Regime-II situation
(`p_min >= 29`, proper divisors): seed fails for `i0 >= 2` by
complementation (`2` is not a subset sum), growth fails for `i0 = 0, 1`.
-/
namespace Erdos470

open Finset

theorem seed_growth_vacuous {a : ℕ → ℕ} {k i₀ : ℕ} (ha : StrictMono a)
    (hi₀ : i₀ < k) (hk : 2 < k) (ha0 : a 0 = 1) (ha1 : 29 ≤ a 1)
    (hsmall : ∀ x ∈ (Finset.range k).image a, x = 1 ∨ 29 ≤ x)
    (hseed : Set.Icc (a i₀) (asum a (i₀ + 1)) ⊆
      Sumset ((Finset.range (i₀ + 1)).image a))
    (hgrowth : GrowthCond a k i₀) : False := by
  rcases Nat.lt_or_ge i₀ 2 with hlt | hge
  · interval_cases i₀
    · -- i0 = 0: growth at m = 1
      have h := hgrowth 1 (by norm_num) (by omega)
      unfold asum at h
      simp [ha0] at h
      omega
    · -- i0 = 1: growth at m = 2
      have h := hgrowth 2 (by norm_num) hk
      have hasum : asum a 2 = a 0 + a 1 := by
        unfold asum; simp [Finset.sum_range_succ]
      rw [hasum, ha0] at h
      have h12 : a 1 < a 2 := ha (by norm_num)
      omega
  · -- i0 >= 2: seed impossible by complementation
    set S₀ := (Finset.range (i₀ + 1)).image a with hS₀
    have hsub : ∀ x ∈ S₀, x = 1 ∨ 29 ≤ x := by
      intro x hx
      apply hsmall
      rw [hS₀] at hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)), rfl⟩
    have h2 : (2 : ℕ) ∉ Sumset S₀ :=
      small_not_mem_sumset hsub (by norm_num) (by norm_num)
    -- T = asum a (i0+1) >= a 1 + a i0 >= a i0 + 29
    have hTge : a 1 + a i₀ ≤ asum a (i₀ + 1) := by
      have hsubset : ({1, i₀} : Finset ℕ) ⊆ Finset.range (i₀ + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (s := ({1, i₀} : Finset ℕ)) (t := Finset.range (i₀ + 1)) (f := a)
        hsubset (fun i _ _ => Nat.zero_le (a i))
      have hpair : a 1 + a i₀ = ∑ j ∈ ({1, i₀} : Finset ℕ), a j := by
        rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ i₀)]
      rw [hpair]
      exact hle
    have hT : asum a (i₀ + 1) = ∑ s ∈ S₀, s := asum_eq_sum_image ha (i₀ + 1)
    have hmem : asum a (i₀ + 1) - 2 ∈ Sumset S₀ := by
      apply hseed
      constructor <;> omega
    have hcompl := Sumset.compl hmem
    rw [← hT] at hcompl
    have h2eq : asum a (i₀ + 1) - (asum a (i₀ + 1) - 2) = 2 := by omega
    rw [h2eq] at hcompl
    exact h2 hcompl

end Erdos470
