import Erdos470.CentreBridge

namespace Erdos470
open Finset

/-- Ψ lower bound: `1 + Σ_{p|M, p < D} p ≤ Psi M D` (for `M ≠ 0`, `1 < D`).
The divisors below `D` include `1` and every prime divisor `< D`. -/
theorem psi_ge_one_add_prime_sum {M D : ℕ} (hM : M ≠ 0) (hD : 1 < D) :
    1 + ∑ p ∈ M.primeFactors.filter (· < D), p ≤ Psi M D := by
  have hPsi : Psi M D = ∑ d ∈ M.divisors.filter (· < D), d := by
    unfold Psi
    rw [← Finset.sum_filter]
  rw [hPsi]
  have hsub : insert 1 (M.primeFactors.filter (· < D))
      ⊆ M.divisors.filter (· < D) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
    rcases hx with rfl | ⟨hxpf, hxD⟩
    · exact ⟨Nat.mem_divisors.mpr ⟨one_dvd M, hM⟩, hD⟩
    · exact ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hxpf, hM⟩, hxD⟩
  have hsum : ∑ d ∈ insert 1 (M.primeFactors.filter (· < D)), d
      ≤ ∑ d ∈ M.divisors.filter (· < D), d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le x)
  have h1not : (1 : ℕ) ∉ M.primeFactors.filter (· < D) := by
    simp only [Finset.mem_filter, not_and]
    intro hmem
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have := hprime.two_le
    omega
  rw [Finset.sum_insert h1not] at hsum
  omega

/-- List extension (block-order bootstrap, Theorem R engine in list form):
adding elements of a list in any order, each time the new element `d` fits
(`K + d ≤ W + 1` for the current interval top `W`), extends the covered
interval `[K, W]` to `[K, W + Σ l]`. -/
theorem extend_list {S : Finset ℕ} {K W : ℕ} (h : Set.Icc K W ⊆ Sumset S)
    (l : List ℕ) (hnd : l.Nodup) (hdisj : ∀ d ∈ l, d ∉ S)
    (hfit : ∀ (l₁ l₂ : List ℕ) (d : ℕ), l = l₁ ++ d :: l₂ →
      K + d ≤ W + l₁.sum + 1) :
    Set.Icc K (W + l.sum) ⊆ Sumset (S ∪ l.toFinset) := by
  induction l generalizing S W with
  | nil =>
    simpa using h
  | cons a l ih =>
    have haS : a ∉ S := hdisj a (by simp)
    have hfit0 : K + a ≤ W + 1 := by
      have h0 := hfit [] l a (by simp)
      simpa using h0
    have hext : Set.Icc K (W + a) ⊆ Sumset (insert a S) :=
      Sumset.extend h haS (by omega)
    obtain ⟨ha_notin, hl_nd⟩ := List.nodup_cons.mp hnd
    have hdisj' : ∀ d ∈ l, d ∉ insert a S := by
      intro d hd hdmem
      rw [Finset.mem_insert] at hdmem
      rcases hdmem with rfl | hdS
      · exact ha_notin hd
      · exact hdisj d (List.mem_cons_of_mem a hd) hdS
    have hfit' : ∀ (l₁ l₂ : List ℕ) (d : ℕ), l = l₁ ++ d :: l₂ →
        K + d ≤ (W + a) + l₁.sum + 1 := by
      intro l₁ l₂ d hd
      have h0 := hfit (a :: l₁) l₂ d (by
        rw [hd]; simp [List.cons_append])
      simp only [List.sum_cons] at h0
      omega
    have hres := ih hext hl_nd hdisj' hfit'
    have hset : (insert a S) ∪ l.toFinset = S ∪ (a :: l).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hset] at hres
    have hsum : W + (a :: l).sum = (W + a) + l.sum := by
      simp [List.sum_cons]; omega
    rw [hsum]
    exact hres

/-- Base-`G` uniqueness: representations `X + G*Y` with `X < G` are unique. -/
theorem baseG_unique {G X₁ X₂ Y₁ Y₂ : ℕ} (hX₁ : X₁ < G) (hX₂ : X₂ < G)
    (h : X₁ + G * Y₁ = X₂ + G * Y₂) : X₁ = X₂ ∧ Y₁ = Y₂ := by
  have hmod : X₁ = X₂ := by
    have hcong := congrArg (· % G) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hX₁,
      Nat.mod_eq_of_lt hX₂] at hcong
    exact hcong
  refine ⟨hmod, ?_⟩
  have h' : G * Y₁ = G * Y₂ := by omega
  by_cases hG : G = 0
  · omega
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hG) h'

end Erdos470
