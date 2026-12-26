import Erdos470.Regime2

/-!
Wave6 W6-A component: disjoint-family (Lev Thm4) conversion to distinct subset sums.

If `A i` (i : ι, finite) are pairwise disjoint sub-finsets of `B`, then any sum
`∑ i, f i` with `f i ∈ A i` is a distinct subset sum of `B`: the chosen values
are pairwise distinct (disjointness), so `T = univ.image f` has sum `∑ i, f i`
and `T ⊆ B`.  Hence an interval contained in the disjoint-family sumset
`A₁ + … + Aₖ` is contained in `Sumset B = Σ(B)`.

This is exactly the conversion Lev's distinct-summand theorem (2008, Thm 4 /
Cor 1) would need.  The md shows the numeric Lev hypotheses for such a
disjoint partition of a divisor batch `B1(X)` force either `N ≥ 2l-2`
(round-robin, impossible since `N ≤ l`) or an interval too short/high to seed
`extend_list` (value-partition).  Identical-set Lev (1997) has repetitions and
does not satisfy the disjointness hypothesis here.
-/

namespace Erdos470

open Finset

/-- **Disjoint-family sumset ⊆ distinct subset sums.** -/
theorem disjoint_sum_mem_sumset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset ℕ} {A : ι → Finset ℕ}
    (hAB : ∀ i, A i ⊆ B)
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    {f : ι → ℕ} (hf : ∀ i, f i ∈ A i) :
    (∑ i, f i) ∈ Sumset B := by
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi := hf i
    have hj := hf j
    rw [hij] at hi
    have hd : Disjoint (A i) (A j) := hdisj hne
    rw [Finset.disjoint_left] at hd
    exact hd hi hj
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hAB i (hf i)
  · exact Finset.sum_image (fun i _ j _ hij => hinj hij)

/-- **Interval form:** an interval covered by disjoint-family representations
is covered by `Σ(B)`. -/
theorem interval_subset_sumset_of_disjoint_families {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset ℕ} {A : ι → Finset ℕ} {lo hi : ℕ}
    (hAB : ∀ i, A i ⊆ B)
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hrep : ∀ x ∈ Set.Icc lo hi, ∃ f : ι → ℕ, (∀ i, f i ∈ A i) ∧ (∑ i, f i) = x) :
    Set.Icc lo hi ⊆ Sumset B := by
  intro x hx
  obtain ⟨f, hf, hfx⟩ := hrep x hx
  rw [← hfx]
  exact disjoint_sum_mem_sumset hAB hdisj hf

end Erdos470

/- Axiom audit (coordinator, pre-transplant): both printed theorems standard-3 only. -/
