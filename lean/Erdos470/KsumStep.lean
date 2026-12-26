import Mathlib

open Finset

namespace Erdos470

/-- **Successor-swap step (engine of wave8 Lemma 2.1, k-sum Δ-density).**
Let `C` be a finset of naturals whose consecutive gaps are `≤ Δ`
(`hgap`: the successor of `x` in `C` is at most `x + Δ`), and `T ⊆ C` a
k-subset that is not upward-closed in `C` (some element of `C` lies above
an element of `T` without being in `T`). Then there is another k-subset
`T' ⊆ C` whose sum is larger by at most `Δ` (and at least 1).

Proof: take `x₀` maximal in `T` admitting an element of `C∖T` above it;
its successor `y₀` in `C` is not in `T` (else `y₀` would contradict
maximality), and swapping `x₀ ↦ y₀` increases the sum by `y₀ − x₀ ≤ Δ`. -/
theorem exists_succ_swap {C T : Finset ℕ} {Δ : ℕ}
    (hTC : T ⊆ C)
    (hgap : ∀ x ∈ C, ∀ y ∈ C, x < y → (∀ z ∈ C, x < z → y ≤ z) → y ≤ x + Δ)
    (hnot : ¬ (∀ x ∈ T, ∀ y ∈ C, x ≤ y → y ∈ T)) :
    ∃ T' : Finset ℕ, T' ⊆ C ∧ T'.card = T.card ∧
      (∑ z ∈ T, z) < (∑ z ∈ T', z) ∧ (∑ z ∈ T', z) ≤ (∑ z ∈ T, z) + Δ := by
  set Good := T.filter (fun x => ∃ y ∈ C, x < y ∧ y ∉ T) with hGood
  have hGood_ne : Good.Nonempty := by
    push Not at hnot
    obtain ⟨x, hxT, y, hyC, hxy, hyT⟩ := hnot
    have hlt : x < y := by
      rcases eq_or_lt_of_le hxy with h | h
      · exact absurd (h ▸ hxT) hyT
      · exact h
    exact ⟨x, mem_filter.mpr ⟨hxT, y, hyC, hlt, hyT⟩⟩
  set x₀ := Good.max' hGood_ne with hx₀def
  have hx₀Good : x₀ ∈ Good := Good.max'_mem hGood_ne
  have hx₀max : ∀ a ∈ Good, a ≤ x₀ := fun a ha => Good.le_max' a ha
  rw [hGood, mem_filter] at hx₀Good
  obtain ⟨hx₀T, y, hyC, hx₀y, hyT⟩ := hx₀Good
  have hx₀C : x₀ ∈ C := hTC hx₀T
  set S := C.filter (x₀ < ·) with hS
  have hyS : y ∈ S := mem_filter.mpr ⟨hyC, hx₀y⟩
  set y₀ := S.min' ⟨y, hyS⟩ with hy₀def
  have hy₀S : y₀ ∈ S := S.min'_mem _
  rw [hS, mem_filter] at hy₀S
  obtain ⟨hy₀C, hx₀y₀⟩ := hy₀S
  have hy₀succ : ∀ z ∈ C, x₀ < z → y₀ ≤ z := by
    intro z hzC hzx
    have hzS : z ∈ S := mem_filter.mpr ⟨hzC, hzx⟩
    exact S.min'_le z hzS
  have hy₀T : y₀ ∉ T := by
    intro hy₀mem
    have hy₀Good : y₀ ∈ Good := by
      rw [hGood, mem_filter]
      have hlt : y₀ < y := lt_of_le_of_ne (hy₀succ y hyC hx₀y) (fun h => hyT (h ▸ hy₀mem))
      exact ⟨hy₀mem, y, hyC, hlt, hyT⟩
    have hle := hx₀max y₀ hy₀Good
    omega
  have hnotin : y₀ ∉ T.erase x₀ := fun h => hy₀T (mem_of_mem_erase h)
  refine ⟨insert y₀ (T.erase x₀), ?_, ?_, ?_, ?_⟩
  · exact insert_subset hy₀C ((erase_subset x₀ T).trans hTC)
  · rw [card_insert_of_notMem hnotin, card_erase_add_one hx₀T]
  · have hsum : (∑ z ∈ insert y₀ (T.erase x₀), z) = y₀ + (∑ z ∈ T.erase x₀, z) :=
      sum_insert hnotin
    have herase : x₀ + (∑ z ∈ T.erase x₀, z) = (∑ z ∈ T, z) :=
      add_sum_erase T (fun z : ℕ => z) hx₀T
    omega
  · have hsum : (∑ z ∈ insert y₀ (T.erase x₀), z) = y₀ + (∑ z ∈ T.erase x₀, z) :=
      sum_insert hnotin
    have herase : x₀ + (∑ z ∈ T.erase x₀, z) = (∑ z ∈ T, z) :=
      add_sum_erase T (fun z : ℕ => z) hx₀T
    have hle : y₀ ≤ x₀ + Δ := hgap x₀ hx₀C y₀ hy₀C hx₀y₀ hy₀succ
    omega

end Erdos470

/- Axiom audit (coordinator, pre-transplant): exists_succ_swap standard-3 only. -/
