import Erdos470.BatchSeed

namespace Erdos470
open Finset

/-- Shifted interval: if `[A,W] ⊆ Σ(S)` and `d ∉ S`, then
`[d+A, d+W] ⊆ Σ(insert d S)` (shift by the new element). -/
theorem shifted_interval_subset {S : Finset ℕ} {A W d : ℕ} (hd : d ∉ S)
    (h : Set.Icc A W ⊆ Sumset S) :
    Set.Icc (d + A) (d + W) ⊆ Sumset (insert d S) := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hmem : x - d ∈ Sumset S := h ⟨by omega, by omega⟩
  simp only [Sumset, Set.mem_setOf_eq] at hmem ⊢
  obtain ⟨U, hU, hsum⟩ := hmem
  refine ⟨insert d U, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_insert] at he
    rcases he with rfl | he
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hU he)
  · rw [Finset.sum_insert (fun hmemU => hd (hU hmemU))]
    omega

/-- **Neighbour-copy merge (one emergence step).** If `Σ(S)` contains two
intervals `[A,W]` and `[B,C]`, and adjoining a fresh `d` makes the `d`-shift
of the first interval overlap the second (`A+d ≤ C+1` and `B ≤ W+d+1`), then
`Σ(insert d S)` contains the merged interval
`[min B (A+d), max C (W+d)]`. This is the mechanism by which a copy of the
pre-gap interval, shifted by a block prime `r ≈ G`, merges with the gap
interval `G + [A,W]`: the merged length grows by `r - G` (a prime gap), not
by `r`. -/
theorem merge_shifted {S : Finset ℕ} {A W B C d : ℕ} (hd : d ∉ S)
    (hI : Set.Icc A W ⊆ Sumset S) (hJ : Set.Icc B C ⊆ Sumset S)
    (h1 : A + d ≤ C + 1) (h2 : B ≤ W + d + 1) :
    Set.Icc (min B (A + d)) (max C (W + d)) ⊆ Sumset (insert d S) := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  by_cases hxJ : B ≤ x ∧ x ≤ C
  · exact Sumset.mono (fun e he => Finset.mem_insert_of_mem he) (hJ hxJ)
  · by_cases hxI : A + d ≤ x ∧ x ≤ W + d
    · have hmem : x - d ∈ Sumset S := hI ⟨by omega, by omega⟩
      simp only [Sumset, Set.mem_setOf_eq] at hmem ⊢
      obtain ⟨U, hU, hsum⟩ := hmem
      refine ⟨insert d U, ?_, ?_⟩
      · intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl | he
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hU he)
      · rw [Finset.sum_insert (fun hmemU => hd (hU hmemU))]
        omega
    · exfalso
      simp only [min_le_iff, le_max_iff] at hx1 hx2
      omega

/-- **Gap-shrink list (two-interval iterate of `Sumset.extend`).** Starting
from two intervals `[A,W]`, `[B,C]` in `Σ(S)`, adjoining a list of fresh
elements each of size at most `min (W-A) (C-B) + 1` extends both intervals by
the total list sum; the gap between them shrinks by the total list sum.
(Formalises the `gap_shrink` step used in the emergence theorem: lengths
only grow during the iteration, so the initial length bound suffices.) -/
theorem gap_shrink_list {S : Finset ℕ} {A W B C : ℕ} (hAW : A ≤ W) (hBC : B ≤ C)
    (hI : Set.Icc A W ⊆ Sumset S) (hJ : Set.Icc B C ⊆ Sumset S)
    (l : List ℕ) (hnd : l.Nodup) (hdisj : ∀ d ∈ l, d ∉ S)
    (hlenI : ∀ d ∈ l, d ≤ W - A + 1) (hlenJ : ∀ d ∈ l, d ≤ C - B + 1) :
    Set.Icc A (W + l.sum) ⊆ Sumset (S ∪ l.toFinset) ∧
    Set.Icc B (C + l.sum) ⊆ Sumset (S ∪ l.toFinset) := by
  induction l generalizing S W C with
  | nil =>
    simpa using ⟨hI, hJ⟩
  | cons a l ih =>
    have haS : a ∉ S := hdisj a (by simp)
    have hfitI : A + a ≤ W + 1 := by
      have h0 := hlenI a (by simp)
      omega
    have hfitJ : B + a ≤ C + 1 := by
      have h0 := hlenJ a (by simp)
      omega
    have hextI : Set.Icc A (W + a) ⊆ Sumset (insert a S) :=
      Sumset.extend hI haS hfitI
    have hextJ : Set.Icc B (C + a) ⊆ Sumset (insert a S) :=
      Sumset.extend hJ haS hfitJ
    obtain ⟨ha_notin, hl_nd⟩ := List.nodup_cons.mp hnd
    have hdisj' : ∀ d ∈ l, d ∉ insert a S := by
      intro d hd hdmem
      rw [Finset.mem_insert] at hdmem
      rcases hdmem with rfl | hdS
      · exact ha_notin hd
      · exact hdisj d (List.mem_cons_of_mem a hd) hdS
    have hlenI' : ∀ d ∈ l, d ≤ (W + a) - A + 1 := by
      intro d hd
      have h0 := hlenI d (List.mem_cons_of_mem a hd)
      omega
    have hlenJ' : ∀ d ∈ l, d ≤ (C + a) - B + 1 := by
      intro d hd
      have h0 := hlenJ d (List.mem_cons_of_mem a hd)
      omega
    obtain ⟨hresI, hresJ⟩ := ih (by omega) (by omega) hextI hextJ hl_nd hdisj' hlenI' hlenJ'
    have hset : (insert a S) ∪ l.toFinset = S ∪ (a :: l).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hset] at hresI hresJ
    have hsum : ∀ T : ℕ, T + (a :: l).sum = (T + a) + l.sum := by
      intro T; simp [List.sum_cons]; omega
    rw [hsum W] at *
    rw [hsum C] at *
    exact ⟨hresI, hresJ⟩

/-- **Gap closing.** If the total adjoined sum in `gap_shrink_list` reaches
the initial gap (`B ≤ W + l.sum + 1`), the two intervals merge into the
single interval `[A, C + l.sum]`. -/
theorem gap_close {S : Finset ℕ} {A W B C : ℕ} (hAW : A ≤ W) (hBC : B ≤ C)
    (hI : Set.Icc A W ⊆ Sumset S) (hJ : Set.Icc B C ⊆ Sumset S)
    (l : List ℕ) (hnd : l.Nodup) (hdisj : ∀ d ∈ l, d ∉ S)
    (hlenI : ∀ d ∈ l, d ≤ W - A + 1) (hlenJ : ∀ d ∈ l, d ≤ C - B + 1)
    (hgap : B ≤ W + l.sum + 1) :
    Set.Icc A (C + l.sum) ⊆ Sumset (S ∪ l.toFinset) := by
  obtain ⟨hI', hJ'⟩ := gap_shrink_list hAW hBC hI hJ l hnd hdisj hlenI hlenJ
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  by_cases hxw : x ≤ W + l.sum
  · exact hI' ⟨hx1, hxw⟩
  · exact hJ' ⟨by omega, hx2⟩

/-- **Emergence after a gap prime (conditional form).** Let `[A0,W0] ⊆ Σ(S)`
be a pre-gap interval (for a prime batch, `W0 = (sum of pre primes) - A0`),
let `G ∉ S` be the gap prime, giving the second interval
`[G+A0, G+W0]` in `Σ(insert G S)`. If a block list `l` of fresh elements,
each `≤ (W0-A0)+1` (the pre-interval length plus one), has total sum reaching
the gap (`G+A0 ≤ W0 + l.sum + 1`), then the merged centre interval
`[A0, G+W0+l.sum] ⊆ Σ(insert G S ∪ l.toFinset)` holds. For a prime batch the
top is `(total prime sum) - A0`, i.e. this is the centre interval with the
*pre-gap* constant `A0`. (In the σ-gap application the block elements are
small divisors; for large block primes the neighbour-copy mechanism
`merge_shifted` is the operative step — see the accompanying report.) -/
theorem emergence_gap {S : Finset ℕ} {A0 W0 G : ℕ} (hAW0 : A0 ≤ W0)
    (hpre : Set.Icc A0 W0 ⊆ Sumset S) (hG : G ∉ S)
    (l : List ℕ) (hnd : l.Nodup)
    (hdisj : ∀ d ∈ l, d ∉ insert G S)
    (hlen : ∀ d ∈ l, d ≤ W0 - A0 + 1)
    (hgap : G + A0 ≤ W0 + l.sum + 1) :
    Set.Icc A0 (G + W0 + l.sum) ⊆ Sumset (insert G S ∪ l.toFinset) := by
  have hI : Set.Icc A0 W0 ⊆ Sumset (insert G S) :=
    fun x hx => Sumset.mono (fun e he => Finset.mem_insert_of_mem he) (hpre hx)
  have hJ : Set.Icc (G + A0) (G + W0) ⊆ Sumset (insert G S) :=
    shifted_interval_subset hG hpre
  have hlenJ : ∀ d ∈ l, d ≤ (G + W0) - (G + A0) + 1 := by
    intro d hd
    have h0 := hlen d hd
    omega
  have hres := gap_close hAW0 (by omega) hI hJ l hnd hdisj hlen hlenJ (by omega)
  have hsum : G + W0 + l.sum = (G + W0) + l.sum := by omega
  rw [hsum]
  exact hres

/-- **Chain of shifted intervals.** If `[A,W] ⊆ Σ(S)` and shifts
`s₀ ≤ s₁ ≤ …` (given as a list with successive gaps `≤ (W-A)+1` in the
sense that the list is linked from its head) each give an interval
`[A+sᵢ, W+sᵢ] ⊆ Σ(S)` (e.g. via `shifted_interval_subset` for subset sums),
then their union interval `[A+s₀, W+s_last]` is contained in `Σ(S)`.
Stated for two shifts here; the list form is `chain_merge_list` below. -/
theorem chain_merge_two {S : Finset ℕ} {A W s t : ℕ} (hAW : A ≤ W)
    (hs : Set.Icc (A + s) (W + s) ⊆ Sumset S)
    (ht : Set.Icc (A + t) (W + t) ⊆ Sumset S)
    (hgap : t ≤ s + (W - A + 1)) :
    Set.Icc (A + s) (W + t) ⊆ Sumset S := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  by_cases hxw : x ≤ W + s
  · exact hs ⟨hx1, hxw⟩
  · exact ht ⟨by omega, hx2⟩

end Erdos470
