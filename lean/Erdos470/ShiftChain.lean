import Erdos470.SeedEmergence

namespace Erdos470
open Finset

/-- **Shifted pre-interval by a block subset sum (disjoint).**
If `[A,W] ⊆ Σ(S)`, `S` and `B` are disjoint, and `σ ∈ Σ(B)`, then the
`σ`-shift `[A+σ, W+σ] ⊆ Σ(S ∪ B)`: a point is (pre-interval point) +
(block subset sum), realised by a disjoint union of subsets. This is the
shift step of wave3_02 Theorem E / wave5_02 ThmE-div, with the pre-set `S`
a divisor prefix and `B` the post-gap block. -/
theorem shifted_interval_of_disjoint {S B : Finset ℕ} {A W σ : ℕ}
    (hdisj : Disjoint S B) (hpre : Set.Icc A W ⊆ Sumset S)
    (hσ : σ ∈ Sumset B) :
    Set.Icc (A + σ) (W + σ) ⊆ Sumset (S ∪ B) := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hmem : x - σ ∈ Sumset S := hpre ⟨by omega, by omega⟩
  simp only [Sumset, Set.mem_setOf_eq] at hmem hσ ⊢
  obtain ⟨T₁, hT₁, hsum₁⟩ := hmem
  obtain ⟨T₂, hT₂, hsum₂⟩ := hσ
  refine ⟨T₁ ∪ T₂, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_union] at he ⊢
    rcases he with he | he
    · exact Or.inl (hT₁ he)
    · exact Or.inr (hT₂ he)
  · have hdisj' : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro a ha₁ ha₂
      exact hdisj (hT₁ ha₁) (hT₂ ha₂)
    rw [Finset.sum_union hdisj', hsum₁, hsum₂]
    omega

/-- Merge a shifted interval `[A+s, W+s]` with a second interval
`[A+t, U]` (with `U ≥ W+t` in applications) when the shift gap satisfies
`t ≤ s + (W-A+1)`: the union is `[A+s, U]`. Generalises
`Erdos470.chain_merge_two` (second interval not necessarily a pure shift). -/
theorem merge_shift_interval {S : Finset ℕ} {A W s t U : ℕ} (hAW : A ≤ W)
    (hs : Set.Icc (A + s) (W + s) ⊆ Sumset S)
    (ht : Set.Icc (A + t) U ⊆ Sumset S)
    (hgap : t ≤ s + (W - A + 1)) :
    Set.Icc (A + s) U ⊆ Sumset S := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  by_cases hxw : x ≤ W + s
  · exact hs ⟨hx1, hxw⟩
  · exact ht ⟨by omega, hx2⟩

/-- **Chaining shifted intervals over a list of shifts.** If every shift
`s ∈ l` gives `[A+s, W+s] ⊆ Σ(S)` and consecutive shifts in list order
differ by at most `(W-A)+1` (stated for every decomposition
`l = l₁ ++ s :: t :: l₂`), then the chained interval
`[A + first, W + last] ⊆ Σ(S)`. This is the list form of the shift-chain
in wave3_02 Lemma 2 / Theorem E: (Hg)/(Hlayer)/(Hwidth) are exactly what
make the consecutive-shift gaps of the block subset-sum set `U` small. -/
theorem interval_of_shift_list {S : Finset ℕ} {A W : ℕ} (hAW : A ≤ W)
    (l : List ℕ)
    (hl : ∀ s ∈ l, Set.Icc (A + s) (W + s) ⊆ Sumset S)
    (hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (W - A + 1))
    {s₀ s₁ : ℕ} (hhead : l.head? = some s₀) (hlast : l.getLast? = some s₁) :
    Set.Icc (A + s₀) (W + s₁) ⊆ Sumset S := by
  induction l generalizing s₀ s₁ with
  | nil => simp at hhead
  | cons a l ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases l with
    | nil =>
      simp at hlast
      subst hlast
      exact hl a (by simp)
    | cons b l' =>
      have hhead' : (b :: l').head? = some b := rfl
      have hlast' : (b :: l').getLast? = some s₁ := hlast
      have hl' : ∀ s ∈ (b :: l'), Set.Icc (A + s) (W + s) ⊆ Sumset S :=
        fun s hs => hl s (List.mem_cons_of_mem a hs)
      have hchain' : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), (b :: l') = l₁ ++ s :: t :: l₂ →
          t ≤ s + (W - A + 1) := by
        intro l₁ l₂ s t hdecomp
        have hdecomp2 : (a :: b :: l') = (a :: l₁) ++ s :: t :: l₂ := by
          rw [hdecomp]; simp [List.cons_append]
        exact hchain (a :: l₁) l₂ s t hdecomp2
      have hIH := ih hl' hchain' hhead' hlast'
      have hgap : b ≤ a + (W - A + 1) :=
        hchain [] l' a b (by simp)
      exact merge_shift_interval hAW (hl a (by simp)) hIH hgap

/-- **Emergence after a gap prime, shift-chain form (ThmE assembly).**
Pre-interval `[A0,W0] ⊆ Σ(S)`, disjoint block `B`, shift list `l` of block
subset sums (`σ ∈ Σ(B)` for `σ ∈ l`) with consecutive gaps
`≤ (W0-A0)+1`, first shift `s₀`, last shift `s₁`. Then
`[A0+s₀, W0+s₁] ⊆ Σ(S ∪ B)`. In the ThmE-div application `s₀ = G` (the gap
prime, a singleton block sum) and `s₁ = ΣR` (full block sum), giving
`A_new = G + A0`; the shift-gap hypothesis is exactly the conclusion of
wave3_02 Lemma 2 under (Hg)/(Hlayer)/(Hwidth). -/
theorem emergence_of_shift_chain {S B : Finset ℕ} {A0 W0 : ℕ} (hAW : A0 ≤ W0)
    (hpre : Set.Icc A0 W0 ⊆ Sumset S) (hdisj : Disjoint S B)
    (l : List ℕ)
    (hlB : ∀ σ ∈ l, σ ∈ Sumset B)
    (hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (W0 - A0 + 1))
    {s₀ s₁ : ℕ} (hhead : l.head? = some s₀) (hlast : l.getLast? = some s₁) :
    Set.Icc (A0 + s₀) (W0 + s₁) ⊆ Sumset (S ∪ B) := by
  have hl : ∀ s ∈ l, Set.Icc (A0 + s) (W0 + s) ⊆ Sumset (S ∪ B) :=
    fun s hs => shifted_interval_of_disjoint hdisj hpre (hlB s hs)
  exact interval_of_shift_list hAW l hl hchain hhead hlast

/-- **Two-prime emergence step (ThmE with block `{G, r₁}`).** Pre-interval
`[A0,W0] ⊆ Σ(S)`, disjoint primes `G ≠ r₁` outside `S`, next-prime gap
`r₁ ≤ G + (W0-A0+1)` (hypothesis (Hg) for a one-prime block `R={r₁}`).
Then `[G+A0, W0+r₁] ⊆ Σ(S ∪ {G,r₁})`: emergence constant `A_new = G+A0`
with interval length `(W0-A0) + (r₁-G)`. No (Hlayer)/(Hwidth) needed for
a two-prime block. -/
theorem emergence_two_prime {S : Finset ℕ} {A0 W0 G r₁ : ℕ} (hAW : A0 ≤ W0)
    (hpre : Set.Icc A0 W0 ⊆ Sumset S) (hGS : G ∉ S) (hrS : r₁ ∉ S)
    (hGne : G ≠ r₁)
    (hgap : r₁ ≤ G + (W0 - A0 + 1)) :
    Set.Icc (G + A0) (W0 + r₁) ⊆ Sumset (S ∪ {G, r₁}) := by
  have hdisj : Disjoint S ({G, r₁} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro a haS haB
    simp only [Finset.mem_insert, Finset.mem_singleton] at haB
    rcases haB with rfl | rfl
    · exact hGS haS
    · exact hrS haS
  have hmem : ∀ σ ∈ ([G, r₁] : List ℕ), σ ∈ Sumset ({G, r₁} : Finset ℕ) := by
    intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · exact Sumset.single (by simp)
    · exact Sumset.single (by simp)
  have hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), ([G, r₁] : List ℕ) = l₁ ++ s :: t :: l₂ →
      t ≤ s + (W0 - A0 + 1) := by
    intro l₁ l₂ s t hdecomp
    have hlen := congrArg List.length hdecomp
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil =>
        simp at hdecomp
        obtain ⟨rfl, rfl⟩ := hdecomp
        exact hgap
      | cons c l₂' =>
        simp only [List.length_cons] at hlen; omega
    | cons c l₁' =>
      simp only [List.length_cons] at hlen; omega
  have hres := emergence_of_shift_chain (S := S) (B := ({G, r₁} : Finset ℕ))
    hAW hpre hdisj [G, r₁] hmem hchain (s₀ := G) (s₁ := r₁) rfl (by simp)
  have htop : W0 + r₁ = W0 + r₁ := rfl
  rw [show A0 + G = G + A0 from by omega] at hres
  exact hres

/-- **Automatic fit propagation.** If `[A,W] ⊆ Σ(S)` has length at least
`P-1` (`P ≤ W-A+1`) and every adjoined element is `≤ P`, then adjoining the
whole list extends the interval (each fit is automatic from the initial
length, via `gap_shrink_list` with both intervals equal). This is the
`W ≥ X + 2A - 1` sufficient fit of wave5_02 Thm S, in list form. -/
theorem extend_list_of_length_ge {S : Finset ℕ} {A W P : ℕ} (hAW : A ≤ W)
    (h : Set.Icc A W ⊆ Sumset S)
    (l : List ℕ) (hnd : l.Nodup) (hdisj : ∀ d ∈ l, d ∉ S)
    (hlen : ∀ d ∈ l, d ≤ P) (hP : P ≤ W - A + 1) :
    Set.Icc A (W + l.sum) ⊆ Sumset (S ∪ l.toFinset) := by
  have hlenI : ∀ d ∈ l, d ≤ W - A + 1 := fun d hd => le_trans (hlen d hd) hP
  exact (gap_shrink_list hAW hAW h h l hnd hdisj hlenI hlenI).1

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 5 printed theorems standard-3 only. -/
