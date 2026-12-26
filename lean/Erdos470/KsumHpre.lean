import Erdos470.KsumStep
import Erdos470.GendHseg

namespace Erdos470
open Finset

/-- Set of sums of `k` distinct elements of `C`. -/
def KSum (C : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (C.powersetCard k).image (fun T => ∑ z ∈ T, z)

theorem mem_kSum {C : Finset ℕ} {k s : ℕ} :
    s ∈ KSum C k ↔ ∃ T ⊆ C, T.card = k ∧ (∑ z ∈ T, z) = s := by
  simp only [KSum, mem_image, mem_powersetCard]
  constructor
  · rintro ⟨T, ⟨hTC, hcard⟩, hsum⟩
    exact ⟨T, hTC, hcard, hsum⟩
  · rintro ⟨T, hTC, hcard, hsum⟩
    exact ⟨T, ⟨hTC, hcard⟩, hsum⟩

/-- An upward-closed `k`-subset of `C` (if `x ∈ T`, `y ∈ C`, `x ≤ y`, then
`y ∈ T`) has maximal sum among all `k`-subsets of `C`: every element outside
`T` is smaller than every element of `T`. -/
theorem sum_le_of_upward_closed {C T U : Finset ℕ} {k : ℕ}
    (hTC : T ⊆ C) (hUC : U ⊆ C) (hcardT : T.card = k) (hcardU : U.card = k)
    (hk : 1 ≤ k)
    (hup : ∀ x ∈ T, ∀ y ∈ C, x ≤ y → y ∈ T) :
    (∑ z ∈ U, z) ≤ (∑ z ∈ T, z) := by
  have hne : T.Nonempty := by
    rw [← Finset.card_pos, hcardT]; omega
  set m := T.min' hne with hmdef
  have hmT : m ∈ T := T.min'_mem hne
  have hmC : m ∈ C := hTC hmT
  have hmin : ∀ t ∈ T, m ≤ t := fun t ht => T.min'_le t ht
  have hUB : ∀ u ∈ U \ T, u < m := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    by_contra hcon
    push_neg at hcon
    exact hu.2 (hup m hmT u (hUC hu.1) hcon)
  have hcard_eq : (U \ T).card = (T \ U).card := by
    have h1 := Finset.card_sdiff_add_card_inter (s := U) (t := T)
    have h2 := Finset.card_sdiff_add_card_inter (s := T) (t := U)
    rw [Finset.inter_comm T U] at h2
    omega
  have hsumUT : (∑ z ∈ U \ T, z) ≤ (U \ T).card * (m - 1) := by
    have h := Finset.sum_le_card_nsmul (U \ T) (fun z : ℕ => z) (m - 1)
      (fun u hu => by have := hUB u hu; omega)
    simpa [smul_eq_mul] using h
  have hsumTU : (T \ U).card * m ≤ (∑ z ∈ T \ U, z) := by
    have h := Finset.card_nsmul_le_sum (T \ U) (fun z : ℕ => z) m
      (fun t ht => hmin t (Finset.mem_sdiff.mp ht).1)
    simpa [smul_eq_mul] using h
  have hmid : (U \ T).card * (m - 1) ≤ (T \ U).card * m := by
    rw [hcard_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  have hsdiffU : U \ (U ∩ T) = U \ T := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, not_and]
    tauto
  have hsdiffT : T \ (T ∩ U) = T \ U := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, not_and]
    tauto
  have eU : (∑ z ∈ U, z) = (∑ z ∈ U ∩ T, z) + (∑ z ∈ U \ T, z) := by
    have h := Finset.sum_sdiff (s₁ := U ∩ T) (s₂ := U) (f := fun z : ℕ => z)
      Finset.inter_subset_left
    rw [hsdiffU] at h
    omega
  have eT : (∑ z ∈ T, z) = (∑ z ∈ T ∩ U, z) + (∑ z ∈ T \ U, z) := by
    have h := Finset.sum_sdiff (s₁ := T ∩ U) (s₂ := T) (f := fun z : ℕ => z)
      Finset.inter_subset_left
    rw [hsdiffT] at h
    omega
  have hinter : (∑ z ∈ U ∩ T, z) = (∑ z ∈ T ∩ U, z) := by
    rw [Finset.inter_comm U T]
  omega

/-- **Δ-density of `k`-sums, hitting form (Lemma 2.1 of wave8, iterated).**
Let `C` have consecutive gaps `≤ Δ` (in the successor form of
`exists_succ_swap`). For every `v` with a `k`-sum `≤ v` and a `k`-sum `> v`,
there is a `k`-sum in `(v, v + Δ]`. Iterating the one-step successor swap
(`exists_succ_swap`, integrated `KsumStep.lean`): take a `k`-subset of maximal
sum `≤ v`; it is not upward-closed (else its sum would be maximal, contradicting
the existence of a `k`-sum `> v`), so the successor swap produces a larger
`k`-sum, which by maximality must jump over `v`, by at most `Δ`. -/
theorem exists_kSum_Ioc {C : Finset ℕ} {k Δ v : ℕ}
    (hgap : ∀ x ∈ C, ∀ y ∈ C, x < y → (∀ z ∈ C, x < z → y ≤ z) → y ≤ x + Δ)
    (hk : 1 ≤ k)
    (hle : ∃ s ∈ KSum C k, s ≤ v) (hgt : ∃ s ∈ KSum C k, v < s) :
    ∃ s ∈ KSum C k, v < s ∧ s ≤ v + Δ := by
  obtain ⟨s₀, hs₀, hs₀v⟩ := hle
  set S := (KSum C k).filter (· ≤ v) with hSdef
  have hSne : S.Nonempty :=
    ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hs₀v⟩⟩
  set sMax := S.max' hSne with hsMaxdef
  have hsMaxS : sMax ∈ S := S.max'_mem hSne
  rw [hSdef, Finset.mem_filter] at hsMaxS
  obtain ⟨hsMaxK, hsMaxv⟩ := hsMaxS
  obtain ⟨T, hTC, hcardT, hsumT⟩ := mem_kSum.mp hsMaxK
  obtain ⟨s₁, hs₁K, hvs₁⟩ := hgt
  obtain ⟨U, hUC, hcardU, hsumU⟩ := mem_kSum.mp hs₁K
  have hnot : ¬ (∀ x ∈ T, ∀ y ∈ C, x ≤ y → y ∈ T) := by
    intro hup
    have hle' := sum_le_of_upward_closed hTC hUC hcardT hcardU hk hup
    omega
  obtain ⟨T', hT'C, hcard', hgt', hle'⟩ :=
    exists_succ_swap hTC hgap hnot
  have hmem' : (∑ z ∈ T', z) ∈ KSum C k :=
    mem_kSum.mpr ⟨T', hT'C, by rw [hcard', hcardT], rfl⟩
  have hle2 : (∑ z ∈ T', z) ≤ v + Δ := by omega
  have hnotle : ¬ (∑ z ∈ T', z) ≤ v := by
    intro hle''
    have hmemS : (∑ z ∈ T', z) ∈ S :=
      Finset.mem_filter.mpr ⟨hmem', hle''⟩
    have := S.le_max' _ hmemS
    omega
  exact ⟨∑ z ∈ T', z, hmem', by omega, hle2⟩

/-- Consecutive elements of `KSum C k` differ by at most `Δ` (Lemma 2.1). -/
theorem kSum_succ_gap_le {C : Finset ℕ} {k Δ s t : ℕ}
    (hgap : ∀ x ∈ C, ∀ y ∈ C, x < y → (∀ z ∈ C, x < z → y ≤ z) → y ≤ x + Δ)
    (hk : 1 ≤ k) (hs : s ∈ KSum C k) (ht : t ∈ KSum C k) (hst : s < t)
    (hnext : ∀ u ∈ KSum C k, s < u → t ≤ u) :
    t ≤ s + Δ := by
  obtain ⟨u, huK, hus, huΔ⟩ :=
    exists_kSum_Ioc hgap hk ⟨s, hs, le_refl s⟩ ⟨t, ht, hst⟩
  have := hnext u huK hus
  omega

/-- **Non-initial pre-interval: low shifted chain.** A pre-interval `[a, b]`
(anywhere in `Σ(S)`, not necessarily centred, `a` arbitrary) shifted by a
chaining list of block subset sums covers `[a + s₀, b + s₁] ⊆ Σ(S ∪ B)`.
This is `emergence_of_shift_chain` restated with the pre-interval named
`[a, b]` to make explicit that no centredness (`a + b = ∑ S`, cf.
`emergence_centered_of_shift_list`) is used. -/
theorem interval_of_noninitial_pre {S B : Finset ℕ} {a b s₀ s₁ : ℕ}
    (hab : a ≤ b) (hpre : Set.Icc a b ⊆ Sumset S) (hdisj : Disjoint S B)
    (l : List ℕ)
    (hlB : ∀ σ ∈ l, σ ∈ Sumset B)
    (hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (b - a + 1))
    (hhead : l.head? = some s₀) (hlast : l.getLast? = some s₁) :
    Set.Icc (a + s₀) (b + s₁) ⊆ Sumset (S ∪ B) :=
  emergence_of_shift_chain hab hpre hdisj l hlB hchain hhead hlast

/-- **Non-initial pre-interval emergence (centred conclusion).** Given a
pre-interval `[a, b] ⊆ Σ(S)` located anywhere (in particular `a > 0` and
`a + b ≠ ∑ S`; this is the (Hpre-int) situation), a disjoint block `B`, and a
shift list `l` of block subset sums chaining with gaps `≤ (b - a) + 1`, first
shift `s₀`, last shift `s₁` with `s₁ + s₀ = ∑ B`, the mirror-overlap condition
`(∑ S - b) + s₀ ≤ (b + s₁) + 1` and the size condition `2(a + s₀) ≤ ∑ S + ∑ B`,
the centred interval `[a + s₀, (∑ S + ∑ B) - (a + s₀)] ⊆ Σ(S ∪ B)` holds.
The mirror interval `[(∑ S) - b, (∑ S) - a] ⊆ Σ(S)` (complementation,
`interval_mirror_subset`) is what closes the top half; no centredness of
`[a, b]` is assumed. -/
theorem emergence_centered_of_noninitial_pre {S B : Finset ℕ} {a b s₀ s₁ : ℕ}
    (hab : a ≤ b) (hb : b ≤ ∑ s ∈ S, s)
    (hpre : Set.Icc a b ⊆ Sumset S) (hdisj : Disjoint S B)
    (l : List ℕ)
    (hlB : ∀ σ ∈ l, σ ∈ Sumset B)
    (hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (b - a + 1))
    (hhead : l.head? = some s₀) (hlast : l.getLast? = some s₁)
    (hs1eq : s₁ + s₀ = ∑ s ∈ B, s)
    (hover : ((∑ s ∈ S, s) - b) + s₀ ≤ (b + s₁) + 1)
    (h2 : 2 * (a + s₀) ≤ (∑ s ∈ S, s) + (∑ s ∈ B, s)) :
    Set.Icc (a + s₀) ((∑ s ∈ S, s) + (∑ s ∈ B, s) - (a + s₀)) ⊆ Sumset (S ∪ B) :=
  emergence_centered_two_interval hab hb hpre hdisj l hlB hchain hhead hlast
    hs1eq hover h2

/-- **Bound form for non-initial pre.** If moreover `a ≤ C₀ * G` and
`s₀ ≤ K * G`, the emergence constant `Anew = a + s₀` satisfies
`Anew ≤ (C₀ + K) * G` (the (Hpre-int) budget shape `A ≤ a + s₀`). -/
theorem exists_centered_of_noninitial_pre_bound {S B : Finset ℕ}
    {a b s₀ s₁ C₀ K G : ℕ}
    (hab : a ≤ b) (hb : b ≤ ∑ s ∈ S, s)
    (hpre : Set.Icc a b ⊆ Sumset S) (hdisj : Disjoint S B)
    (l : List ℕ)
    (hlB : ∀ σ ∈ l, σ ∈ Sumset B)
    (hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (b - a + 1))
    (hhead : l.head? = some s₀) (hlast : l.getLast? = some s₁)
    (hs1eq : s₁ + s₀ = ∑ s ∈ B, s)
    (hover : ((∑ s ∈ S, s) - b) + s₀ ≤ (b + s₁) + 1)
    (h2 : 2 * (a + s₀) ≤ (∑ s ∈ S, s) + (∑ s ∈ B, s))
    (hs0 : s₀ ≤ K * G) (ha : a ≤ C₀ * G) :
    ∃ Anew : ℕ, Anew ≤ (C₀ + K) * G ∧ 2 * Anew ≤ (∑ s ∈ S, s) + (∑ s ∈ B, s) ∧
      Set.Icc Anew ((∑ s ∈ S, s) + (∑ s ∈ B, s) - Anew) ⊆ Sumset (S ∪ B) :=
  emergence_A_le_two_interval hab hb hpre hdisj l hlB hchain hhead hlast
    hs1eq hover h2 hs0 ha

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 4 printed theorems standard-3 only. -/
