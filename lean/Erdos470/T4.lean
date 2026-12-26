import Erdos470.Regime2

/-!
Scratch (wave2_07, T4 Regime-II E<M leaf): the two combinatorial lemmas behind the
direct-representation reduction.  NOT part of the project build; compile with
`lake env lean /tmp/opencode/wave2_07_T4.lean` from the project `lean/` dir.

`mixed_sumset`: if s1, s2 are subset sums of the proper divisors of M and q ∤ M,
then s1 + q*s2 is a subset sum of the proper divisors of M*q (use the two
witnessing finsets, the second scaled by q; they are disjoint since q ∤ M).
`zone1`: the centre interval for M alone hits E (no complement trick needed).
-/
namespace Erdos470

open Erdos470 Finset

/-- Proper divisors of `M` are proper divisors of `M * q`. -/
theorem properDivisors_subset_mul {M q : ℕ} (hq : 0 < q) :
    M.properDivisors ⊆ (M * q).properDivisors := by
  intro e he
  rw [Nat.mem_properDivisors] at he ⊢
  exact ⟨he.1.trans (Nat.dvd_mul_right M q),
    lt_of_lt_of_le he.2 (Nat.le_mul_of_pos_right M hq)⟩

/-- **Mixed-group lemma (T4).** `s1, s2 ∈ Σ(Prop M)` (with `0 < q`, `q ∤ M`)
implies `s1 + q * s2 ∈ Σ(Prop (M*q))`. -/
theorem mixed_sumset {M q s1 s2 : ℕ} (hq0 : 0 < q) (hq : ¬ q ∣ M) (_hM : 0 < M)
    (h1 : s1 ∈ Sumset M.properDivisors) (h2 : s2 ∈ Sumset M.properDivisors) :
    s1 + q * s2 ∈ Sumset (M * q).properDivisors := by
  simp only [Sumset, Set.mem_setOf_eq] at h1 h2 ⊢
  obtain ⟨T1, hT1, hsum1⟩ := h1
  obtain ⟨T2, hT2, hsum2⟩ := h2
  refine ⟨T1 ∪ T2.image (q * ·), ?_, ?_⟩
  · intro e he
    rw [Finset.mem_union, Finset.mem_image] at he
    rw [Nat.mem_properDivisors]
    rcases he with he | ⟨t, ht, rfl⟩
    · exact Nat.mem_properDivisors.mp (properDivisors_subset_mul hq0 (hT1 he))
    · have htM := Nat.mem_properDivisors.mp (hT2 ht)
      constructor
      · have h1 : q * t ∣ q * M := Nat.mul_dvd_mul_left q htM.1
        rwa [Nat.mul_comm q M] at h1
      · have h2 : q * t < q * M := (Nat.mul_lt_mul_left hq0).mpr htM.2
        rwa [Nat.mul_comm q M] at h2
  · have hdisj : Disjoint T1 (T2.image (q * ·)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_image] at he2
      obtain ⟨t, ht, rfl⟩ := he2
      have heM : q * t ∣ M := (Nat.mem_properDivisors.mp (hT1 he1)).1
      exact hq (dvd_trans (Nat.dvd_mul_right q t) heM)
    rw [Finset.sum_union hdisj, Finset.sum_image, hsum1]
    · rw [← hsum2, Finset.mul_sum]
    · intro x _ y _ hxy
      exact Nat.mul_left_cancel hq0 hxy

/-- **Zone 1 (T4).** If `[A, cap M - A] ⊆ Σ(Prop M)` and `E` lies in that
interval, then `E ∈ Σ(Prop (M*q))` directly — no complement trick, no
`dq ≤ cap` hypothesis. -/
theorem zone1 {M q E A : ℕ} (hq : 0 < q)
    (hc : Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors)
    (hE : E ∈ Set.Icc A (cap M - A)) :
    E ∈ Sumset (M * q).properDivisors :=
  Sumset.mono (properDivisors_subset_mul hq) (hc hE)

/-- **Top-mixed corollaries combined.** If `s1, s2` both lie in the centre
interval of `M` and `E = s1 + q * s2`, then `E ∈ Σ(Prop (M*q))`.
(Take `s2 = (E - A) / q`, `s1 = E - q * s2`; see wave2_07_T4.md Lemma C.) -/
theorem top_mixed {M q E A s1 s2 : ℕ} (hq0 : 0 < q) (hq : ¬ q ∣ M) (hM : 0 < M)
    (hc : Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors)
    (hs1 : s1 ∈ Set.Icc A (cap M - A)) (hs2 : s2 ∈ Set.Icc A (cap M - A))
    (hE : E = s1 + q * s2) :
    E ∈ Sumset (M * q).properDivisors :=
  hE ▸ mixed_sumset hq0 hq hM (hc hs1) (hc hs2)

end Erdos470
