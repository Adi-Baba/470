import Erdos470.BatchSeed
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination

/-!
# Wave-3 W3-A/B infrastructure: Theorem R (batch seed + Ψ\*-growth ⇒ centre interval)

Scratch, transplantable, with no incomplete proofs. Compiles against the integrated project
modules `Erdos470.BatchSeed` (which re-exports `Erdos470.CentreBridge` /
`Erdos470.Regime2`: `Sumset.extend`, `Sumset.compl`, `extend_list`, `dnat`,
`cap`, `Psi`) and Mathlib's `Finset.sort`.

## Definitions match
* `Psi M D = ∑ e ∈ M.divisors, (if e < D then e else 0)` (`Erdos470.Fringe`),
  i.e. `Ψ_M(D) = Σ_{e|M, e<D} e` (#04 §4.2).
* `PsiStar M B D = Psi M D + ∑ s ∈ B.filter (D ≤ s), s`, i.e.
  `Ψ*(D) := Ψ_M(D) + Σ_{s∈B, s≥D} s` (#04 Theorem R, eq. (G); #05w2 §4).
  Growth (G) `Ψ*(D) ≥ D + 2A − 1` is written in the ℕ-safe form
  `D + 2*A ≤ PsiStar M B D + 1`.

## What is proved
* `psiStar_eq`: `Ψ*(D) = (∑ B) + ∑_{e∈proper\B, e<D} e` — the exact
  translation of Ψ\* into the `extend_list` running-top bookkeeping.
* `fit_iff_psiStar`: at each adjoined `D`, the `extend_list` fit condition
  `A + D ≤ W + (adjoined-so-far) + 1` (with `W = (∑B) − A`) is *equivalent* to
  Ψ\*-growth (G) at `D`.
* `interval_of_batch_and_growth` (Theorem R): batch `B ⊆ properDivisors` with
  centre seed `[A, (∑B)−A] ⊆ Σ(B)`, `2A ≤ ∑B`, and (G) at every
  `D ∈ properDivisors \ B` give `[A, cap M − A] ⊆ Σ(properDivisors)`.
  Proof: `extend_list` applied to `R.sort (· ≤ ·)` for `R = proper \ B`
  (increasing order, so the adjoined-so-far sum at `D` is exactly
  `∑_{e∈R, e<D} e`, identified by `toFinset_prefix_sort`).
* `centre_of_batch_and_growth`: Theorem R + size `A ≤ d·q`, `A ≤ cap − d·q`
  (and `d·q ≤ cap`) gives the conclusion of `centre_hypothesis` with the
  batch witness `A`. Note the arithmetic hypotheses of `centre_hypothesis`
  (odd, deficient, `p_min ≥ 29`, admissibility) are *not* needed for the
  interval conclusion: they are what will eventually discharge seed/growth.
* `centre_hypothesis_of_batch_and_growth`: same conclusion under the full
  `centre_hypothesis` hypothesis list (arithmetic ones unused, kept for
  drop-in compatibility with `Regime2.centre_hypothesis`).
* Sufficient growth forms (#04 §4.2 corollaries): Ψ alone (`Psi ≥ D+2A−1`
  form) and the stronger `2D+A` form each imply (G); and the universal bound
  `∑B ≤ Ψ*(D)` giving the small range `D + 2A ≤ (∑B) + 1` (#04/#05 §4.3).
* Bonus j-fold component at `j = 2` (pairs, #05w2 §4.2): `pairProdSum`,
  `pairProdSum_insert`, `two_mul_pairProdSum_eq` (`2·e₂ = A² − Q` in ℤ),
  `pairProdSum_le_Psi_of_primes` (`e₂ ≤ Ψ_M(D)`), and `psiStarGrowth_of_pairs`
  (pairs close (G) when `3·Bd ≤ ΣS`, pairwise products `< D`, and
  `D + 2A ≤ 3·Bd² + 1`). General `j` is not formalised (see md report).

## Exact remaining hypotheses (stated as hypotheses, not proved here)
After Theorem R the Regime-II centre on the `E ≥ M` branch needs exactly:
* **(S) batch seed:** some `B ⊆ M.properDivisors` and `A` with
  `[A, (∑B)−A] ⊆ Σ(B)` and `2A ≤ ∑B` (batch-seed emergence (E), #05w2 §3.3);
* **(G/MID) Ψ\*-growth:** `∀ D ∈ properDivisors \ B, D + 2A ≤ Ψ*(D) + 1`
  (large/small/pairs ranges proved in #04 §4.3 / #05w2 §4; middle open);
* **(Sz) size:** `A ≤ d·q` (from `A ≤ p_max < q ≤ d·q`, #04 §5) and the
  genuine pair hypothesis `A ≤ cap − d·q` (= `(htA)`, stronger than
  `ht : 29 ≤ cap − d·q`; the `|t| < A` leaf is T4/tiny, #05w2 §5).
-/

namespace Erdos470

open Finset

/-- **Ψ\*** (Theorem R, #04 §4.2): `Ψ*_M(D) = Ψ_M(D) + Σ_{s∈B, s≥D} s`, where
`B` is the seed batch. -/
def PsiStar (M : ℕ) (B : Finset ℕ) (D : ℕ) : ℕ :=
  Psi M D + ∑ s ∈ B.filter (D ≤ ·), s

/-- For `D < M`, `Psi M D` is the sum over proper divisors below `D`
(divisors below `D` are already proper). -/
theorem psi_eq_sum_proper_filter_lt {M D : ℕ} (hDM : D < M) (hM : M ≠ 0) :
    Psi M D = ∑ e ∈ M.properDivisors.filter (· < D), e := by
  have h1 : Psi M D = ∑ d ∈ M.divisors.filter (· < D), d := by
    unfold Psi
    rw [← Finset.sum_filter]
  have h2 : M.divisors.filter (· < D) = M.properDivisors.filter (· < D) := by
    ext x
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hxDvd, _⟩, hxlt⟩
      exact ⟨⟨hxDvd, lt_trans hxlt hDM⟩, hxlt⟩
    · rintro ⟨⟨hxDvd, _⟩, hxlt⟩
      exact ⟨⟨hxDvd, hM⟩, hxlt⟩
  rw [h1, h2]

/-- **Ψ\* bookkeeping identity.** For `B ⊆ M.properDivisors` and `D < M`:
`Ψ*_M^B(D) = (∑ s ∈ B, s) + ∑_{e ∈ properDivisors \ B, e < D} e`.
That is, Ψ\* is exactly the `extend_list` running top `W + (adjoined so far)`
before adjoining `D` in increasing order, plus the seed constant `A`:
`W + prefix = ∑B − A + prefix`, and `Ψ* − (D + 2A − 1) = W + 1 − (A + D)`. -/
theorem psiStar_eq_sum_add_filter {M D : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors) (hDM : D < M) :
    PsiStar M B D
      = (∑ s ∈ B, s) + ∑ e ∈ (M.properDivisors \ B).filter (· < D), e := by
  have hM : M ≠ 0 := by omega
  have hPsi : Psi M D = ∑ e ∈ M.properDivisors.filter (· < D), e :=
    psi_eq_sum_proper_filter_lt hDM hM
  have hpartP : (∑ e ∈ M.properDivisors.filter (· < D), e)
      = (∑ e ∈ B.filter (· < D), e)
        + ∑ e ∈ (M.properDivisors \ B).filter (· < D), e := by
    have hEq : M.properDivisors.filter (· < D)
        = B.filter (· < D) ∪ (M.properDivisors \ B).filter (· < D) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxP, hxD⟩
        by_cases hxB : x ∈ B
        · exact Or.inl ⟨hxB, hxD⟩
        · exact Or.inr ⟨⟨hxP, hxB⟩, hxD⟩
      · rintro (⟨hxB, hxD⟩ | ⟨⟨hxP, _⟩, hxD⟩)
        · exact ⟨hB hxB, hxD⟩
        · exact ⟨hxP, hxD⟩
    have hDisj : Disjoint (B.filter (· < D))
        ((M.properDivisors \ B).filter (· < D)) := by
      rw [Finset.disjoint_left]
      intro x hxB hxR
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hxB hxR
      exact hxR.1.2 hxB.1
    rw [hEq, Finset.sum_union hDisj]
  have hpartB := Finset.sum_filter_add_sum_filter_not B (· < D) (fun s : ℕ => s)
  have htail : B.filter (D ≤ ·) = B.filter (fun s : ℕ => ¬ s < D) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
  unfold PsiStar
  rw [hPsi, hpartP, htail]
  omega

/-- **Ψ\* condition ⟺ `extend_list` fit condition at `D`.** With seed top
`W = (∑B) − A` and adjoined-so-far sum `∑_{e∈proper\B, e<D} e`,
`A + D ≤ W + (adjoined so far) + 1` holds iff Ψ\*-growth
`D + 2A ≤ Ψ*(D) + 1` holds at `D`. -/
theorem fit_iff_psiStar {M D A : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors) (hDM : D < M) (hA2 : 2 * A ≤ ∑ s ∈ B, s) :
    (A + D ≤ (∑ s ∈ B, s) - A
        + (∑ e ∈ (M.properDivisors \ B).filter (· < D), e) + 1)
      ↔ D + 2 * A ≤ PsiStar M B D + 1 := by
  rw [psiStar_eq_sum_add_filter hB hDM]
  omega

/-- Universal bound: the batch sum alone is below Ψ\*
(`∑B ≤ Ψ*(D)` for `D < M`). Gives the small growth range
`D + 2A ≤ (∑B) + 1` (#04 §4.3, #05w2 §4.1). -/
theorem sum_batch_le_psiStar {M D : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors) (hDM : D < M) :
    (∑ s ∈ B, s) ≤ PsiStar M B D := by
  rw [psiStar_eq_sum_add_filter hB hDM]
  omega

/-- Ψ\*-growth in the small range: if `D + 2A ≤ (∑B) + 1` then (G) holds at `D`. -/
theorem psiStarGrowth_of_small {M D A : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors) (hDM : D < M)
    (hsmall : D + 2 * A ≤ (∑ s ∈ B, s) + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  have h := sum_batch_le_psiStar hB hDM (D := D)
  omega

/-- **Sufficient form (tail dropped, #04 §4.2 (ii)):** Ψ-growth
`D + 2A ≤ Ψ_M(D) + 1` at every non-batch proper divisor implies Ψ\*-growth. -/
theorem psiStarGrowth_of_psi {M A : ℕ} {B : Finset ℕ}
    (h : ∀ D ∈ M.properDivisors \ B, D + 2 * A ≤ Psi M D + 1) :
    ∀ D ∈ M.properDivisors \ B, D + 2 * A ≤ PsiStar M B D + 1 := by
  intro D hD
  have hD' := h D hD
  unfold PsiStar
  omega

/-- **Sufficient form (#04 §4.2 (i)):** the stronger Ψ-form
`2D + A ≤ Ψ_M(D) + 1` together with `A ≤ D` implies Ψ\*-growth. -/
theorem psiStarGrowth_of_two_mul_psi {M A : ℕ} {B : Finset ℕ}
    (h : ∀ D ∈ M.properDivisors \ B, 2 * D + A ≤ Psi M D + 1)
    (hDA : ∀ D ∈ M.properDivisors \ B, A ≤ D) :
    ∀ D ∈ M.properDivisors \ B, D + 2 * A ≤ PsiStar M B D + 1 := by
  intro D hD
  have h1 := h D hD
  have h2 := hDA D hD
  unfold PsiStar
  omega

/-- A nodup list sums to the sum over its `toFinset`. -/
theorem list_sum_eq_sum_toFinset {l : List ℕ} (hl : l.Nodup) :
    l.sum = ∑ x ∈ l.toFinset, x := by
  have h := List.sum_toFinset (fun x : ℕ => x) hl
  simpa using h.symm

/-- **Sorted prefix identification.** If `R.sort (· ≤ ·) = l₁ ++ d :: l₂`,
then `l₁` is exactly the finset of elements of `R` below `d`:
pairwise `≤` gives `∀ x ∈ l₁, x ≤ d` and `∀ x ∈ l₂, d ≤ x`; nodup gives
`x ≠ d` for `x ∈ l₁`. Hence the adjoined-so-far finset before `d` (in
increasing order) is `R.filter (· < d)`. -/
theorem toFinset_prefix_sort {R : Finset ℕ} {l₁ l₂ : List ℕ} {d : ℕ}
    (hsplit : R.sort (· ≤ ·) = l₁ ++ d :: l₂) :
    l₁.toFinset = R.filter (· < d) := by
  have hpw : (l₁ ++ d :: l₂).Pairwise (· ≤ ·) :=
    hsplit ▸ Finset.pairwise_sort R (· ≤ ·)
  have hnd : (l₁ ++ d :: l₂).Nodup :=
    hsplit ▸ Finset.sort_nodup R (· ≤ ·)
  have hmem : ∀ x : ℕ, x ∈ l₁ ++ d :: l₂ ↔ x ∈ R := by
    intro x
    rw [← hsplit]
    exact Finset.mem_sort (· ≤ ·)
  have hle1 : ∀ x ∈ l₁, x ≤ d := by
    intro x hx
    exact (List.pairwise_append.mp hpw).2.2 x hx d (by simp)
  have hne1 : ∀ x ∈ l₁, x ≠ d := by
    intro x hx hxd
    exact (List.nodup_append.mp hnd).2.2 x hx d (by simp) hxd
  have hle2 : ∀ x ∈ l₂, d ≤ x := by
    intro x hx
    have hpw2 : ((l₁ ++ [d]) ++ l₂).Pairwise (· ≤ ·) := by
      simpa using hpw
    exact (List.pairwise_append.mp hpw2).2.2 d (by simp) x hx
  ext x
  simp only [List.mem_toFinset, Finset.mem_filter]
  constructor
  · intro hx
    have hxlt : x < d := by
      have h1 := hle1 x hx
      have h2 := hne1 x hx
      omega
    exact ⟨(hmem x).mp (List.mem_append_left _ hx), hxlt⟩
  · rintro ⟨hxR, hxd⟩
    have hxmem : x ∈ l₁ ++ d :: l₂ := (hmem x).mpr hxR
    rw [List.mem_append] at hxmem
    rcases hxmem with hx1 | hx2
    · exact hx1
    · simp only [List.mem_cons] at hx2
      rcases hx2 with h_eq | hx2
      · exact absurd h_eq (by omega)
      · have hle := hle2 x hx2
        exact absurd hle (by omega)

/-- **Theorem R (extend reduction, #04 §4.2).** Batch `B ⊆ M.properDivisors`
with centre seed `[A, (∑B) − A] ⊆ Σ(B)`, `2A ≤ ∑B`, and Ψ\*-growth (G) at
every proper divisor outside the batch, gives the full centre interval
`[A, cap M − A] ⊆ Σ(M.properDivisors)`. -/
theorem interval_of_batch_and_growth {M A : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors)
    (hseed : Set.Icc A ((∑ s ∈ B, s) - A) ⊆ Sumset B)
    (hA2 : 2 * A ≤ ∑ s ∈ B, s)
    (hgrowth : ∀ D ∈ M.properDivisors \ B, D + 2 * A ≤ PsiStar M B D + 1) :
    Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors := by
  have hfit : ∀ (l₁ l₂ : List ℕ) (d : ℕ),
      (M.properDivisors \ B).sort (· ≤ ·) = l₁ ++ d :: l₂ →
      A + d ≤ ((∑ s ∈ B, s) - A) + l₁.sum + 1 := by
    intro l₁ l₂ d hsplit
    have hdR : d ∈ M.properDivisors \ B := by
      have hdmem : d ∈ (M.properDivisors \ B).sort (· ≤ ·) := by
        rw [hsplit]
        simp
      exact (Finset.mem_sort (· ≤ ·)).mp hdmem
    have hdP : d ∈ M.properDivisors := (Finset.mem_sdiff.mp hdR).1
    have hdB : d ∉ B := (Finset.mem_sdiff.mp hdR).2
    have hdltM : d < M := (Nat.mem_properDivisors.mp hdP).2
    have hpre : l₁.toFinset = (M.properDivisors \ B).filter (· < d) :=
      toFinset_prefix_sort hsplit
    have hnd1 : l₁.Nodup := by
      have hnd : ((M.properDivisors \ B).sort (· ≤ ·)).Nodup :=
        Finset.sort_nodup _ _
      rw [hsplit] at hnd
      exact (List.nodup_append.mp hnd).1
    have hl1sum : l₁.sum
        = ∑ e ∈ (M.properDivisors \ B).filter (· < d), e := by
      rw [list_sum_eq_sum_toFinset hnd1, hpre]
    rw [hl1sum]
    exact (fit_iff_psiStar hB hdltM hA2).mpr
      (hgrowth d (Finset.mem_sdiff.mpr ⟨hdP, hdB⟩))
  have hext := extend_list (S := B) (K := A) (W := (∑ s ∈ B, s) - A) hseed
    ((M.properDivisors \ B).sort (· ≤ ·))
    (Finset.sort_nodup _ _)
    (by
      intro d hd
      have hdR : d ∈ M.properDivisors \ B := (Finset.mem_sort (· ≤ ·)).mp hd
      exact (Finset.mem_sdiff.mp hdR).2)
    hfit
  have hsumR : ((M.properDivisors \ B).sort (· ≤ ·)).sum
      = ∑ e ∈ M.properDivisors \ B, e := by
    rw [list_sum_eq_sum_toFinset (Finset.sort_nodup _ _),
      Finset.sort_toFinset]
  have hcap : cap M = (∑ s ∈ B, s) + ∑ e ∈ M.properDivisors \ B, e := by
    have h := Finset.sum_sdiff (f := fun x : ℕ => x) hB
    rw [sum_properDivisors] at h
    omega
  have htop : ((∑ s ∈ B, s) - A)
        + ((M.properDivisors \ B).sort (· ≤ ·)).sum = cap M - A := by
    omega
  rw [htop] at hext
  have hfin : B ∪ ((M.properDivisors \ B).sort (· ≤ ·)).toFinset
      = M.properDivisors := by
    rw [Finset.sort_toFinset]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hxB | ⟨hxP, _⟩)
      · exact hB hxB
      · exact hxP
    · intro hxP
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr ⟨hxP, hxB⟩
  rwa [hfin] at hext

/-- **Conditional `centre_hypothesis` from a batch (Theorem R + size).**
Same conclusion as `Regime2.centre_hypothesis`, with witness `A` from the
batch. Remaining inputs are exactly (S) batch seed, (G) Ψ\*-growth, and the
size bounds `A ≤ d·q`, `A ≤ cap − d·q` (with `d·q ≤ cap`). -/
theorem centre_of_batch_and_growth {M q A : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors)
    (hseed : Set.Icc A ((∑ s ∈ B, s) - A) ⊆ Sumset B)
    (hA2 : 2 * A ≤ ∑ s ∈ B, s)
    (hgrowth : ∀ D ∈ M.properDivisors \ B, D + 2 * A ≤ PsiStar M B D + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (_hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q :=
  ⟨A, interval_of_batch_and_growth hB hseed hA2 hgrowth, hsize1, hsize2⟩

/-- Drop-in form with the full `centre_hypothesis` hypothesis list.
The arithmetic hypotheses are unused for the interval conclusion (they are
the eventual source of (S)/(G)/(Sz)); they are kept so the statement can be
substituted for the open obligation in `Regime2.centre_hypothesis` once (S), (G),
(Sz) are discharged. -/
theorem centre_hypothesis_of_batch_and_growth (M q : ℕ) (_hM1 : 1 < M) (_hM : Odd M)
    (_hd : 0 < deficiency M) (_hmin : ∀ p, p.Prime → p ∣ M → 29 ≤ p) (_hq : q.Prime)
    (_hadm : (2 * q : ℚ) / (q + 1) < I M)
    (hE : dnat M * q ≤ cap M)
    (_ht : 29 ≤ cap M - dnat M * q)
    {A : ℕ} {Bset : Finset ℕ}
    (hB : Bset ⊆ M.properDivisors)
    (hseed : Set.Icc A ((∑ s ∈ Bset, s) - A) ⊆ Sumset Bset)
    (hA2 : 2 * A ≤ ∑ s ∈ Bset, s)
    (hgrowth : ∀ D ∈ M.properDivisors \ Bset, D + 2 * A ≤ PsiStar M Bset D + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q :=
  centre_of_batch_and_growth hB hseed hA2 hgrowth hsize1 hsize2 hE

/-! ## Bonus component: j-fold products, j = 2 (pairs)

#05w2 §4.2 j-fold lemma specialised to `j = 2`: for a finset `S` of primes
(divisors of `M`) all of whose pairwise products are `< D`,
`pairProdSum S = Σ_{T∈S.powersetCard 2} ∏ T ≤ Ψ_M(D)`, and algebraically
`2·pairProdSum S = (Σ_{x∈S} x)² − Σ_{x∈S} x²` (in ℤ). With `x ≤ Bd` on `S`,
`Σx² ≤ Bd·Σx`, so if `Σx ≥ 3·Bd` then `pairProdSum S ≥ 3·Bd²`, which closes
Ψ\*-growth at `D` whenever `D + 2A ≤ 3·Bd² + 1` (`psiStarGrowth_of_pairs`).
This recovers the `j = 2` case of #04 §4.3's pairs subrange. The general-`j`
expansion inequality is *not* formalised here (tuple-expansion bookkeeping
is not clean); `j = 2` is the proved component. -/

/-- Sum of products over 2-element subsets: `e₂(S)` in #05w2 §4.2 notation. -/
def pairProdSum (S : Finset ℕ) : ℕ :=
  ∑ T ∈ S.powersetCard 2, ∏ x ∈ T, x

/-- Inserting `a ∉ S` adds exactly the pairs `{a, y}`, `y ∈ S`. -/
theorem pairProdSum_insert {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) :
    pairProdSum (insert a S) = pairProdSum S + a * (∑ y ∈ S, y) := by
  unfold pairProdSum
  have hpc : (insert a S).powersetCard 2
      = S.powersetCard 2 ∪ (S.powersetCard 1).image (insert a) :=
    Finset.powersetCard_succ_insert ha 1
  have hdisj : Disjoint (S.powersetCard 2)
      ((S.powersetCard 1).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT hTimg
    obtain ⟨hTS, _⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hTimg
    obtain ⟨hUS, _⟩ := Finset.mem_powersetCard.mp hU
    exact ha (hTS (Finset.mem_insert_self a U))
  have hinj : Set.InjOn (fun U : Finset ℕ => insert a U)
      ((S.powersetCard 1) : Set (Finset ℕ)) := by
    intro U hU V hV hEq
    have hU' := Finset.mem_coe.mp hU
    have hV' := Finset.mem_coe.mp hV
    obtain ⟨hUS, hcardU⟩ := Finset.mem_powersetCard.mp hU'
    obtain ⟨hVS, hcardV⟩ := Finset.mem_powersetCard.mp hV'
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcardU
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hcardV
    have hyS : y ∈ S := hUS (by simp)
    have hzS : z ∈ S := hVS (by simp)
    have hyz : y ∈ insert a ({z} : Finset ℕ) := by
      have hmem : y ∈ insert a ({y} : Finset ℕ) := by simp
      rwa [show insert a ({y} : Finset ℕ) = insert a ({z} : Finset ℕ)
        from hEq] at hmem
    rw [Finset.mem_insert, Finset.mem_singleton] at hyz
    rcases hyz with h | h
    · exact absurd (h ▸ hyS) ha
    · rw [h]
  rw [hpc, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.powersetCard_one, Finset.sum_map]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have hay : a ∉ ({y} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    intro h
    exact ha (h ▸ hy)
  show (∏ x ∈ insert a ({y} : Finset ℕ), x) = a * y
  rw [Finset.prod_insert hay, Finset.prod_singleton]

/-- **Pairs identity (j = 2 of #05w2 §4.2), in ℤ:**
`2·e₂(S) = (Σ_{x∈S} x)² − Σ_{x∈S} x²`. -/
theorem two_mul_pairProdSum_eq {S : Finset ℕ} :
    (2 : ℤ) * ((pairProdSum S : ℕ) : ℤ)
      = (∑ x ∈ S, (x : ℤ)) ^ 2 - ∑ x ∈ S, (x : ℤ) ^ 2 := by
  induction S using Finset.induction with
  | empty =>
    have hpc : (∅ : Finset ℕ).powersetCard 2 = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simp
    simp [pairProdSum, hpc]
  | insert a S ha ih =>
    rw [pairProdSum_insert ha]
    push_cast
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linear_combination ih

/-- **Pair products are distinct divisors below `D`, hence contribute to Ψ.**
For `S` a finset of prime divisors of `M` with all pairwise products `< D`:
`e₂(S) ≤ Ψ_M(D)`. (Products `p·q`, `p ≠ q` prime divisors, divide `M` by
coprimality; distinct 2-subsets give distinct products by prime divisibility.) -/
theorem pairProdSum_le_Psi_of_primes {M D : ℕ} {S : Finset ℕ} (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (hlt : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p * q < D) :
    pairProdSum S ≤ Psi M D := by
  have hPsiEq : Psi M D = ∑ e ∈ M.divisors.filter (· < D), e := by
    unfold Psi
    rw [← Finset.sum_filter]
  have hsub : (S.powersetCard 2).image (fun T => ∏ x ∈ T, x)
      ⊆ M.divisors.filter (· < D) := by
    intro z hz
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hTS, hcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨p, q, hpq, hTeq⟩ := Finset.card_eq_two.mp hcard
    have hpS : p ∈ S := hTS (by rw [hTeq]; simp)
    have hqS : q ∈ S := hTS (by rw [hTeq]; simp)
    have hprod : ∏ x ∈ T, x = p * q := by
      rw [hTeq]
      exact Finset.prod_pair hpq
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hM⟩, ?_⟩
    · rw [hprod]
      exact ((Nat.coprime_primes (hS p hpS).1 (hS q hqS).1).mpr hpq).mul_dvd_of_dvd_of_dvd
        (hS p hpS).2 (hS q hqS).2
    · rw [hprod]
      exact hlt p hpS q hqS hpq
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ x ∈ T, x) ↑(S.powersetCard 2) := by
    intro T hT U hU hprodEq
    have hT' := Finset.mem_coe.mp hT
    have hU' := Finset.mem_coe.mp hU
    obtain ⟨hTS, hcardT⟩ := Finset.mem_powersetCard.mp hT'
    obtain ⟨hUS, hcardU⟩ := Finset.mem_powersetCard.mp hU'
    obtain ⟨p, q, hpq, hTeq⟩ := Finset.card_eq_two.mp hcardT
    obtain ⟨r, s, hrs, hUeq⟩ := Finset.card_eq_two.mp hcardU
    have hpS : p ∈ S := hTS (by rw [hTeq]; simp)
    have hqS : q ∈ S := hTS (by rw [hTeq]; simp)
    have hrS : r ∈ S := hUS (by rw [hUeq]; simp)
    have hsS : s ∈ S := hUS (by rw [hUeq]; simp)
    have hprodEq' : (∏ x ∈ T, x) = ∏ x ∈ U, x := hprodEq
    have hprod : p * q = r * s := by
      rw [hTeq, Finset.prod_pair hpq, hUeq, Finset.prod_pair hrs] at hprodEq'
      exact hprodEq'
    have hp := (hS p hpS).1
    have hdvd : p ∣ r * s := ⟨q, hprod.symm⟩
    rcases (hp.dvd_mul.mp hdvd) with h | h
    · have hpr : p = r :=
        (Nat.prime_dvd_prime_iff_eq hp (hS r hrS).1).mp h
      have hqs : q = s := by
        subst hpr
        exact Nat.mul_left_cancel hp.pos hprod
      rw [hTeq, hUeq, hpr, hqs]
    · have hps : p = s :=
        (Nat.prime_dvd_prime_iff_eq hp (hS s hsS).1).mp h
      have hqr : q = r := by
        subst hps
        apply Nat.mul_left_cancel hp.pos
        rw [hprod, Nat.mul_comm]
      rw [hTeq, hUeq, hps, hqr, Finset.pair_comm]
  have hsumImg : (∑ z ∈ (S.powersetCard 2).image (fun T => ∏ x ∈ T, x), z)
      = ∑ T ∈ S.powersetCard 2, ∏ x ∈ T, x :=
    Finset.sum_image hinj
  unfold pairProdSum
  rw [hPsiEq, ← hsumImg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le x)

/-- **Pairs close Ψ\*-growth (j = 2, #04 §4.3 / #05w2 §4.2).** If `S` is a
finset of prime divisors of `M` bounded by `Bd`, with `3·Bd ≤ ∑_{x∈S} x` and
all pairwise products `< D`, and `D + 2A ≤ 3·Bd² + 1`, then Ψ\*-growth (G)
holds at `D` (for any batch `B`): `D + 2A ≤ Ψ*(D) + 1`. -/
theorem psiStarGrowth_of_pairs {M D A Bd : ℕ} {S B : Finset ℕ} (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (hlt : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p * q < D)
    (hBnd : ∀ x ∈ S, x ≤ Bd)
    (hA3 : 3 * Bd ≤ ∑ x ∈ S, x)
    (hDle : D + 2 * A ≤ 3 * (Bd * Bd) + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  have hpair_le : pairProdSum S ≤ Psi M D :=
    pairProdSum_le_Psi_of_primes hM hS hlt
  have hId := two_mul_pairProdSum_eq (S := S)
  have hQle : ∑ x ∈ S, (x : ℤ) ^ 2 ≤ (Bd : ℤ) * ∑ x ∈ S, (x : ℤ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hxZ : (x : ℤ) ≤ (Bd : ℤ) := by exact_mod_cast hBnd x hx
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := by exact_mod_cast Nat.zero_le x
    calc (x : ℤ) ^ 2 = (x : ℤ) * (x : ℤ) := by ring
      _ ≤ (Bd : ℤ) * (x : ℤ) := mul_le_mul_of_nonneg_right hxZ hx0
  have hAz : (3 * (Bd : ℤ)) ≤ ∑ x ∈ S, (x : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hA3
  have hBd0 : (0 : ℤ) ≤ (Bd : ℤ) := by exact_mod_cast Nat.zero_le Bd
  have hpairZ : (3 * ((Bd : ℤ) * (Bd : ℤ))) ≤ ((pairProdSum S : ℕ) : ℤ) := by
    have hnn : (0 : ℤ) ≤ (∑ x ∈ S, (x : ℤ) - 3 * (Bd : ℤ))
        * (∑ x ∈ S, (x : ℤ) + 2 * (Bd : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hId, hQle, hnn]
  have hpairNat : 3 * (Bd * Bd) ≤ pairProdSum S := by
    have hcast : (((3 * (Bd * Bd) : ℕ)) : ℤ) ≤ ((pairProdSum S : ℕ) : ℤ) := by
      push_cast
      linarith [hpairZ]
    exact_mod_cast hcast
  unfold PsiStar
  omega

end Erdos470
