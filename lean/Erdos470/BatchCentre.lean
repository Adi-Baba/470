import Erdos470.ThmR
import Erdos470.Slack

/-!
# Wave-4 W4-I: divisor-batch conditional centre v2

ThmR's `PsiStar`, `fit_iff_psiStar`, `interval_of_batch_and_growth` and
`centre_of_batch_and_growth` already quantify over an arbitrary batch
`B ⊆ M.properDivisors` (not just primes): `PsiStar M B D` is defined for any
finset `B`, and the proofs only use `B ⊆ properDivisors`.  This file adds:

1. The `W`-form / extend-list fit-form centre for a general divisor batch:
   `interval_of_divisorBatch_and_fit` and `centre_of_divisorBatch_and_growth`,
   taking the seed as `[A, W] ⊆ Σ(B)` with `W + A = ∑ B` and the growth
   hypothesis literally in the `extend_list` fit form over the sorted list of
   `properDivisors \ B` (no `PsiStar` in the statement).  Plus the `PsiStar`
   form `centre_of_divisorBatch_and_growth_psiStar` (delegates to ThmR).
2. Translation lemmas for a general batch: the fit form with the adjoined sum
   and `W` named first (`growth_iff_fit_divisorBatch`), the head/tail identity
   `PsiStar + (batch head below D) = Psi + ∑ B`, and monotonicity in the batch
   (enlarging `B` enlarges `PsiStar`).
3. The large-range split as named definitions (`PsiStarGrowthCond`,
   `GrowthBelowThreshold`, `LargeRangeGrowth`) and
   `centre_of_batch_and_growth_large_range`: seed + growth below a threshold
   `T` + `LargeRangeGrowth` at `T` + size bounds give the centre conclusion.
   The intended instantiation is `T` with `D ≥ T` the large range
   `D ≥ M / μ` from wave-3 #01; the threshold and the large-range growth are
   explicit hypotheses, not proved here in general.
4. Mirror bridge (bonus): `psiStarGrowth_of_gFun_coDivisor` converts a
   co-divisor `g`-bound at `y = M / D` (via `Slack.mul_gFun_eq`, the Lemma-3
   pairing identity) into `PsiStar`-growth at `D`, for any batch `B`; and the
   `y ≤ 11` specialisation `psiStarGrowth_of_coDivisor_le_eleven` /
   `largeRangeGrowth_of_coDivisor_le_eleven` from `Slack`'s integrated
   `g ≥ 0` range.  The general large range `D ≥ M / μ₁₆` (wave-3 #01 math) is
   *not* proved here; only its statement shape above.
5. The candidate batch `B = {d ∣ M : d ≤ X}` as `divisorBatchLE`, with its
   subset lemma and a centre corollary.
-/

namespace Erdos470

open Finset

/-- **Centre interval from a divisor batch, fit form.**  Batch
`B ⊆ M.properDivisors`, seed `[A, W] ⊆ Σ(B)` with `W + A = ∑ B`, and the
`extend_list` fit condition at every adjoined `D` (in increasing order over
`properDivisors \ B`) give `[A, cap M − A] ⊆ Σ(properDivisors)`.  This is
ThmR's `interval_of_batch_and_growth` with the `PsiStar` hypothesis replaced
by the raw fit form and the seed top named `W`. -/
theorem interval_of_divisorBatch_and_fit {M A W : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors)
    (hseed : Set.Icc A W ⊆ Sumset B)
    (hW : W + A = ∑ s ∈ B, s)
    (hfit : ∀ (l₁ l₂ : List ℕ) (d : ℕ),
      (M.properDivisors \ B).sort (· ≤ ·) = l₁ ++ d :: l₂ →
      A + d ≤ W + l₁.sum + 1) :
    Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors := by
  have hext := extend_list (S := B) (K := A) (W := W) hseed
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
  have htop : W + ((M.properDivisors \ B).sort (· ≤ ·)).sum = cap M - A := by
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

/-- **Conditional centre for a general divisor batch (fit form).**  Given
`M q A B` with `B ⊆ M.properDivisors`, seed `[A, W] ⊆ Σ(B)`, `W + A = ∑ B`,
the `extend_list` fit form over the sorted `properDivisors \ B`, and size
`A ≤ d·q`, `A ≤ cap − d·q`, `d·q ≤ cap`, the centre conclusion holds with
witness `A`.  Plug in e.g. `B = {d ∣ M : d ≤ X}` (`divisorBatchLE`) or a
primes-plus-pair-products batch: only `B ⊆ properDivisors` is used. -/
theorem centre_of_divisorBatch_and_growth {M q A W : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors)
    (hseed : Set.Icc A W ⊆ Sumset B)
    (hW : W + A = ∑ s ∈ B, s)
    (hfit : ∀ (l₁ l₂ : List ℕ) (d : ℕ),
      (M.properDivisors \ B).sort (· ≤ ·) = l₁ ++ d :: l₂ →
      A + d ≤ W + l₁.sum + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (_hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q :=
  ⟨A, interval_of_divisorBatch_and_fit hB hseed hW hfit, hsize1, hsize2⟩

/-- **Conditional centre for a general divisor batch (`PsiStar` form).**
Same conclusion with growth stated as `PsiStar`-growth (ThmR eq. (G)); this
is `ThmR.centre_of_batch_and_growth` restated for the divisor-batch naming,
since ThmR's `PsiStar`/`fit_iff_psiStar` were already batch-general. -/
theorem centre_of_divisorBatch_and_growth_psiStar {M q A : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors)
    (hseed : Set.Icc A ((∑ s ∈ B, s) - A) ⊆ Sumset B)
    (hA2 : 2 * A ≤ ∑ s ∈ B, s)
    (hgrowth : ∀ D ∈ M.properDivisors \ B, D + 2 * A ≤ PsiStar M B D + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q :=
  centre_of_batch_and_growth hB hseed hA2 hgrowth hsize1 hsize2 hE

/-- **Growth ⟺ fit, adjoined-sum form (general batch).**  For arbitrary
`B ⊆ M.properDivisors`, `D < M`, `2A ≤ ∑ B`: `PsiStar`-growth at `D` is
equivalent to `A + D ≤ 1 + ((adjoined divisors below `D`) + W)` with
`W = (∑ B) − A` — the `extend_list` fit condition with the constant `1` and
the prefix sum named first.  This is `ThmR.fit_iff_psiStar` reordered; the
`PsiStar` definition was already batch-general. -/
theorem growth_iff_fit_divisorBatch {M D A : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors) (hDM : D < M) (hA2 : 2 * A ≤ ∑ s ∈ B, s) :
    (D + 2 * A ≤ PsiStar M B D + 1) ↔
      (A + D ≤ 1 + ((∑ e ∈ (M.properDivisors \ B).filter (· < D), e)
        + ((∑ s ∈ B, s) - A))) := by
  have h := fit_iff_psiStar hB hDM hA2
  constructor
  · intro hg
    have hfit := h.mpr hg
    omega
  · intro hfit'
    have hfit : A + D ≤ (∑ s ∈ B, s) - A
        + (∑ e ∈ (M.properDivisors \ B).filter (· < D), e) + 1 := by omega
    exact h.mp hfit

/-- **Head/tail bookkeeping (general batch).**
`Ψ*_B(D) + Σ_{s∈B, s<D} s = Ψ_M(D) + Σ_{s∈B} s`: moving the batch head below
`D` across the equation.  Equivalently `Ψ*(D) = Ψ_M(D) + ΣB − (batch head)`. -/
theorem psiStar_add_headBatch_eq {M D : ℕ} {B : Finset ℕ} :
    PsiStar M B D + (∑ s ∈ B.filter (· < D), s)
      = Psi M D + (∑ s ∈ B, s) := by
  have hpart := Finset.sum_filter_add_sum_filter_not B (· < D) (fun s : ℕ => s)
  have htail : B.filter (D ≤ ·) = B.filter (fun s : ℕ => ¬ s < D) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
  unfold PsiStar
  rw [htail]
  omega

/-- **`PsiStar` is monotone in the batch:** enlarging `B` (e.g. from primes
to all divisors `≤ X`) can only enlarge the tail term, hence `Ψ*`. -/
theorem psiStar_mono_batch {M D : ℕ} {B B' : Finset ℕ} (hBB : B ⊆ B') :
    PsiStar M B D ≤ PsiStar M B' D := by
  unfold PsiStar
  have hsub : B.filter (D ≤ ·) ⊆ B'.filter (D ≤ ·) := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hBB hx.1, hx.2⟩
  have hsum : (∑ s ∈ B.filter (D ≤ ·), s) ≤ ∑ s ∈ B'.filter (D ≤ ·), s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le x)
  omega

/-- Growth for a smaller batch transfers to a larger batch: if
`PsiStar`-growth for `B` holds at every `D ∈ properDivisors \ B`, it holds
for any `B' ⊇ B` at every `D ∈ properDivisors \ B'` (smaller domain, larger
`PsiStar`). -/
theorem psiStarGrowth_mono_batch {M A : ℕ} {B B' : Finset ℕ} (hBB : B ⊆ B')
    (h : ∀ D ∈ M.properDivisors \ B, D + 2 * A ≤ PsiStar M B D + 1) :
    ∀ D ∈ M.properDivisors \ B', D + 2 * A ≤ PsiStar M B' D + 1 := by
  intro D hD
  have hDmem : D ∈ M.properDivisors \ B := by
    simp only [Finset.mem_sdiff] at hD ⊢
    exact ⟨hD.1, fun hDB => hD.2 (hBB hDB)⟩
  have h1 := h D hDmem
  have h2 := psiStar_mono_batch (M := M) (D := D) hBB
  omega

/-- **Full `PsiStar`-growth condition for a batch** (ThmR eq. (G), bundled). -/
def PsiStarGrowthCond (M : ℕ) (B : Finset ℕ) (A : ℕ) : Prop :=
  ∀ D ∈ M.properDivisors \ B, D + 2 * A ≤ PsiStar M B D + 1

/-- **Growth below a threshold `T`** for a batch. -/
def GrowthBelowThreshold (M : ℕ) (B : Finset ℕ) (A T : ℕ) : Prop :=
  ∀ D ∈ M.properDivisors \ B, D < T → D + 2 * A ≤ PsiStar M B D + 1

/-- **Large-range growth** from a threshold `T` onward, for a batch.
Intended instantiation (wave-3 #01 math, not proved here): `D ≥ M / μ₁₆`
i.e. co-divisor `M / D ≤ μ₁₆`; `T` and the growth are explicit hypotheses. -/
def LargeRangeGrowth (M : ℕ) (B : Finset ℕ) (A T : ℕ) : Prop :=
  ∀ D ∈ M.properDivisors \ B, T ≤ D → D + 2 * A ≤ PsiStar M B D + 1

/-- Below-threshold growth + large-range growth give full growth. -/
theorem psiStarGrowthCond_of_below_and_large {M A T : ℕ} {B : Finset ℕ}
    (hbelow : GrowthBelowThreshold M B A T)
    (hlarge : LargeRangeGrowth M B A T) :
    PsiStarGrowthCond M B A := by
  intro D hD
  rcases lt_or_ge D T with h | h
  · exact hbelow D hD h
  · exact hlarge D hD h

/-- **Conditional centre, large-range split.**  Seed + `2A ≤ ∑ B` +
growth below the threshold `T` + `LargeRangeGrowth` at `T` + size bounds
give the centre conclusion.  All arithmetic content beyond ThmR is in the
two explicit growth hypotheses. -/
theorem centre_of_batch_and_growth_large_range {M q A T : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors)
    (hseed : Set.Icc A ((∑ s ∈ B, s) - A) ⊆ Sumset B)
    (hA2 : 2 * A ≤ ∑ s ∈ B, s)
    (hbelow : GrowthBelowThreshold M B A T)
    (hlarge : LargeRangeGrowth M B A T)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q :=
  centre_of_batch_and_growth hB hseed hA2
    (psiStarGrowthCond_of_below_and_large hbelow hlarge) hsize1 hsize2 hE

/-- **Mirror bridge: co-divisor `g`-bound ⟹ `PsiStar`-growth at `D`.**
For `D ∣ M`, `0 < D`, any batch `B`, with tail
`t = ∑_{s∈B, s≥D} s`: the Lemma-3 identity `Slack.mul_gFun_eq`
(`M · g(M/D) = slack(M,D) + d(M) − 24` in `ℚ`) converts the bound
`d(M) + 2A − 1 − t ≤ M · g(M/D)` into `PsiStar`-growth at `D`:
`D + 2A ≤ Ψ*_B(D) + 1`.  (Computation: `PsiStar + 1 = Psi(D) + t + 1
= Psi(D+1) − D + t + 1` and `Psi(D+1) = slack + 2D − 24`.) -/
theorem psiStarGrowth_of_gFun_coDivisor {M D A : ℕ} {B : Finset ℕ}
    (hM : 0 < M) (hD0 : 0 < D) (hDvd : D ∣ M)
    (hbound : ((deficiency M : ℤ) : ℚ) + 2 * (A : ℚ) - 1
        - (((∑ s ∈ B.filter (D ≤ ·), s) : ℕ) : ℚ)
      ≤ (M : ℚ) * gFun M (M / D)) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  have hDmem : D ∈ M.divisors := Nat.mem_divisors.mpr ⟨hDvd, Nat.ne_of_gt hM⟩
  have hPsiLe : Psi M (D + 1) = Psi M D + D := PsiLe_eq hDmem
  have hPsiQ : (Psi M (D + 1) : ℚ) = (Psi M D : ℚ) + (D : ℚ) := by
    exact_mod_cast hPsiLe
  have hmul := mul_gFun_eq hM hD0 hDvd
  have hslackQ : ((slack M D : ℤ) : ℚ)
      = (Psi M (D + 1) : ℚ) - 2 * (D : ℚ) + 24 := by
    unfold slack
    push_cast
    ring
  have hgoalQ : (D : ℚ) + 2 * (A : ℚ)
      ≤ (Psi M D : ℚ) + (((∑ s ∈ B.filter (D ≤ ·), s) : ℕ) : ℚ) + 1 := by
    linarith [hmul, hslackQ, hbound, hPsiQ]
  have hnat : D + 2 * A
      ≤ Psi M D + (∑ s ∈ B.filter (D ≤ ·), s) + 1 := by
    exact_mod_cast hgoalQ
  unfold PsiStar
  omega

/-- **Co-divisor `y ≤ 11` range (integrated `Slack` `g ≥ 0` bound) ⟹
`PsiStar`-growth at `D`**, provided the batch tail is large:
`2A + 23 ≤ t`.  Uses `Slack.star_of_div_le_eleven` (`2D − 24 ≤ Ψ(D+1)`
when `M/D ≤ 11`, `M` odd, `d(M) ≤ 24`) plus `PsiLe_eq`. -/
theorem psiStarGrowth_of_coDivisor_le_eleven {M D A : ℕ} {B : Finset ℕ}
    (hM : 0 < M) (hodd : Odd M) (hD0 : 0 < D) (hDvd : D ∣ M)
    (hy : M / D ≤ 11) (hd : deficiency M ≤ 24)
    (htail : 2 * A + 23 ≤ ∑ s ∈ B.filter (D ≤ ·), s) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  have hstar := star_of_div_le_eleven hM hodd hD0 hDvd hy hd
  have hDmem : D ∈ M.divisors := Nat.mem_divisors.mpr ⟨hDvd, Nat.ne_of_gt hM⟩
  have hPsiLe : Psi M (D + 1) = Psi M D + D := PsiLe_eq hDmem
  unfold PsiStar
  omega

/-- **Large-range growth from the co-divisor bound `M/D ≤ 11`** (with the
tail hypothesis `2A + 23 ≤ t` at every large `D`).  This is the `μ = 11`
instance of the large-range shape; the `μ₁₆` range of wave-3 #01 is an
explicit hypothesis of `centre_of_batch_and_growth_large_range`, not proved
here. -/
theorem largeRangeGrowth_of_coDivisor_le_eleven {M A T : ℕ} {B : Finset ℕ}
    (hM : 0 < M) (hodd : Odd M) (hd : deficiency M ≤ 24)
    (hy : ∀ D ∈ M.properDivisors \ B, T ≤ D → M / D ≤ 11)
    (htail : ∀ D ∈ M.properDivisors \ B, T ≤ D →
      2 * A + 23 ≤ ∑ s ∈ B.filter (D ≤ ·), s) :
    LargeRangeGrowth M B A T := by
  intro D hD hTD
  have hDprop : D ∈ M.properDivisors := (Finset.mem_sdiff.mp hD).1
  have hDdvd : D ∣ M := (Nat.mem_properDivisors.mp hDprop).1
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDdvd hM
  exact psiStarGrowth_of_coDivisor_le_eleven hM hodd hD0 hDdvd
    (hy D hD hTD) hd (htail D hD hTD)

/-- **Large-range growth from a uniform co-divisor `g`-bound.**  If at every
`D ∈ properDivisors \ B` with `T ≤ D` the bound
`d(M) + 2A − 1 − tail_B(D) ≤ M · g(M/D)` holds, then `LargeRangeGrowth` at
`T` holds (via `psiStarGrowth_of_gFun_coDivisor`). -/
theorem largeRangeGrowth_of_gFun {M A T : ℕ} {B : Finset ℕ} (hM : 0 < M)
    (hbound : ∀ D ∈ M.properDivisors \ B, T ≤ D →
      ((deficiency M : ℤ) : ℚ) + 2 * (A : ℚ) - 1
        - (((∑ s ∈ B.filter (D ≤ ·), s) : ℕ) : ℚ)
      ≤ (M : ℚ) * gFun M (M / D)) :
    LargeRangeGrowth M B A T := by
  intro D hD hTD
  have hDprop : D ∈ M.properDivisors := (Finset.mem_sdiff.mp hD).1
  have hDdvd : D ∣ M := (Nat.mem_properDivisors.mp hDprop).1
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDdvd hM
  exact psiStarGrowth_of_gFun_coDivisor hM hD0 hDdvd (hbound D hD hTD)

/-- The candidate divisor batch `B = {d ∣ M : d ≤ X}` (proper divisors
bounded by `X`). -/
def divisorBatchLE (M X : ℕ) : Finset ℕ :=
  M.properDivisors.filter (· ≤ X)

/-- `divisorBatchLE M X ⊆ M.properDivisors`. -/
theorem divisorBatchLE_subset (M X : ℕ) :
    divisorBatchLE M X ⊆ M.properDivisors :=
  Finset.filter_subset _ _

/-- Membership in `divisorBatchLE`. -/
theorem mem_divisorBatchLE {M X d : ℕ} :
    d ∈ divisorBatchLE M X ↔ d ∈ M.properDivisors ∧ d ≤ X := by
  simp [divisorBatchLE]

/-- **Conditional centre for the batch `B = {d ∣ M : d ≤ X}`** (`PsiStar`
form): seed + `2A ≤ ∑ B` + `PsiStar`-growth outside the batch + size bounds
give the centre conclusion.  The growth hypothesis for this batch is the
wave-4 sparse-reformulation input (#01); no primality of batch elements is
used anywhere. -/
theorem centre_of_divisorBatchLE_and_growth {M q A X : ℕ}
    (hseed : Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
      ⊆ Sumset (divisorBatchLE M X))
    (hA2 : 2 * A ≤ ∑ s ∈ divisorBatchLE M X, s)
    (hgrowth : ∀ D ∈ M.properDivisors \ divisorBatchLE M X,
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q :=
  centre_of_divisorBatch_and_growth_psiStar (divisorBatchLE_subset M X)
    hseed hA2 hgrowth hsize1 hsize2 hE

end Erdos470
