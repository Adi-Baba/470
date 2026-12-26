import Erdos470.TopShift

open Finset

namespace Erdos470

/-- **Seed propagation by mass (wave9_02, abstract finsets).** If a seed
interval `[A, ΣB0 − A] ⊆ Σ(B0)` is given and every new element `d ∈ B1 ∖ B0`
satisfies the mass condition `d + 2A ≤ ΣB0 + 1`, then the seed propagates to
`B1` with the same `A`: `[A, ΣB1 − A] ⊆ Σ(B1)`. Fit at `d` in increasing
order is `A + d ≤ (ΣB0 − A) + (adjoined so far) + 1`, which follows from the
mass condition alone (`adjoined ≥ 0`). This is the trivial-mass bootstrap
step: with `B0 = B1(X₀)`, `B1 = B1(Y)`, `Y ≤ ΣB0 − 2A + 1`, it propagates the
seed to any `Y` up to the horizon `ΣB0 − 2A + 1`. -/
theorem seed_propagate_of_mass {A : ℕ} {B0 B1 : Finset ℕ}
    (hsub : B0 ⊆ B1)
    (hseed : Set.Icc A ((∑ s ∈ B0, s) - A) ⊆ Sumset B0)
    (hA2 : 2 * A ≤ ∑ s ∈ B0, s)
    (hmass : ∀ d ∈ B1 \ B0, d + 2 * A ≤ (∑ s ∈ B0, s) + 1) :
    Set.Icc A ((∑ s ∈ B1, s) - A) ⊆ Sumset B1 := by
  have hfit : ∀ (l₁ l₂ : List ℕ) (d : ℕ),
      (B1 \ B0).sort (· ≤ ·) = l₁ ++ d :: l₂ →
      A + d ≤ ((∑ s ∈ B0, s) - A) + l₁.sum + 1 := by
    intro l₁ l₂ d hsplit
    have hdmem : d ∈ (B1 \ B0).sort (· ≤ ·) := by rw [hsplit]; simp
    have hdR : d ∈ B1 \ B0 := (Finset.mem_sort (· ≤ ·)).mp hdmem
    have hd := hmass d hdR
    omega
  have hext := extend_list (S := B0) (K := A) (W := (∑ s ∈ B0, s) - A) hseed
    ((B1 \ B0).sort (· ≤ ·))
    (Finset.sort_nodup _ _)
    (by
      intro d hd
      have hdR : d ∈ B1 \ B0 := (Finset.mem_sort (· ≤ ·)).mp hd
      exact (Finset.mem_sdiff.mp hdR).2)
    hfit
  have hsumR : ((B1 \ B0).sort (· ≤ ·)).sum = ∑ e ∈ B1 \ B0, e := by
    rw [list_sum_eq_sum_toFinset (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hsumB1 : (∑ s ∈ B1, s) = (∑ s ∈ B0, s) + ∑ e ∈ B1 \ B0, e := by
    have h := Finset.sum_sdiff (f := fun x : ℕ => x) hsub
    omega
  have htop : ((∑ s ∈ B0, s) - A) + ((B1 \ B0).sort (· ≤ ·)).sum
      = (∑ s ∈ B1, s) - A := by omega
  rw [htop] at hext
  have hfin : B0 ∪ ((B1 \ B0).sort (· ≤ ·)).toFinset = B1 := by
    rw [Finset.sort_toFinset]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx0 | ⟨hx1, _⟩)
      · exact hsub hx0
      · exact hx1
    · intro hx1
      by_cases hx0 : x ∈ B0
      · exact Or.inl hx0
      · exact Or.inr ⟨hx1, hx0⟩
  rwa [hfin] at hext

/-- **Seed propagation for divisor batches by Ψ-fit (wave9_02).** Seed at
`B1(X0)` propagates to `B1(X)` (`X0 ≤ X`) provided every new divisor
`D ∈ B1(X) ∖ B1(X0)` satisfies the Ψ-fit condition `D + 2A ≤ Psi M D + 1`.
For `D ≤ X` the adjoined-so-far sum over `B1(X) ∖ B1(X0)` equals the sum over
`properDivisors ∖ B1(X0)` below `D` (completeness: `e < D ≤ X` proper gives
`e ∈ B1(X)`), so Ψ-fit is exactly the `extend_list` fit condition via
`fit_iff_psiStar` (with `PsiStar ≥ Psi`). This is the step used beyond
`P₂^max(C)`, where the mass condition `ΣB1(X0) ≥ X + 2A − 1` is unavailable
and fit comes from `Psi M D ≥ E_k(C) + E_{k−1}(C)` (core term, wave9_02 §3). -/
theorem seed_propagate_of_psi_divisorBatch {M A X0 X : ℕ}
    (hX0X : X0 ≤ X)
    (hseed : Set.Icc A ((∑ s ∈ divisorBatchLE M X0, s) - A)
      ⊆ Sumset (divisorBatchLE M X0))
    (hA2 : 2 * A ≤ ∑ s ∈ divisorBatchLE M X0, s)
    (hpsi : ∀ D ∈ divisorBatchLE M X \ divisorBatchLE M X0,
      D + 2 * A ≤ Psi M D + 1) :
    Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
      ⊆ Sumset (divisorBatchLE M X) := by
  have hsub : divisorBatchLE M X0 ⊆ divisorBatchLE M X := by
    intro e he
    rw [mem_divisorBatchLE] at he ⊢
    exact ⟨he.1, le_trans he.2 hX0X⟩
  have hfit : ∀ (l₁ l₂ : List ℕ) (d : ℕ),
      ((divisorBatchLE M X \ divisorBatchLE M X0).sort (· ≤ ·)) = l₁ ++ d :: l₂ →
      A + d ≤ ((∑ s ∈ divisorBatchLE M X0, s) - A) + l₁.sum + 1 := by
    intro l₁ l₂ d hsplit
    have hdmem : d ∈ (divisorBatchLE M X \ divisorBatchLE M X0).sort (· ≤ ·) := by
      rw [hsplit]; simp
    have hdR : d ∈ divisorBatchLE M X \ divisorBatchLE M X0 :=
      (Finset.mem_sort (· ≤ ·)).mp hdmem
    have hdB1 : d ∈ divisorBatchLE M X := (Finset.mem_sdiff.mp hdR).1
    have hdP : d ∈ M.properDivisors :=
      divisorBatchLE_subset M X hdB1
    have hdltM : d < M := (Nat.mem_properDivisors.mp hdP).2
    have hdleX : d ≤ X := (mem_divisorBatchLE.mp hdB1).2
    have hpre : l₁.toFinset
        = (divisorBatchLE M X \ divisorBatchLE M X0).filter (· < d) :=
      toFinset_prefix_sort hsplit
    have hnd1 : l₁.Nodup := by
      have hnd : ((divisorBatchLE M X \ divisorBatchLE M X0).sort (· ≤ ·)).Nodup :=
        Finset.sort_nodup _ _
      rw [hsplit] at hnd
      exact (List.nodup_append.mp hnd).1
    have hl1sum : l₁.sum
        = ∑ e ∈ (divisorBatchLE M X \ divisorBatchLE M X0).filter (· < d), e := by
      rw [list_sum_eq_sum_toFinset hnd1, hpre]
    have hfilterEq : (M.properDivisors \ divisorBatchLE M X0).filter (· < d)
        = (divisorBatchLE M X \ divisorBatchLE M X0).filter (· < d) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨heP, he0⟩, hed⟩
        have heX : e ≤ X := by omega
        exact ⟨⟨mem_divisorBatchLE.mpr ⟨heP, heX⟩, he0⟩, hed⟩
      · rintro ⟨⟨he1, he0⟩, hed⟩
        exact ⟨⟨divisorBatchLE_subset M X he1, he0⟩, hed⟩
    have hgrowth : d + 2 * A ≤ PsiStar M (divisorBatchLE M X0) d + 1 := by
      have h := hpsi d hdR
      unfold PsiStar
      omega
    have hfit0 := (fit_iff_psiStar (divisorBatchLE_subset M X0) hdltM hA2).mpr hgrowth
    rw [hfilterEq, ← hl1sum] at hfit0
    exact hfit0
  have hext := extend_list (S := divisorBatchLE M X0) (K := A)
    (W := (∑ s ∈ divisorBatchLE M X0, s) - A) hseed
    ((divisorBatchLE M X \ divisorBatchLE M X0).sort (· ≤ ·))
    (Finset.sort_nodup _ _)
    (by
      intro d hd
      have hdR : d ∈ divisorBatchLE M X \ divisorBatchLE M X0 :=
        (Finset.mem_sort (· ≤ ·)).mp hd
      exact (Finset.mem_sdiff.mp hdR).2)
    hfit
  have hsumR : ((divisorBatchLE M X \ divisorBatchLE M X0).sort (· ≤ ·)).sum
      = ∑ e ∈ divisorBatchLE M X \ divisorBatchLE M X0, e := by
    rw [list_sum_eq_sum_toFinset (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hsumB1 : (∑ s ∈ divisorBatchLE M X, s)
      = (∑ s ∈ divisorBatchLE M X0, s)
        + ∑ e ∈ divisorBatchLE M X \ divisorBatchLE M X0, e := by
    have h := Finset.sum_sdiff (f := fun x : ℕ => x) hsub
    omega
  have htop : ((∑ s ∈ divisorBatchLE M X0, s) - A)
        + ((divisorBatchLE M X \ divisorBatchLE M X0).sort (· ≤ ·)).sum
      = (∑ s ∈ divisorBatchLE M X, s) - A := by omega
  rw [htop] at hext
  have hfin : divisorBatchLE M X0
        ∪ ((divisorBatchLE M X \ divisorBatchLE M X0).sort (· ≤ ·)).toFinset
      = divisorBatchLE M X := by
    rw [Finset.sort_toFinset]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx0 | ⟨hx1, _⟩)
      · exact hsub hx0
      · exact hx1
    · intro hx1
      by_cases hx0 : x ∈ divisorBatchLE M X0
      · exact Or.inl hx0
      · exact Or.inr ⟨hx1, hx0⟩
  rwa [hfin] at hext

/-- **Mass propagation for divisor batches (wave9_02 corollary).** The
`seed_propagate_of_mass` step specialised to `B1(X0) ⊆ B1(X)`: if
`X ≤ ΣB1(X0) − 2A + 1` (horizon form, via `hmass` from `d ≤ X`) the seed
propagates from `X0` to `X`. In the bootstrap the horizon hypothesis is
`X + 2 * A ≤ ΣB1(X0) + 1`, which implies `hmass` since `d ≤ X`. -/
theorem seed_propagate_of_mass_divisorBatch {M A X0 X : ℕ}
    (hX0X : X0 ≤ X)
    (hseed : Set.Icc A ((∑ s ∈ divisorBatchLE M X0, s) - A)
      ⊆ Sumset (divisorBatchLE M X0))
    (hA2 : 2 * A ≤ ∑ s ∈ divisorBatchLE M X0, s)
    (hmass : ∀ d ∈ divisorBatchLE M X \ divisorBatchLE M X0,
      d + 2 * A ≤ (∑ s ∈ divisorBatchLE M X0, s) + 1) :
    Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
      ⊆ Sumset (divisorBatchLE M X) := by
  have hsub : divisorBatchLE M X0 ⊆ divisorBatchLE M X := by
    intro e he
    rw [mem_divisorBatchLE] at he ⊢
    exact ⟨he.1, le_trans he.2 hX0X⟩
  exact seed_propagate_of_mass hsub hseed hA2 hmass

/-- **Chain step by shift inheritance (wave9_02).** Ψ\*-growth at `D` from
the shifted core level bound `(∏G) * E_k(C)`: if every `(k + |G|)`-product
of `C ∪ G` is `< D` and `D + 2A ≤ (∏G) * E_k(C) + 1`, growth holds.
`E_shift_ge` (TopShift) gives `(∏G) * E_k(C) ≤ E_{k+|G|}(C ∪ G)`, then
`psiStarGrowth_of_E_bound` (TopScale). Instantiation for chain inheritance
at `j ≥ m + 3`: `k = j − m`, `D ≤ P_{j+1}^max(S) = (∏G) * P_{k+1}^max(C)` and
core chain `E_k(C) ≥ P_{k+1}^max(C) + slack_k` with `(Hmass)` give `hE`. -/
theorem psiStarGrowth_of_shift {M D A k : ℕ} {B C G : Finset ℕ}
    (hM : M ≠ 0)
    (hS : ∀ p ∈ C ∪ G, p.Prime ∧ p ∣ M)
    (hdisj : Disjoint C G)
    (hlt : ∀ T ∈ (C ∪ G).powersetCard (k + G.card), (∏ p ∈ T, p) < D)
    (hE : D + 2 * A ≤ (∏ p ∈ G, p) * E C k + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  have hshift := E_shift_ge C G hdisj k
  exact psiStarGrowth_of_E_bound hM hS hlt (by omega)

/-- **Level-mass bound by shift inheritance (wave9_02).** The H-top input
`ΣB1(X) ≥ (∏G) * E_2(C)` at `X = P_{m+2}^max`: `E_le_sum_batch` (TopShift)
gives `E_{2+|G|}(C ∪ G) ≤ ΣB1(X)` when every `(2 + |G|)`-product is `≤ X`
and `< M`; `E_shift_ge` at `k = 2` gives `(∏G) * E_2(C) ≤ E_{2+|G|}(C ∪ G)`.
With core chain `E_2(C) ≥ P_3^max(C) + slack_2` and
`P_{m+3}^max(S) = (∏G) * P_3^max(C)` this is H-top_{m+3} under `(Hmass)`. -/
theorem sum_batch_ge_shift {M X k : ℕ} {C G : Finset ℕ}
    (hM : M ≠ 0)
    (hS : ∀ p ∈ C ∪ G, p.Prime ∧ p ∣ M)
    (hdisj : Disjoint C G)
    (hle : ∀ T ∈ (C ∪ G).powersetCard (k + G.card), (∏ p ∈ T, p) ≤ X)
    (hlt : ∀ T ∈ (C ∪ G).powersetCard (k + G.card), (∏ p ∈ T, p) < M) :
    (∏ p ∈ G, p) * E C k ≤ ∑ s ∈ divisorBatchLE M X, s := by
  refine le_trans (E_shift_ge C G hdisj k) ?_
  exact E_le_sum_batch hM hS hle hlt

/-- **Centre from a propagated seed (wave9_02 assembly).** Seed at `X0`
propagated to `X` by Ψ-fit (`seed_propagate_of_psi_divisorBatch`), plus the
TopJ small/chain growth hypotheses at `X` (`centre_of_topScale_growth_J`
forms, with `Ptop = P_{J+1}^max`) and size bounds, give the centre
conclusion. This discharges exactly the `(H-seed at X)` hypothesis of
`centre_of_topScale_growth_J` from `(H-seed at X0)` + Ψ-fit on
`(X0, X]`. -/
theorem centre_of_propagated_topScale_J {M q A X0 X Ptop : ℕ}
    (hX0X : X0 ≤ X)
    (hseed0 : Set.Icc A ((∑ s ∈ divisorBatchLE M X0, s) - A)
      ⊆ Sumset (divisorBatchLE M X0))
    (hA20 : 2 * A ≤ ∑ s ∈ divisorBatchLE M X0, s)
    (hpsi : ∀ D ∈ divisorBatchLE M X \ divisorBatchLE M X0,
      D + 2 * A ≤ Psi M D + 1)
    (hsmall : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ Ptop →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (hchain : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, Ptop < D →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q := by
  have hseed := seed_propagate_of_psi_divisorBatch hX0X hseed0 hA20 hpsi
  have hsub : divisorBatchLE M X0 ⊆ divisorBatchLE M X := by
    intro e he
    rw [mem_divisorBatchLE] at he ⊢
    exact ⟨he.1, le_trans he.2 hX0X⟩
  have hA2 : 2 * A ≤ ∑ s ∈ divisorBatchLE M X, s := by
    refine le_trans hA20 ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le x)
  exact centre_of_topScale_growth_J hseed hA2 hsmall hchain hsize1 hsize2 hE

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 6 printed theorems standard-3 only. -/
