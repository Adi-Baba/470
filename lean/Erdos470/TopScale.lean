import Erdos470.BatchCentre
import Erdos470.Esymm

open Finset

namespace Erdos470

/-- **General-`j` products contribute to Ψ** (wave6_04): for a finset `𝒯` of
subsets of prime divisors `S` of `M`, all with product `< D`, the sum of the
products is at most `Psi M D`. This generalises
`pairProdSum_le_Psi_of_primes` (the case `𝒯 = S.powersetCard 2`, previously
the only formalised level; ThmR header: "General `j` is not formalised").
Injectivity of the product map on prime subsets needs no cardinality: if
`∏ T = ∏ U` and `p ∈ T` is prime, then `p ∣ ∏ U`, so `p` equals some member
of `U`. -/
theorem sum_prod_le_Psi {M D : ℕ} {S : Finset ℕ} {𝒯 : Finset (Finset ℕ)} (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (hsub : ∀ T ∈ 𝒯, T ⊆ S)
    (hlt : ∀ T ∈ 𝒯, (∏ p ∈ T, p) < D) :
    (∑ T ∈ 𝒯, ∏ p ∈ T, p) ≤ Psi M D := by
  have hPsiEq : Psi M D = ∑ e ∈ M.divisors.filter (· < D), e := by
    unfold Psi
    rw [← Finset.sum_filter]
  have hImg : 𝒯.image (fun T => ∏ p ∈ T, p) ⊆ M.divisors.filter (· < D) := by
    intro z hz
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hz
    have hTS : T ⊆ S := hsub T hT
    have hdvd : (∏ p ∈ T, p) ∣ M := by
      apply Finset.prod_primes_dvd
      · intro a ha
        exact ((hS a (hTS ha)).1).prime
      · intro a ha
        exact (hS a (hTS ha)).2
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdvd, hM⟩, hlt T hT⟩
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) ↑𝒯 := by
    intro T hT U hU hprod
    simp only [Finset.mem_coe] at hT hU
    dsimp only at hprod
    have hTS : T ⊆ S := hsub T hT
    have hUS : U ⊆ S := hsub U hU
    ext p
    constructor
    · intro hpT
      have hp := hS p (hTS hpT)
      have hpdvd : p ∣ ∏ q ∈ U, q := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hpT
      obtain ⟨q, hqU, hpq⟩ := (hp.1.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hpdvd
      have hq := hS q (hUS hqU)
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hq.1).mp hpq
      exact hpq' ▸ hqU
    · intro hpU
      have hp := hS p (hUS hpU)
      have hpdvd : p ∣ ∏ q ∈ T, q := by
        rw [hprod]
        exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hpU
      obtain ⟨q, hqT, hpq⟩ := (hp.1.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hpdvd
      have hq := hS q (hTS hqT)
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hq.1).mp hpq
      exact hpq' ▸ hqT
  have hsumImg : (∑ z ∈ 𝒯.image (fun T => ∏ p ∈ T, p), z)
      = ∑ T ∈ 𝒯, ∏ p ∈ T, p :=
    Finset.sum_image hinj
  rw [hPsiEq, ← hsumImg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun x _ _ => Nat.zero_le x)

/-- **Chain Lemma step, all `j`**: if every `j`-fold product of support primes
is `< D`, then `E_j(S) ≤ Ψ_M(D)` (the Ψ≥E_j step of the wave4_01 Chain Lemma,
previously formalised only at `j = 2`). -/
theorem E_le_Psi_of_primes {M D j : ℕ} {S : Finset ℕ} (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (hlt : ∀ T ∈ S.powersetCard j, (∏ p ∈ T, p) < D) :
    E S j ≤ Psi M D := by
  unfold E
  exact sum_prod_le_Psi hM hS
    (fun T hT => (Finset.mem_powersetCard.mp hT).1) hlt

/-- **Partial two-level products contribute to Ψ** (bridge step): subfamilies
of `j`-subsets and of `(j+1)`-subsets (e.g. all `j`-products when `P_j^max < D`,
plus those `(j+1)`-products `≤ P_j^max < D`) are disjoint divisor families
below `D`, so their sums add below `Ψ_M(D)`. -/
theorem sum_prod_two_levels_le_Psi {M D j : ℕ} {S : Finset ℕ}
    {𝒯₁ 𝒯₂ : Finset (Finset ℕ)} (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (h1 : 𝒯₁ ⊆ S.powersetCard j) (h2 : 𝒯₂ ⊆ S.powersetCard (j + 1))
    (hlt1 : ∀ T ∈ 𝒯₁, (∏ p ∈ T, p) < D) (hlt2 : ∀ T ∈ 𝒯₂, (∏ p ∈ T, p) < D) :
    (∑ T ∈ 𝒯₁, ∏ p ∈ T, p) + (∑ T ∈ 𝒯₂, ∏ p ∈ T, p) ≤ Psi M D := by
  have hdisj : Disjoint 𝒯₁ 𝒯₂ := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    have c1 := (Finset.mem_powersetCard.mp (h1 hT1)).2
    have c2 := (Finset.mem_powersetCard.mp (h2 hT2)).2
    omega
  have hsub : ∀ T ∈ 𝒯₁ ∪ 𝒯₂, T ⊆ S := by
    intro T hT
    rcases Finset.mem_union.mp hT with hT | hT
    · exact (Finset.mem_powersetCard.mp (h1 hT)).1
    · exact (Finset.mem_powersetCard.mp (h2 hT)).1
  have hlt : ∀ T ∈ 𝒯₁ ∪ 𝒯₂, (∏ p ∈ T, p) < D := by
    intro T hT
    rcases Finset.mem_union.mp hT with hT | hT
    · exact hlt1 T hT
    · exact hlt2 T hT
  have h := sum_prod_le_Psi hM hS hsub hlt (𝒯 := 𝒯₁ ∪ 𝒯₂)
  rwa [Finset.sum_union hdisj] at h

/-- **Ψ\*-growth from an `E_j` bound** (tail dropped): if all `j`-products are
below `D` and `D + 2A ≤ E_j(S) + 1`, then Ψ\*-growth holds at `D` for any
batch. This is the exact step at which H-chain (`E_j ≥ P_{j+1}^max + 2A − 1`,
with `D ≤ P_{j+1}^max`) is consumed. -/
theorem psiStarGrowth_of_E_bound {M D A j : ℕ} {B S : Finset ℕ} (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (hlt : ∀ T ∈ S.powersetCard j, (∏ p ∈ T, p) < D)
    (hE : D + 2 * A ≤ E S j + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  have h := E_le_Psi_of_primes hM hS hlt
  unfold PsiStar
  omega

/-- **Ψ\*-growth from a two-level (partial-`E`) bound** (bridge step): if the
level-`j` subfamily sum plus the level-`(j+1)` partial sum already exceeds
`D + 2A − 1` and every product in both families is `< D`, then Ψ\*-growth
holds at `D` for any batch. -/
theorem psiStarGrowth_of_two_levels {M D A j : ℕ} {B S : Finset ℕ}
    {𝒯₁ 𝒯₂ : Finset (Finset ℕ)} (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (h1 : 𝒯₁ ⊆ S.powersetCard j) (h2 : 𝒯₂ ⊆ S.powersetCard (j + 1))
    (hlt1 : ∀ T ∈ 𝒯₁, (∏ p ∈ T, p) < D) (hlt2 : ∀ T ∈ 𝒯₂, (∏ p ∈ T, p) < D)
    (hE : D + 2 * A ≤ (∑ T ∈ 𝒯₁, ∏ p ∈ T, p) + (∑ T ∈ 𝒯₂, ∏ p ∈ T, p) + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  have h := sum_prod_two_levels_le_Psi hM hS h1 h2 hlt1 hlt2
  unfold PsiStar
  omega

/-- **Small/top range (MID-top+ step; also the `D ≤ X` fit step)**: if
`D ≤ P` and `P + 2A ≤ (∑ B) + 1`, then Ψ\*-growth holds at `D`. With
`P = P_3^max` the hypothesis `hTop` is MID-top+ (`∑B − 2A + 2 ≥ P_3^max`);
with `P = X` it is the batch-fit condition `∑B ≥ X + 2A − 1` making growth
automatic at every `D ≤ X` (via `sum_batch_le_psiStar`: `Ψ*(D) ≥ ∑B` for
every `D < M`, batch members included). -/
theorem psiStarGrowth_of_le_top {M D A P : ℕ} {B : Finset ℕ}
    (hB : B ⊆ M.properDivisors) (hDM : D < M)
    (hDle : D ≤ P) (hTop : P + 2 * A ≤ (∑ s ∈ B, s) + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 :=
  psiStarGrowth_of_small hB hDM (by omega)

/-- **Three-range assembly** (top / bridge / chain): growth below `P₃` by the
small argument, on `(P₃, P₄]` by the partial-`E` bridge, and above `P₄` by
H-chain at scales `j ≥ 4`, gives full Ψ\*-growth outside the batch. -/
theorem psiStarGrowthCond_of_three_ranges {M A P₃ P₄ : ℕ} {B : Finset ℕ}
    (h1 : ∀ D ∈ M.properDivisors \ B, D ≤ P₃ → D + 2 * A ≤ PsiStar M B D + 1)
    (h2 : ∀ D ∈ M.properDivisors \ B, P₃ < D → D ≤ P₄ →
      D + 2 * A ≤ PsiStar M B D + 1)
    (h3 : ∀ D ∈ M.properDivisors \ B, P₄ < D → D + 2 * A ≤ PsiStar M B D + 1) :
    PsiStarGrowthCond M B A := by
  intro D hD
  by_cases h : D ≤ P₃
  · exact h1 D hD h
  · by_cases h4 : D ≤ P₄
    · exact h2 D hD (by omega) h4
    · exact h3 D hD (by omega)

/-- **Conditional centre from the three top-scale ranges**: H-seed for the
divisor batch `B1(X)`, MID-top+ / bridge / H-chain ranges as the three growth
hypotheses, and the size bounds, give the centre conclusion via
`centre_of_divisorBatchLE_and_growth`. -/
theorem centre_of_topScale_growth {M q A X P₃ P₄ : ℕ}
    (hseed : Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
      ⊆ Sumset (divisorBatchLE M X))
    (hA2 : 2 * A ≤ ∑ s ∈ divisorBatchLE M X, s)
    (h1 : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ P₃ →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (h2 : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, P₃ < D → D ≤ P₄ →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (h3 : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, P₄ < D →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q :=
  centre_of_divisorBatchLE_and_growth hseed hA2
    (psiStarGrowthCond_of_three_ranges h1 h2 h3) hsize1 hsize2 hE

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 5 printed theorems standard-3 only. -/
