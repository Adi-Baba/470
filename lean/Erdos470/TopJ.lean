import Erdos470.TopScale

open Finset

namespace Erdos470

/-- **General-J bridge step** (wave7_04): Ψ\*-growth at `D` from the
level-`J` full sum `E_J(S)` plus the partial level-`(J+1)` sum over
products `≤ PJ < D`. This is `psiStarGrowth_of_two_levels` with
`𝒯₁ = S.powersetCard J` and `𝒯₂` the filtered partial level; the
level-3 bridge of TopScale is the case `J = 3`, `PJ = P₃^max`. -/
theorem psiStarGrowth_of_bridge_J {M D A J PJ : ℕ} {B S : Finset ℕ}
    (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (hJlt : ∀ T ∈ S.powersetCard J, (∏ p ∈ T, p) < D)
    (hPJ : PJ < D)
    (hE : D + 2 * A ≤ E S J
      + (∑ T ∈ (S.powersetCard (J + 1)).filter (fun T => (∏ p ∈ T, p) ≤ PJ),
          ∏ p ∈ T, p) + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  unfold E at hE
  exact psiStarGrowth_of_two_levels hM hS (Finset.Subset.refl _)
    (Finset.filter_subset _ _)
    hJlt
    (fun T hT => by
      have hle := (Finset.mem_filter.mp hT).2
      omega)
    hE

/-- **Two-range assembly at an arbitrary top cutoff** (wave7_04): growth
below/at `Ptop` (the MID-top+_{J+1} instantiation `Ptop = P_{J+1}^max`,
discharged by `psiStarGrowth_of_le_top`, which already takes an arbitrary
top bound) plus growth above `Ptop` (chain scales `j ≥ J+1`, discharged
per scale by `psiStarGrowth_of_E_bound`) gives full Ψ\*-growth. -/
theorem psiStarGrowthCond_of_top_and_chain {M A Ptop : ℕ} {B : Finset ℕ}
    (h1 : ∀ D ∈ M.properDivisors \ B, D ≤ Ptop →
      D + 2 * A ≤ PsiStar M B D + 1)
    (h2 : ∀ D ∈ M.properDivisors \ B, Ptop < D →
      D + 2 * A ≤ PsiStar M B D + 1) :
    PsiStarGrowthCond M B A := by
  intro D hD
  by_cases h : D ≤ Ptop
  · exact h1 D hD h
  · exact h2 D hD (by omega)

/-- **Conditional centre, J-level pure-small form** (wave7_04): seed for
`B1(X)`, MID-top+_{J+1} range `D ≤ Ptop` (with `Ptop = P_{J+1}^max` and
hypothesis `Ptop + 2A ≤ ∑B + 1` feeding `psiStarGrowth_of_le_top`), chain
range `D > Ptop`, and size bounds give the centre conclusion. Taking
`Ptop = P_{J+1}^max` is exactly Theorem Top_J of wave7_04_midchainJ.md;
the former three-range version is recovered with `P₃ = Ptop = P₄`. -/
theorem centre_of_topScale_growth_J {M q A X Ptop : ℕ}
    (hseed : Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
      ⊆ Sumset (divisorBatchLE M X))
    (hA2 : 2 * A ≤ ∑ s ∈ divisorBatchLE M X, s)
    (hsmall : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ Ptop →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (hchain : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, Ptop < D →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q :=
  centre_of_divisorBatchLE_and_growth hseed hA2
    (psiStarGrowthCond_of_top_and_chain hsmall hchain) hsize1 hsize2 hE

/-- **Bridge range at scale `J`** (wave7_04): on `(PJ, PJ1]` (instantiated
`PJ = P_J^max`, `PJ1 = P_{J+1}^max`), growth follows from the partial-level
bound of `psiStarGrowth_of_bridge_J` whenever every `J`-product is `< D`
(true when `PJ^max < D`) and `E_J + E_{J+1}^{≤PJ} ≥ D + 2A − 1` (true when
the bridge_J inequality `E_J + E_{J+1}^{≤PJ} ≥ P_{J+1}^max + 2A − 1` holds
and `D ≤ PJ1`). -/
theorem psiStarGrowth_of_bridge_range_J {M A J PJ PJ1 : ℕ} {B S : Finset ℕ}
    (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (h : ∀ D ∈ M.properDivisors \ B, PJ < D → D ≤ PJ1 →
      (∀ T ∈ S.powersetCard J, (∏ p ∈ T, p) < D) ∧
      D + 2 * A ≤ E S J
        + (∑ T ∈ (S.powersetCard (J + 1)).filter (fun T => (∏ p ∈ T, p) ≤ PJ),
            ∏ p ∈ T, p) + 1) :
    ∀ D ∈ M.properDivisors \ B, PJ < D → D ≤ PJ1 →
      D + 2 * A ≤ PsiStar M B D + 1 := by
  intro D hD hgt hle
  obtain ⟨hJlt, hE⟩ := h D hD hgt hle
  exact psiStarGrowth_of_bridge_J hM hS hJlt hgt hE

/-- **Conditional centre, J-level bridge form** (wave7_04): MID-top+_J
range `D ≤ PJ`, bridge_J range `(PJ, PJ1]` via
`psiStarGrowth_of_bridge_range_J`, chain range `D > PJ1`, seed and size
bounds. With `J = 3` this is `centre_of_topScale_growth` of TopScale. -/
theorem centre_of_topScale_growth_J_bridge {M q A X J PJ PJ1 : ℕ} {S : Finset ℕ}
    (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (hseed : Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
      ⊆ Sumset (divisorBatchLE M X))
    (hA2 : 2 * A ≤ ∑ s ∈ divisorBatchLE M X, s)
    (hsmall : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ PJ →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (hbridge : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ < D → D ≤ PJ1 →
      (∀ T ∈ S.powersetCard J, (∏ p ∈ T, p) < D) ∧
      D + 2 * A ≤ E S J
        + (∑ T ∈ (S.powersetCard (J + 1)).filter (fun T => (∏ p ∈ T, p) ≤ PJ),
            ∏ p ∈ T, p) + 1)
    (hchain : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ1 < D →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q :=
  centre_of_divisorBatchLE_and_growth hseed hA2
    (psiStarGrowthCond_of_three_ranges hsmall
      (psiStarGrowth_of_bridge_range_J hM hS hbridge) hchain)
    hsize1 hsize2 hE

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 5 printed theorems standard-3 only. -/
