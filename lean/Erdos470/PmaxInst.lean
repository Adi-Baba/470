import Erdos470.AdaptiveTop

open Finset

namespace Erdos470

/-- **Top-`j` product `P_j^max(S)`** (wave10_03): the maximum, over all
`j`-subsets `T ⊆ S`, of `∏ p ∈ T, p`; `0` if there is no `j`-subset
(`j > |S|`).  This is the `P_j^max` of wave8_03/wave9_02 §0 left
unformalised there ("`P_j^max`/`j(D)` are not formalised", wave9_02 §6):
for a sorted support `p₁ < … < p_ω` it is the product of the `j` largest
support primes.  Working with the powersetCard-maximum form makes the
instantiation lemmas (`prod_le_Pmax`, `Pmax_le_of_forall`,
`Pmax_shift_ge`) definitional, at the cost of leaving the sorted-list
top formula `P_{m+k}^max(C∪G) = (∏G)·P_k^max(C)` (for `∀ g∈G, c∈C, c<g`)
as an explicit hypothesis/proved-lower-bound below. -/
def Pmax (S : Finset ℕ) (j : ℕ) : ℕ :=
  if h : ((S.powersetCard j).image (fun T => ∏ p ∈ T, p)).Nonempty then
    ((S.powersetCard j).image (fun T => ∏ p ∈ T, p)).max' h
  else 0

/-- Every `j`-subset product is `≤ Pmax S j` (the `≤ P_J^max` step). -/
theorem prod_le_Pmax {S : Finset ℕ} {j : ℕ} {T : Finset ℕ}
    (hT : T ∈ S.powersetCard j) : (∏ p ∈ T, p) ≤ Pmax S j := by
  have hmem : (∏ p ∈ T, p) ∈ (S.powersetCard j).image (fun T => ∏ p ∈ T, p) :=
    Finset.mem_image.mpr ⟨T, hT, rfl⟩
  have hne : ((S.powersetCard j).image (fun T => ∏ p ∈ T, p)).Nonempty :=
    ⟨∏ p ∈ T, p, hmem⟩
  unfold Pmax
  rw [dif_pos hne]
  exact Finset.le_max' _ _ hmem

/-- Attainment: if a `j`-subset exists, some `j`-subset realises `Pmax`. -/
theorem exists_mem_eq_Pmax {S : Finset ℕ} {j : ℕ}
    (hne : (S.powersetCard j).Nonempty) :
    ∃ T ∈ S.powersetCard j, (∏ p ∈ T, p) = Pmax S j := by
  obtain ⟨T₀, hT₀⟩ := hne
  have hmem : (∏ p ∈ T₀, p) ∈ (S.powersetCard j).image (fun T => ∏ p ∈ T, p) :=
    Finset.mem_image.mpr ⟨T₀, hT₀, rfl⟩
  have hne' : ((S.powersetCard j).image (fun T => ∏ p ∈ T, p)).Nonempty :=
    ⟨∏ p ∈ T₀, p, hmem⟩
  have hmaxmem := Finset.max'_mem ((S.powersetCard j).image (fun T => ∏ p ∈ T, p)) hne'
  obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp hmaxmem
  refine ⟨T, hT, ?_⟩
  unfold Pmax
  rw [dif_pos hne']
  exact hTeq

/-- `Pmax S j ≤ X` from the per-subset bound (the `X = P_J^max` step,
reversed): this is exactly the `hle` hypothesis of `E_le_sum_batch` /
`sum_batch_ge_shift` in `Pmax` form. -/
theorem Pmax_le_of_forall {S : Finset ℕ} {j X : ℕ}
    (h : ∀ T ∈ S.powersetCard j, (∏ p ∈ T, p) ≤ X) : Pmax S j ≤ X := by
  rcases eq_empty_or_nonempty (S.powersetCard j) with hempty | hne
  · unfold Pmax
    rw [dif_neg]
    · exact Nat.zero_le X
    · intro hne'
      obtain ⟨y, hy⟩ := hne'
      obtain ⟨T, hT, -⟩ := Finset.mem_image.mp hy
      rw [hempty] at hT
      exact absurd hT (Finset.notMem_empty T)
  · obtain ⟨T, hT, hTeq⟩ := exists_mem_eq_Pmax hne
    rw [← hTeq]
    exact h T hT

/-- Per-subset `< D` from `Pmax S j < D` (the `hlt` hypothesis of
`psiStarGrowth_of_E_bound` / `psiStarGrowth_of_shift` in `Pmax` form). -/
theorem prod_lt_of_Pmax_lt {S : Finset ℕ} {j D : ℕ}
    (h : Pmax S j < D) : ∀ T ∈ S.powersetCard j, (∏ p ∈ T, p) < D :=
  fun T hT => lt_of_le_of_lt (prod_le_Pmax hT) h

/-- Per-subset `≤ X` from `Pmax S j ≤ X`. -/
theorem prod_le_of_Pmax_le {S : Finset ℕ} {j X : ℕ}
    (h : Pmax S j ≤ X) : ∀ T ∈ S.powersetCard j, (∏ p ∈ T, p) ≤ X :=
  fun T hT => le_trans (prod_le_Pmax hT) h

/-- `Pmax` form of the "all `j`-products `< D`" hypothesis: for `0 < D`,
`Pmax S j < D ↔ ∀ T ∈ S.powersetCard j, ∏ T < D`. -/
theorem Pmax_lt_iff {S : Finset ℕ} {j D : ℕ} (hD : 0 < D) :
    Pmax S j < D ↔ ∀ T ∈ S.powersetCard j, (∏ p ∈ T, p) < D := by
  constructor
  · exact prod_lt_of_Pmax_lt
  · intro h
    rcases eq_empty_or_nonempty (S.powersetCard j) with hempty | hne
    · unfold Pmax
      rw [dif_neg]
      · exact hD
      · intro hne'
        obtain ⟨y, hy⟩ := hne'
        obtain ⟨T, hT, -⟩ := Finset.mem_image.mp hy
        rw [hempty] at hT
        exact absurd hT (Finset.notMem_empty T)
    · obtain ⟨T, hT, hTeq⟩ := exists_mem_eq_Pmax hne
      rw [← hTeq]
      exact h T hT

/-- `Pmax` is monotone in the support finset. -/
theorem Pmax_mono {S S' : Finset ℕ} (hsub : S ⊆ S') (j : ℕ) :
    Pmax S j ≤ Pmax S' j := by
  apply Pmax_le_of_forall
  intro T hT
  apply prod_le_Pmax
  rw [Finset.mem_powersetCard] at hT ⊢
  exact ⟨Finset.Subset.trans hT.1 hsub, hT.2⟩

/-- `Pmax S 0 = 1` (the empty product `P₀^max = 1`). -/
theorem Pmax_zero (S : Finset ℕ) : Pmax S 0 = 1 := by
  apply le_antisymm
  · apply Pmax_le_of_forall
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have : T = ∅ := Finset.card_eq_zero.mp hT.2
    rw [this]
    simp
  · have hmem : (∅ : Finset ℕ) ∈ S.powersetCard 0 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.empty_subset S, Finset.card_empty⟩
    have h := prod_le_Pmax hmem
    simpa using h

/-- **Shift lower bound for `Pmax`** (wave10_03): for disjoint `C G` and
`k ≤ |C|`, `(∏ G) * Pmax C k ≤ Pmax (C ∪ G) (k + |G|)`.  The attaining
`k`-subset of `C` union `G` itself is a `(k+|G|)`-subset of `C∪G`.
This is the `≥` half of the sorted-list top formula
`P_{m+k}^max(S) = (∏G)·P_k^max(C)`; the `≤` half needs `∀ g∈G, c∈C, c<g`
(sorted exchange) and is *not* claimed here — see the module docstring
of `centre_of_propagated_Pmax_J` below, where it enters only through the
explicit hypothesis `htop` in `(∏G)·E C 2` form. -/
theorem Pmax_shift_ge {C G : Finset ℕ} (hdisj : Disjoint C G) {k : ℕ}
    (hk : k ≤ C.card) :
    (∏ p ∈ G, p) * Pmax C k ≤ Pmax (C ∪ G) (k + G.card) := by
  have hne : (C.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  obtain ⟨T, hT, hTeq⟩ := exists_mem_eq_Pmax hne
  have hTsub : T ⊆ C := (Finset.mem_powersetCard.mp hT).1
  have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
  have hdisjTG : Disjoint T G :=
    Finset.disjoint_left.mpr fun x hxT hxG => (Finset.disjoint_left.mp hdisj) (hTsub hxT) hxG
  have hU : T ∪ G ∈ (C ∪ G).powersetCard (k + G.card) := by
    rw [Finset.mem_powersetCard]
    constructor
    · exact Finset.union_subset (Finset.Subset.trans hTsub Finset.subset_union_left)
        Finset.subset_union_right
    · rw [Finset.card_union_of_disjoint hdisjTG, hTcard]
  have hle := prod_le_Pmax hU
  rw [Finset.prod_union hdisjTG] at hle
  calc (∏ p ∈ G, p) * Pmax C k = Pmax C k * ∏ p ∈ G, p := by ring
    _ = (∏ p ∈ T, p) * ∏ p ∈ G, p := by rw [hTeq]
    _ ≤ Pmax (C ∪ G) (k + G.card) := hle

/-- Ψ\*-growth from an `E_j` bound in `Pmax` form: `Pmax S j < D` supplies
the `hlt` hypothesis of `psiStarGrowth_of_E_bound`. -/
theorem growth_of_Pmax_lt {M D A j : ℕ} {B S : Finset ℕ} (hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M) (hlt : Pmax S j < D)
    (hE : D + 2 * A ≤ E S j + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 :=
  psiStarGrowth_of_E_bound hM hS (prod_lt_of_Pmax_lt hlt) hE

/-- Chain step by shift inheritance in `Pmax` form: `Pmax (C∪G) (k+|G|) < D`
supplies the `hlt` hypothesis of `AdaptiveTop.psiStarGrowth_of_shift`. -/
theorem growth_of_shift_Pmax {M D A k : ℕ} {B C G : Finset ℕ}
    (hM : M ≠ 0)
    (hS : ∀ p ∈ C ∪ G, p.Prime ∧ p ∣ M)
    (hdisj : Disjoint C G)
    (hlt : Pmax (C ∪ G) (k + G.card) < D)
    (hE : D + 2 * A ≤ (∏ p ∈ G, p) * E C k + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 :=
  psiStarGrowth_of_shift hM hS hdisj (prod_lt_of_Pmax_lt hlt) hE

/-- Level-mass bound by shift inheritance in `Pmax` form:
`Pmax (C∪G) (k+|G|) ≤ X` supplies the `hle` hypothesis of
`AdaptiveTop.sum_batch_ge_shift` (the H-top_{m+3} level-mass step at
`k = 2`, `X = P_{m+2}^max`, once the sorted top formula identifies
`Pmax (C∪G) (2+|G|)` with `X`). -/
theorem sum_batch_ge_shift_Pmax {M X k : ℕ} {C G : Finset ℕ}
    (hM : M ≠ 0)
    (hS : ∀ p ∈ C ∪ G, p.Prime ∧ p ∣ M)
    (hdisj : Disjoint C G)
    (hX : Pmax (C ∪ G) (k + G.card) ≤ X)
    (hlt : ∀ T ∈ (C ∪ G).powersetCard (k + G.card), (∏ p ∈ T, p) < M) :
    (∏ p ∈ G, p) * E C k ≤ ∑ s ∈ divisorBatchLE M X, s :=
  sum_batch_ge_shift hM hS hdisj (prod_le_of_Pmax_le hX) hlt

/-- **Centre from a propagated seed, `Pmax` instantiation**
(wave10_03): `AdaptiveTop.centre_of_propagated_topScale_J` with its
`hsmall` hypothesis discharged from level mass
`sum_batch_ge_shift_Pmax` at `k = 2` under `Pmax (C∪G) (2+|G|) ≤ X`
(the `X = P_{m+2}^max` hypothesis in `Pmax` form) plus the explicit
top-mass hypothesis `htop : Ptop + 2A ≤ (∏G)·E C 2 + 1` (this is
(H-top_{m+3}) after the sorted top formula
`Ptop = P_{m+3}^max(S) = (∏G)·P_3^max(C)` and core chain at `k=2` are
supplied on paper; the `≤` half of that top formula is not formalised
here), and its `hchain` hypothesis in existential-`k` form
(`k = j(D) − m` on paper, `Pmax (C∪G) (k+|G|) < D` supplying `hlt`).
The seed propagation hypotheses (`hseed0`, `hA20`, `hpsi` on
`(X0, X]`) are passed through unchanged from
`centre_of_propagated_topScale_J` — discharging `hpsi` is Theorem P
Steps B/T (wave9_02 §2), whose remaining inputs are the core
hypotheses analysed in wave10_03 §2–§3. -/
theorem centre_of_propagated_Pmax_J {M q A X0 X Ptop : ℕ} {C G : Finset ℕ}
    (hM : M ≠ 0)
    (hS : ∀ p ∈ C ∪ G, p.Prime ∧ p ∣ M)
    (hdisj : Disjoint C G)
    (hX0X : X0 ≤ X)
    (hseed0 : Set.Icc A ((∑ s ∈ divisorBatchLE M X0, s) - A)
      ⊆ Sumset (divisorBatchLE M X0))
    (hA20 : 2 * A ≤ ∑ s ∈ divisorBatchLE M X0, s)
    (hpsi : ∀ D ∈ divisorBatchLE M X \ divisorBatchLE M X0,
      D + 2 * A ≤ Psi M D + 1)
    (hPmaxX : Pmax (C ∪ G) (2 + G.card) ≤ X)
    (hltM : ∀ T ∈ (C ∪ G).powersetCard (2 + G.card), (∏ p ∈ T, p) < M)
    (htop : Ptop + 2 * A ≤ (∏ p ∈ G, p) * E C 2 + 1)
    (hchain : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, Ptop < D →
      ∃ k, Pmax (C ∪ G) (k + G.card) < D ∧
        D + 2 * A ≤ (∏ p ∈ G, p) * E C k + 1)
    (hsize1 : A ≤ dnat M * q)
    (hsize2 : A ≤ cap M - dnat M * q)
    (hE : dnat M * q ≤ cap M) :
    ∃ A₀ : ℕ, Set.Icc A₀ (cap M - A₀) ⊆ Sumset M.properDivisors ∧
      A₀ ≤ dnat M * q ∧ A₀ ≤ cap M - dnat M * q := by
  have hmass : (∏ p ∈ G, p) * E C 2 ≤ ∑ s ∈ divisorBatchLE M X, s :=
    sum_batch_ge_shift_Pmax hM hS hdisj hPmaxX hltM
  have hsmall : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ Ptop →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1 := by
    intro D hD hDle
    have hDM : D < M := (Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp hD).1).2
    exact psiStarGrowth_of_le_top (divisorBatchLE_subset M X) hDM hDle (by omega)
  have hchain' : ∀ D ∈ M.properDivisors \ divisorBatchLE M X, Ptop < D →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1 := by
    intro D hD hgt
    obtain ⟨k, hklt, hkE⟩ := hchain D hD hgt
    exact growth_of_shift_Pmax hM hS hdisj hklt hkE
  exact centre_of_propagated_topScale_J hX0X hseed0 hA20 hpsi hsmall hchain'
    hsize1 hsize2 hE

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 10 printed theorems standard-3 only. -/
