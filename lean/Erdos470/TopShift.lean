import Erdos470.TopJ

open Finset

namespace Erdos470

/-- **Level-mass / ΣB1 bound** (wave8_03): if every `J`-fold product of
support primes is `≤ X` and `< M`, then `E_J(S) ≤ Σ B1(X)`. This is the
step converting (H-top_{J+1}) at `X = P_J^max` into a level-`J` mass
hypothesis (instantiation of `P_J^max`, `j(D)` remains abstract). -/
theorem E_le_sum_batch {M X J : ℕ} {S : Finset ℕ} (_hM : M ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M)
    (hle : ∀ T ∈ S.powersetCard J, (∏ p ∈ T, p) ≤ X)
    (hlt : ∀ T ∈ S.powersetCard J, (∏ p ∈ T, p) < M) :
    E S J ≤ ∑ s ∈ divisorBatchLE M X, s := by
  have hImg : (S.powersetCard J).image (fun T => ∏ p ∈ T, p)
      ⊆ divisorBatchLE M X := by
    intro z hz
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hz
    have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
    have hdvd : (∏ p ∈ T, p) ∣ M := by
      apply Finset.prod_primes_dvd
      · intro a ha
        exact ((hS a (hTS ha)).1).prime
      · intro a ha
        exact (hS a (hTS ha)).2
    rw [mem_divisorBatchLE]
    exact ⟨Nat.mem_properDivisors.mpr ⟨hdvd, hlt T hT⟩, hle T hT⟩
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      ↑(S.powersetCard J) := by
    intro T hT U hU hprod
    simp only [Finset.mem_coe] at hT hU
    dsimp only at hprod
    have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
    have hUS : U ⊆ S := (Finset.mem_powersetCard.mp hU).1
    ext p
    constructor
    · intro hpT
      have hp := hS p (hTS hpT)
      have hpdvd : p ∣ ∏ q ∈ U, q := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hpT
      obtain ⟨q, hqU, hpq⟩ :=
        (hp.1.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hpdvd
      have hq := hS q (hUS hqU)
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hq.1).mp hpq
      exact hpq' ▸ hqU
    · intro hpU
      have hp := hS p (hUS hpU)
      have hpdvd : p ∣ ∏ q ∈ T, q := by
        rw [hprod]
        exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hpU
      obtain ⟨q, hqT, hpq⟩ :=
        (hp.1.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hpdvd
      have hq := hS q (hTS hqT)
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hq.1).mp hpq
      exact hpq' ▸ hqT
  have hsumImg : (∑ z ∈ (S.powersetCard J).image (fun T => ∏ p ∈ T, p), z)
      = E S J := by
    unfold E
    rw [Finset.sum_image hinj]
  rw [← hsumImg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun x _ _ => Nat.zero_le x)

/-- **Shift inheritance, `m`-prime form** (wave8_03): adjoining a block
`G` of primes above a core `C` (disjoint) gives
`(∏ G) * E_k(C) ≤ E_{k+|G|}(C ∪ G)` (the `t = |G|` subfamily of Lemma T).
Iterating `E_insert_succ`. -/
theorem E_shift_ge (C : Finset ℕ) : ∀ (G : Finset ℕ), Disjoint C G →
    ∀ k : ℕ, (∏ p ∈ G, p) * E C k ≤ E (C ∪ G) (k + G.card) := by
  intro G
  induction G using Finset.induction with
  | empty =>
    intro _ k
    simp
  | insert H G hH ih =>
    intro hdisj k
    have hdisjG : Disjoint C G := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro x hxC hxG
      exact hdisj hxC (Finset.mem_insert_of_mem hxG)
    have hHC : H ∉ C := by
      intro h
      exact (Finset.disjoint_left.mp hdisj h) (Finset.mem_insert_self H G)
    have hHCG : H ∉ C ∪ G := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hHC, hH⟩
    have hunion : C ∪ insert H G = insert H (C ∪ G) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hcard : (insert H G).card = G.card + 1 := Finset.card_insert_of_notMem hH
    have hsucc := E_insert_succ (S := C ∪ G) (x := H) (n := k + G.card) hHCG
    have hih := ih hdisjG k
    rw [hunion, hcard]
    have hidx : k + (G.card + 1) = (k + G.card) + 1 := by omega
    rw [hidx, hsucc, Finset.prod_insert hH]
    calc (H * ∏ p ∈ G, p) * E C k
        = H * ((∏ p ∈ G, p) * E C k) := by ring
      _ ≤ H * E (C ∪ G) (k + G.card) :=
          Nat.mul_le_mul_left H hih
      _ ≤ E (C ∪ G) (k + G.card + 1) + H * E (C ∪ G) (k + G.card) := by omega

/-- **Single-prime bridge subfamily** (wave8_03, `★` one term): for a
distinguished prime `H ∉ C`, the `H`-times-triples subfamily of the
partial level-4 sum over `insert H C` is bounded by that partial sum.
Pure finset combinatorics (no primality needed). -/
theorem mul_partial3_le_partial4 {H : ℕ} {C : Finset ℕ} (hH : H ∉ C) (Y : ℕ) :
    H * (∑ T ∈ (C.powersetCard 3).filter
        (fun T => (∏ p ∈ insert H T, p) ≤ Y), ∏ p ∈ T, p)
      ≤ ∑ T ∈ ((insert H C).powersetCard 4).filter
          (fun T => (∏ p ∈ T, p) ≤ Y), ∏ p ∈ T, p := by
  set 𝒟 := (C.powersetCard 3).filter (fun T => (∏ p ∈ insert H T, p) ≤ Y) with h𝒟
  have hsub : ∀ T ∈ 𝒟, T ⊆ C := by
    intro T hT
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
  have hHnot : ∀ T ∈ 𝒟, H ∉ T := fun T hT hHT => hH (hsub T hT hHT)
  have hprod : ∀ T ∈ 𝒟, (∏ p ∈ insert H T, p) = H * ∏ p ∈ T, p :=
    fun T hT => Finset.prod_insert (hHnot T hT)
  have hinj : Set.InjOn (fun T : Finset ℕ => insert H T) ↑𝒟 := by
    intro T hT U hU hTU
    simp only [Finset.mem_coe] at hT hU
    ext x
    have hxT : ∀ y : ℕ, y ∈ T ↔ y ∈ insert H T ∧ y ≠ H := by
      intro y
      constructor
      · intro hy
        exact ⟨Finset.mem_insert_of_mem hy, fun hyH => (hHnot T hT) (hyH ▸ hy)⟩
      · rintro ⟨hy, hyH⟩
        rcases Finset.mem_insert.mp hy with h | h
        · exact absurd h hyH
        · exact h
    have hxU : ∀ y : ℕ, y ∈ U ↔ y ∈ insert H U ∧ y ≠ H := by
      intro y
      constructor
      · intro hy
        exact ⟨Finset.mem_insert_of_mem hy, fun hyH => (hHnot U hU) (hyH ▸ hy)⟩
      · rintro ⟨hy, hyH⟩
        rcases Finset.mem_insert.mp hy with h | h
        · exact absurd h hyH
        · exact h
    have hTU' : insert H T = insert H U := hTU
    rw [hxT x, hxU x, hTU']
  have hImg : 𝒟.image (fun T => insert H T)
      ⊆ ((insert H C).powersetCard 4).filter (fun T => (∏ p ∈ T, p) ≤ Y) := by
    intro z hz
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact h ▸ Finset.mem_insert_self H C
        · exact Finset.mem_insert_of_mem (hsub T hT h)
      · rw [Finset.card_insert_of_notMem (hHnot T hT),
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]
    · exact (Finset.mem_filter.mp hT).2
  have hsumEq : (∑ z ∈ 𝒟.image (fun T => insert H T), ∏ p ∈ z, p)
      = ∑ T ∈ 𝒟, ∏ p ∈ insert H T, p := Finset.sum_image hinj
  have hle : (∑ z ∈ 𝒟.image (fun T => insert H T), ∏ p ∈ z, p)
      ≤ ∑ T ∈ ((insert H C).powersetCard 4).filter
          (fun T => (∏ p ∈ T, p) ≤ Y), ∏ p ∈ T, p :=
    Finset.sum_le_sum_of_subset_of_nonneg hImg (fun x _ _ => Nat.zero_le _)
  rw [hsumEq] at hle
  rw [Finset.mul_sum]
  refine le_trans ?_ hle
  apply Finset.sum_le_sum
  intro T hT
  rw [hprod T hT]

/-- **Bridge3 growth from the distinguished-prime subfamily**
(wave8_03): `psiStarGrowth_of_bridge_J` at `J = 3` with the filtered
partial level-4 sum bounded below by `H * (partial level-3 sum over C)`.
Hypothesis form is exactly wave7's deficit bound with the partial-4 sum
replaced by this single-`H` subfamily (the `Hcore3`-gen sufficient form). -/
theorem psiStarGrowth_of_bridge3_single {M D A PJ H : ℕ} {B C : Finset ℕ}
    (hM : M ≠ 0) (hH : H ∉ C)
    (hS : ∀ p ∈ insert H C, p.Prime ∧ p ∣ M)
    (hJlt : ∀ T ∈ (insert H C).powersetCard 3, (∏ p ∈ T, p) < D)
    (hPJ : PJ < D)
    (hE : D + 2 * A ≤ E (insert H C) 3
      + H * (∑ T ∈ (C.powersetCard 3).filter
          (fun T => (∏ p ∈ insert H T, p) ≤ PJ), ∏ p ∈ T, p) + 1) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  refine psiStarGrowth_of_bridge_J hM hS hJlt hPJ ?_
  have hle := mul_partial3_le_partial4 (C := C) hH PJ
  show D + 2 * A ≤ E (insert H C) 3
    + (∑ T ∈ ((insert H C).powersetCard 4).filter
        (fun T => (∏ p ∈ T, p) ≤ PJ), ∏ p ∈ T, p) + 1
  omega

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 4 printed theorems standard-3 only. -/
