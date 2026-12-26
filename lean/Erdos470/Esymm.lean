import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

namespace Erdos470

/-- Integer elementary symmetric sum `E_j(S) = ∑_{X⊆S, |X|=j} ∏_{p∈X} p`. -/
def E (S : Finset ℕ) (j : ℕ) : ℕ :=
  ∑ X ∈ S.powersetCard j, ∏ p ∈ X, p

theorem E_one (S : Finset ℕ) : E S 1 = ∑ p ∈ S, p := by
  unfold E
  rw [powersetCard_one]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  simp

theorem E_insert_succ {x : ℕ} {S : Finset ℕ} (hx : x ∉ S) (n : ℕ) :
    E (insert x S) (n + 1) = E S (n + 1) + x * E S n := by
  unfold E
  rw [Finset.powersetCard_succ_insert hx n]
  have hdisj : Disjoint (S.powersetCard (n + 1)) ((S.powersetCard n).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro X hX hX2
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX2
    have hsub : insert x Y ⊆ S := (Finset.mem_powersetCard.mp hX).1
    exact hx (hsub (Finset.mem_insert_self x Y))
  rw [Finset.sum_union hdisj]
  congr 1
  have hinj : ∀ a ∈ S.powersetCard n, ∀ b ∈ S.powersetCard n,
      insert x a = insert x b → a = b := by
    intro a ha b hb hab
    have hasub : a ⊆ S := (Finset.mem_powersetCard.mp ha).1
    have hbsub : b ⊆ S := (Finset.mem_powersetCard.mp hb).1
    have hxa : x ∉ a := fun h => hx (hasub h)
    have hxb : x ∉ b := fun h => hx (hbsub h)
    ext y
    by_cases hy : y = x
    · subst hy; simp [hxa, hxb]
    · have ha' : y ∈ insert x a ↔ y ∈ a := by simp [hy]
      have hb' : y ∈ insert x b ↔ y ∈ b := by simp [hy]
      rw [← ha', hab, hb']
  rw [Finset.sum_image hinj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X hX
  have hsub : X ⊆ S := (Finset.mem_powersetCard.mp hX).1
  have hxX : x ∉ X := fun h => hx (hsub h)
  rw [Finset.prod_insert hxX]

/-- Specialisation at `j = 2`: adjoining one prime `H` to a core `S`,
`E_2(insert H S) = E_2(S) + H * ∑ S`. -/
theorem E2_insert {H : ℕ} {S : Finset ℕ} (hH : H ∉ S) :
    E (insert H S) 2 = E S 2 + H * (∑ p ∈ S, p) := by
  have h := E_insert_succ hH 1
  rwa [E_one] at h

/-- Top-scale failure criterion (pure arithmetic from `E2_insert`):
if `∑ S ≤ a*b` and `E_2(S) < H*(a*b - ∑ S)`, then
`E_2(insert H S) < H*a*b`, i.e. the `j=2` chain ratio against
`P^max_3 = H*a*b` (with `a*b` the product of the two largest core primes)
is `< 1`, so thresh-1 `E_2 ≥ P^max_3 + 2A-1` fails for every `A ≥ 1`. -/
theorem E2_insert_lt {H a b : ℕ} {S : Finset ℕ} (hH : H ∉ S)
    (hle : (∑ p ∈ S, p) ≤ a * b)
    (hfail : E S 2 < H * (a * b - ∑ p ∈ S, p)) :
    E (insert H S) 2 < H * (a * b) := by
  rw [E2_insert hH]
  have h2 : H * (a * b - ∑ p ∈ S, p) + H * (∑ p ∈ S, p) = H * (a * b) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  omega

/- Axiom audit (coordinator, pre-transplant): E_insert_succ, E2_insert_lt standard-3 only. -/

end Erdos470
