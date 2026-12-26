import Erdos470.ShiftChain

namespace Erdos470
open Finset

/-- **(GEND) arithmetic core.** If `s = σ(U)`, `d = 2U - s ≥ 1`, the
admissibility lower bound is in the form `d * (p+1) < 4U` (see report:
`I(U) > 2 - 4/(p+1)`), and the σ-gap at the end is `s + 1 < p`, then
`d = 1`, i.e. `U` is odd almost-perfect. Pure integer arithmetic:
from the gap, `p + 1 ≥ 2U - d + 3`; hence `d * (2U - d + 3) < 4U`,
i.e. `2U * (d - 2) < d * (d - 3)`. For `d = 2, 3` this is immediate
(and for `d ≥ 4` it contradicts `d < 2U`, since the product
`(d - 2) * (2U - d) > 0`); `nlinarith` closes all cases at once. -/
theorem gend_d_eq_one_int {U p d s : ℤ} (hU : 0 < U) (hs : 0 < s)
    (hd : s + d = 2 * U) (hd1 : 1 ≤ d) (hbound : d * (p + 1) < 4 * U)
    (hgap : s + 1 < p) : d = 1 := by
  by_contra hne
  have hd2 : 2 ≤ d := by omega
  have hle : 2 * U - d + 3 ≤ p + 1 := by omega
  have h1 : d * (2 * U - d + 3) ≤ d * (p + 1) :=
    mul_le_mul_of_nonneg_left hle (by omega)
  have h2 : d * (2 * U - d + 3) < 4 * U := lt_of_le_of_lt h1 hbound
  have hpos : (0 : ℤ) ≤ (d - 2) * (2 * U - d) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

/-- **Abstract gap ⇒ no centred interval (conditional GEND counterexample core).**
If every subset sum of `B` avoids the open gap `(2U-1, p)` (in the application:
`B = B1(p)` for `M = U * p` with `U` odd almost-perfect, `σ(U) = 2U - 1`, so the
total is `W = 2U - 1 + p` and subset sums come in copies below `2U-1` and at
least `p`), and `p > 2U`, then there is no `A` with `2A ≤ W` and
`[A, W - A] ⊆ Σ(B)`. -/
theorem no_centered_of_gap {B : Finset ℕ} {U p A : ℕ} (hU : 1 ≤ U) (hp : 2 * U < p)
    (hgap : ∀ x : ℕ, 2 * U - 1 < x → x < p → x ∉ Sumset B)
    (h2A : 2 * A ≤ 2 * U - 1 + p) :
    ¬ Set.Icc A (2 * U - 1 + p - A) ⊆ Sumset B := by
  intro hsub
  have hp1 : 1 ≤ p := by omega
  by_cases hA : A ≤ 2 * U - 1
  · have hmem : p - 1 ∈ Sumset B := hsub ⟨by omega, by omega⟩
    exact hgap (p - 1) (by omega) (by omega) hmem
  · by_cases hAp : A < p
    · have hmem : A ∈ Sumset B := hsub ⟨le_refl A, by omega⟩
      exact hgap A (by omega) hAp hmem
    · omega

/-- **Emergence bound from a shift list (Hseg assembly).** Given a pre-interval
`[A0, W0] ⊆ Σ(S)` with `W0 + A0 = ∑ S` (centred pre-interval), a disjoint block
`B`, and a shift list `l` of block subset sums chaining with gaps
`≤ (W0 - A0) + 1`, first shift `s0`, last shift `s1 = ∑ B` (the full block sum),
then the centred interval for `S ∪ B` holds with `Anew = A0 + s0`:
`[Anew, (∑S + ∑B) - Anew] ⊆ Σ(S ∪ B)`. In the Hseg application `s0` is the
smallest `k`-fold block sum used (e.g. the sum of the `k0` smallest cluster
primes), so any bound `s0 ≤ K * G` converts to `Anew ≤ A0 + K * G`. -/
theorem emergence_centered_of_shift_list {S B : Finset ℕ} {A0 W0 s0 s1 : ℕ}
    (hAW : A0 ≤ W0) (hpre : Set.Icc A0 W0 ⊆ Sumset S) (hdisj : Disjoint S B)
    (hpreW : W0 + A0 = ∑ s ∈ S, s)
    (l : List ℕ)
    (hlB : ∀ σ ∈ l, σ ∈ Sumset B)
    (hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (W0 - A0 + 1))
    (hhead : l.head? = some s0) (hlast : l.getLast? = some s1)
    (hs1 : s1 = ∑ s ∈ B, s)
    (h2 : 2 * (A0 + s0) ≤ (∑ s ∈ S, s) + (∑ s ∈ B, s)) :
    Set.Icc (A0 + s0) ((∑ s ∈ S, s) + (∑ s ∈ B, s) - (A0 + s0)) ⊆ Sumset (S ∪ B) := by
  have h := emergence_of_shift_chain hAW hpre hdisj l hlB hchain hhead hlast
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  apply h
  constructor
  · exact hx1
  · omega

/-- **Bound form.** If in addition `s0 ≤ K * G` and `A0 ≤ C0 * G`, the emergence
constant above satisfies `A0 + s0 ≤ (C0 + K) * G`. -/
theorem emergence_A_le_of_shift_bound {S B : Finset ℕ} {A0 W0 s0 s1 C0 K G : ℕ}
    (hAW : A0 ≤ W0) (hpre : Set.Icc A0 W0 ⊆ Sumset S) (hdisj : Disjoint S B)
    (hpreW : W0 + A0 = ∑ s ∈ S, s)
    (l : List ℕ)
    (hlB : ∀ σ ∈ l, σ ∈ Sumset B)
    (hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (W0 - A0 + 1))
    (hhead : l.head? = some s0) (hlast : l.getLast? = some s1)
    (hs1 : s1 = ∑ s ∈ B, s)
    (h2 : 2 * (A0 + s0) ≤ (∑ s ∈ S, s) + (∑ s ∈ B, s))
    (hs0 : s0 ≤ K * G) (hA0 : A0 ≤ C0 * G) :
    ∃ Anew : ℕ, Anew ≤ (C0 + K) * G ∧ 2 * Anew ≤ (∑ s ∈ S, s) + (∑ s ∈ B, s) ∧
      Set.Icc Anew ((∑ s ∈ S, s) + (∑ s ∈ B, s) - Anew) ⊆ Sumset (S ∪ B) := by
  refine ⟨A0 + s0, ?_, h2, ?_⟩
  · calc A0 + s0 ≤ C0 * G + K * G := by omega
      _ = (C0 + K) * G := by ring
  · have h := emergence_centered_of_shift_list hAW hpre hdisj hpreW l hlB hchain
      hhead hlast hs1 h2
    exact h

/-- Subset sums are symmetric: `x ∈ Σ(S)` implies `(∑ S) - x ∈ Σ(S)`
(complement subset). -/
theorem mem_sumset_total_sub {S : Finset ℕ} {x : ℕ} (hx : x ∈ Sumset S) :
    (∑ s ∈ S, s) - x ∈ Sumset S := by
  simp only [Sumset, Set.mem_setOf_eq] at hx ⊢
  obtain ⟨T, hT, hsum⟩ := hx
  refine ⟨S \ T, Finset.sdiff_subset, ?_⟩
  have h := Finset.sum_sdiff (f := fun s : ℕ => s) hT
  omega

/-- Mirror of a pre-interval `[A0, W0] ⊆ Σ(S)` at the total:
`[(∑S) - W0, (∑S) - A0] ⊆ Σ(S)`. -/
theorem interval_mirror_subset {S : Finset ℕ} {A0 W0 : ℕ} (hAW : A0 ≤ W0)
    (hW0 : W0 ≤ ∑ s ∈ S, s) (hpre : Set.Icc A0 W0 ⊆ Sumset S) :
    Set.Icc ((∑ s ∈ S, s) - W0) ((∑ s ∈ S, s) - A0) ⊆ Sumset S := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hmem : (∑ s ∈ S, s) - x ∈ Set.Icc A0 W0 := ⟨by omega, by omega⟩
  have hxS := mem_sumset_total_sub (hpre hmem)
  have hxx : (∑ s ∈ S, s) - ((∑ s ∈ S, s) - x) = x := by omega
  rwa [hxx] at hxS

/-- **Two-interval emergence (Hseg, non-centred pre-interval version).**
Pre-interval `[A0, W0] ⊆ Σ(S)` (not assumed centred), mirror interval from
`interval_mirror_subset`, disjoint block `B`, shift list `l` chaining with
gaps `≤ (W0 - A0) + 1`, first shift `s0`, last shift `s1` with
`s1 + s0 = ∑ B` (e.g. levels `k0 … t-k0` of cluster subset sums, where
`s0` = sum of `k0` smallest and `s1` = sum of `t-k0` largest), and the
overlap condition `(∑S - W0) + s0 ≤ (W0 + s1) + 1` (lower and upper shifted
chains meet). Then the centred interval for `S ∪ B` holds with
`Anew = A0 + s0`. This replaces the centred-pre hypothesis of
`emergence_centered_of_shift_list`: in the wave7 max-ratio family the
pre-set (divisors `< 1009` of `seg[29,79]`) has interval `[88, 603]` of
length `515` but no non-empty centred interval (`W_L = 1591`, centred
length `-1` in wave7 notation), while the mirror interval is
`[988, 1503]`. -/
theorem emergence_centered_two_interval {S B : Finset ℕ} {A0 W0 s0 s1 : ℕ}
    (hAW : A0 ≤ W0) (hW0 : W0 ≤ ∑ s ∈ S, s)
    (hpre : Set.Icc A0 W0 ⊆ Sumset S) (hdisj : Disjoint S B)
    (l : List ℕ)
    (hlB : ∀ σ ∈ l, σ ∈ Sumset B)
    (hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (W0 - A0 + 1))
    (hhead : l.head? = some s0) (hlast : l.getLast? = some s1)
    (hs1eq : s1 + s0 = ∑ s ∈ B, s)
    (hover : ((∑ s ∈ S, s) - W0) + s0 ≤ (W0 + s1) + 1)
    (h2 : 2 * (A0 + s0) ≤ (∑ s ∈ S, s) + (∑ s ∈ B, s)) :
    Set.Icc (A0 + s0) ((∑ s ∈ S, s) + (∑ s ∈ B, s) - (A0 + s0)) ⊆ Sumset (S ∪ B) := by
  have hlen : ((∑ s ∈ S, s) - A0) - ((∑ s ∈ S, s) - W0) = W0 - A0 := by omega
  have hchain' : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (((∑ s ∈ S, s) - A0) - ((∑ s ∈ S, s) - W0) + 1) := by
    intro l₁ l₂ s t hd
    rw [hlen]
    exact hchain l₁ l₂ s t hd
  have hlow := emergence_of_shift_chain hAW hpre hdisj l hlB hchain hhead hlast
  have hpre' := interval_mirror_subset hAW hW0 hpre
  have hup := emergence_of_shift_chain (S := S) (B := B)
    (A0 := (∑ s ∈ S, s) - W0) (W0 := (∑ s ∈ S, s) - A0) (by omega) hpre' hdisj
    l hlB hchain' hhead hlast
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  by_cases hxle : x ≤ W0 + s1
  · exact hlow ⟨hx1, hxle⟩
  · exact hup ⟨by omega, by omega⟩

/-- **Bound form of two-interval emergence.** If `A0 ≤ C0 * G` and
`s0 ≤ K * G`, the emergence constant satisfies `A0 + s0 ≤ (C0 + K) * G`. -/
theorem emergence_A_le_two_interval {S B : Finset ℕ} {A0 W0 s0 s1 C0 K G : ℕ}
    (hAW : A0 ≤ W0) (hW0 : W0 ≤ ∑ s ∈ S, s)
    (hpre : Set.Icc A0 W0 ⊆ Sumset S) (hdisj : Disjoint S B)
    (l : List ℕ)
    (hlB : ∀ σ ∈ l, σ ∈ Sumset B)
    (hchain : ∀ (l₁ l₂ : List ℕ) (s t : ℕ), l = l₁ ++ s :: t :: l₂ →
      t ≤ s + (W0 - A0 + 1))
    (hhead : l.head? = some s0) (hlast : l.getLast? = some s1)
    (hs1eq : s1 + s0 = ∑ s ∈ B, s)
    (hover : ((∑ s ∈ S, s) - W0) + s0 ≤ (W0 + s1) + 1)
    (h2 : 2 * (A0 + s0) ≤ (∑ s ∈ S, s) + (∑ s ∈ B, s))
    (hs0 : s0 ≤ K * G) (hA0 : A0 ≤ C0 * G) :
    ∃ Anew : ℕ, Anew ≤ (C0 + K) * G ∧ 2 * Anew ≤ (∑ s ∈ S, s) + (∑ s ∈ B, s) ∧
      Set.Icc Anew ((∑ s ∈ S, s) + (∑ s ∈ B, s) - Anew) ⊆ Sumset (S ∪ B) := by
  refine ⟨A0 + s0, ?_, h2, ?_⟩
  · calc A0 + s0 ≤ C0 * G + K * G := by omega
      _ = (C0 + K) * G := by ring
  · exact emergence_centered_two_interval hAW hW0 hpre hdisj l hlB hchain
      hhead hlast hs1eq hover h2

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 8 printed theorems standard-3 only. -/
