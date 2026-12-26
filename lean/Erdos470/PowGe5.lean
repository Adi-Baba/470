import Erdos470.Final
import Mathlib.Tactic

/-!
# Wave-13 W13-A: generalised band lemma with arbitrary threshold X (scratch)

`w8_bandK` (`Final.lean:180`) is the case X = 47.  Here the batch threshold
47 is replaced by an arbitrary X, under the prefix hypothesis that every
proper divisor `≤ X` lies in the batch `S0`.  Then the remainder elements
in the sorted extension are automatically `> X`, so the slack hypothesis
is only needed at `D > X` (not at every `D > 47`).  This strictly reduces
(R5-batch)/(R5-slack): with X = 276 (say) the D ≤ 276 range is absorbed
into the finite seed interval, and only the full-layer bracket for
D > 276 remains.

Compile (only when 1-min load < 3.5, niced, single file):
  cd Erdos470/lean && nice -n 10 lake env lean /path/to/wave13_01_pow5.lean
Status at writing: NOT compiled (load gate ≥3.5 recorded in wave13_01_pow5.md).
Proof is `w8_bandK` verbatim with 47 ↦ X and the prefix hypothesis used in
the `¬ X < d` branch.  No incomplete proofs / native evaluation tactics.
-/

namespace Erdos470

open Finset

/-- **Generalised K-band with threshold X.**  Batch `S0 ⊆ properDivisors N`,
all elements `≤ X`, every proper divisor `≤ X` in `S0` (prefix-closed),
`2K+46 ≤ ΣS0`, `[K, ΣS0−K] ⊆ Σ(S0)`, and `slack N D ≥ 2K+23` at every
proper `D > X` give `[K, cap N−K] ⊆ Σ(properDivisors N)`. -/
theorem w13_bandKX {N K X : ℕ} {S0 : Finset ℕ} (hN : N ≠ 0)
    (hS0sub : S0 ⊆ N.properDivisors)
    (hS0le : ∀ s ∈ S0, s ≤ X)
    (hS0prefix : ∀ d ∈ N.properDivisors, d ≤ X → d ∈ S0)
    (hW : 2 * K + 46 ≤ ∑ s ∈ S0, s)
    (hbase : Set.Icc K ((∑ s ∈ S0, s) - K) ⊆ Sumset S0)
    (hfitK : ∀ D ∈ N.properDivisors, X < D → (2 * (K : ℤ) + 23 ≤ slack N D)) :
    Set.Icc K (cap N - K) ⊆ Sumset N.properDivisors := by
  have hfit : ∀ (l1 l2 : List ℕ) (d : ℕ),
      (N.properDivisors \ S0).sort (· ≤ ·) = l1 ++ d :: l2 →
      d + 2 * K ≤ (∑ x ∈ S0, x) + l1.sum + 1 := by
    intro l1 l2 d hsplit
    have hdR : d ∈ N.properDivisors \ S0 := by
      have hdmem : d ∈ (N.properDivisors \ S0).sort (· ≤ ·) := by
        rw [hsplit]; simp
      exact (Finset.mem_sort (· ≤ ·)).mp hdmem
    have hdprop : d ∈ N.properDivisors := (Finset.mem_sdiff.mp hdR).1
    have hddvd : d ∣ N := (Nat.mem_properDivisors.mp hdprop).1
    by_cases hdX : X < d
    · have h71 := hfitK d hdprop hdX
      have hiff := (slack_ge_iff_Psi_ge (N := N) (D := d) (K := K) hddvd hN).mp h71
      have hpre := w7_prefix_sum_eq_Psi hN hS0sub hsplit
        (fun s hs => lt_of_le_of_lt (hS0le s hs) hdX)
      omega
    · exfalso
      exact (Finset.mem_sdiff.mp hdR).2 (hS0prefix d hdprop (by omega))
  have hext := coverage_list_of_prefix_fit (S0 := S0) (K := K)
    (W0 := ∑ x ∈ S0, x) hbase
    ((N.properDivisors \ S0).sort (· ≤ ·)) (Finset.sort_nodup _ _)
    (by
      intro d hd
      have hdR : d ∈ N.properDivisors \ S0 :=
        (Finset.mem_sort (· ≤ ·)).mp hd
      exact (Finset.mem_sdiff.mp hdR).2)
    hfit
  have hsumR : ((N.properDivisors \ S0).sort (· ≤ ·)).sum
      = ∑ e ∈ N.properDivisors \ S0, e := by
    rw [list_sum_eq_sum_toFinset (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hcap : cap N = (∑ s ∈ S0, s)
      + ∑ e ∈ N.properDivisors \ S0, e := by
    have h := Finset.sum_sdiff (f := fun x : ℕ => x) hS0sub
    rw [sum_properDivisors] at h
    omega
  have htop : ((∑ s ∈ S0, s) - K)
      + ((N.properDivisors \ S0).sort (· ≤ ·)).sum = cap N - K := by
    omega
  rw [htop] at hext
  have hfin : S0
      ∪ ((N.properDivisors \ S0).sort (· ≤ ·)).toFinset
      = N.properDivisors := by
    rw [Finset.sort_toFinset]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hxB | ⟨hxP, _⟩)
      · exact hS0sub hxB
      · exact hxP
    · intro hxP
      by_cases hxB : x ∈ S0
      · exact Or.inl hxB
      · exact Or.inr ⟨hxP, hxB⟩
  rwa [hfin] at hext

end Erdos470
