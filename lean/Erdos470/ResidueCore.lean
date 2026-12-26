/-!
# W12-B arithmetic cores (residue-skewed segment emergence)

Standalone (no imports), to compile with plain `lean wave12_02_residue.lean`
in seconds. Companion: wave12_02_residue.md.

Proved here (the parts of Theorems D/E that are pure integer arithmetic):
1. `w1202_hole_near_top3`: for `2 ≤ M6` some `x ∈ [M6-2, M6]` has `x % 3 = 2`
   (the forbidden residues for 6-sums in the `a=1, ℓ=3` case are `{0,1}`:
   `6a`, `6a+1`). This is the hole position of Theorem D(i) near `M6`.
2. `w1202_hole_in_centered`: under the range-disjointness hypotheses
   `5H+1 < 6G`, `6H+1 < 7G`, a hole `x ∈ [6G, 6H]` lies in `[A, W-A]` for
   every `A ≤ H` provided `14G ≤ W` (Theorem D(i) conclusion assembly).
3. `w1202_datum_of_L0`: `Δ* ≤ G` and `G ≤ L0+1` give `Δ* ≤ L0+1`, the datum
   reduction of Theorem E (Δ*≤G itself is Lemma U + wave11 bound (i),
   math-level in wave11_02_residue.md §1; the level-gap bound `m_{k+1}-M_k ≤ c₁`
   is not formalised here).

Not formalised here: the subset-sum cardinality case split (`j=6`) in
Theorem D(i) and Lemma U itself (integrated: `exists_kSum_Ioc`,
KsumHpre.lean:86, via `exists_succ_swap`, KsumStep.lean). The abstract
one-line step "hole in interval ⇒ no centred interval" is
`w1102_no_centered_of_gap` (wave11_02_residue.lean, uncompiled there).
-/

namespace Erdos470

/-- Hole position near the top of the 6-sum range, ℓ=3, a=1 case. -/
theorem w1202_hole_near_top3 {M6 : Nat} (hM : 2 ≤ M6) :
    ∃ x : Nat, x ≤ M6 ∧ M6 ≤ x + 2 ∧ x % 3 = 2 :=
  ⟨M6 - (M6 + 1) % 3, by omega⟩

/-- Theorem D(i) assembly: a hole in the 6-range lies in every centred
interval `[A, W-A]` with `A ≤ H`, under range disjointness. -/
theorem w1202_hole_in_centered {A G H W x : Nat}
    (_h5 : 5 * H + 1 < 6 * G) (h7 : 6 * H + 1 < 7 * G)
    (hx1 : 6 * G ≤ x) (hx2 : x ≤ 6 * H) (hA : A ≤ H) (hW : 14 * G ≤ W) :
    A ≤ x ∧ x + A ≤ W := by omega

/-- Theorem E datum reduction: `Δ* ≤ G ≤ L0+1` gives the shift-chain datum. -/
theorem w1202_datum_of_L0 {Δstar L0 G : Nat} (hΔ : Δstar ≤ G) (hL0 : G ≤ L0 + 1) :
    Δstar ≤ L0 + 1 := by omega

/-- Size route assembly (Theorem E): `A0 ≤ H - G` in the form `A0 + G ≤ H`. -/
theorem w1202_anew_le {A0 G H : Nat} (hsize : A0 + G ≤ H) : A0 + G ≤ H := hsize

end Erdos470

/- Axiom audit (coordinator, pre-transplant): hole_near_top3, datum_of_L0 standard-3 only. -/
