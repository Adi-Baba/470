/-!
# W13-D arithmetic core (MID_P^mix-B1 counterexample hole assembly)

Companion: wave13_04_midmix.md (Theorem G). Standalone (no imports), compile
with plain `lean wave13_04_midmix.lean` in seconds when load < 3.5.

Proved here (pure integer arithmetic of the hole argument):
1. `w1304_hole_in_centered`: under the gap condition `H + sigma + 1 < 2 * G`
   (equivalently `sigma < 2G - H`), the hole candidate `x = H + sigma + 1`
   lies in every centred interval `[A, W - A]` with `A <= H`, provided
   `W >= sigma + 5 * G + 1` (in the family `W = sigma + sum C >= sigma + t*G`,
   t >= 14, so the hypothesis holds with margin; the stronger constant is
   what omega needs from `H + sigma + 1 < 2G` and `A <= H` alone).
2. `w1304_gap_nonempty_iff`: the open gap `(H + sigma, 2G)` is nonempty
   iff `H + sigma + 1 < 2 * G` (the exact joint condition of the repaired
   Prop: emergence via this route needs `sigma >= 2G - H`).

Not formalised here: the decomposition `B1(H) = Div(U') disjoint C` and the
subset-sum case split `y in Sigma(C), y >= H+1 => y >= 2G` (math proof in
wave13_04_midmix.md Section 1; the abstract "hole in interval => no centred
interval" step is integrated `no_centered_of_gap`, GendHseg.lean, and
`w1102_no_centered_of_gap_general`, wave11_02_residue.lean).
-/

namespace Erdos470

/-- Hole position lies in every centred interval `[A, W-A]` with `A <= H`. -/
theorem w1304_hole_in_centered {A G H sigma W : Nat}
    (hgap : H + sigma + 1 < 2 * G) (hA : A <= H) (hW : sigma + 5 * G + 1 <= W) :
    A <= H + sigma + 1 ∧ (H + sigma + 1) + A <= W := by omega

/-- The gap `(H + sigma, 2G)` is nonempty iff `H + sigma + 1 < 2 * G`. -/
theorem w1304_gap_nonempty_iff {G H sigma : Nat} :
    (exists x : Nat, H + sigma < x ∧ x < 2 * G) <-> H + sigma + 1 < 2 * G := by
  constructor
  · rintro ⟨x, hx1, hx2⟩; omega
  · intro h; exact ⟨H + sigma + 1, by omega, by omega⟩

/-- Repaired-Prop datum form: if `sigma >= 2 * G - H` (in the form
`H + sigma >= 2 * G - 1`... precisely `2 * G <= H + sigma + 1`), the
two-block gap is empty, so the Theorem G hole does not exist. -/
theorem w1304_gap_empty_of_datum {G H sigma : Nat}
    (hdatum : 2 * G <= H + sigma + 1) :
    forall x : Nat, H + sigma < x -> 2 * G <= x := by
  intro x hx; omega

end Erdos470

/- Axiom audit: hole_in_centered, gap_nonempty_iff, gap_empty_of_datum are
   omega proofs; standard axioms only (propext/Classical.choice/Quot.sound
   may be introduced by omega-generated terms — check with #print axioms
   on coordinator compile if load permits). -/
