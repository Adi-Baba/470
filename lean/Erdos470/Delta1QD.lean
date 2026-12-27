import Erdos470.StepCost53e
import Mathlib.Tactic

/-!
# Wave-18-08 (H2 Phase 8, claim C): `w18Delta1QD` proved by the `q`-adic cap

Exact target (`Erdos470/StepCost53e.lean:60-66`): for `βa` resp. `βb`,
`D ∈ (M*q).properDivisors`, `D > 10^8`, residual, `sigma D + 1 = 2*D`,
`(∀ p, Even (D.factorization p))`, `q ∣ D` ⟹ `False`.

Proof (no `I`-window, no caps, no descent needed): `w606Adm` gives
`q.Prime` and `¬ q ∣ M`, hence `(M*q).factorization q = 0 + 1 = 1`.
Since `D ∣ M*q`, `D.factorization q ≤ 1`. But `q ∣ D` gives
`D.factorization q ≥ 1` and square gives it even — impossible.
The `σ(D)=2D+1` / `e ≥ 2` descent route is therefore vacuous here
(and its `+1` sign is the wrong one for the integrated convention
`w8Delta D = 2D - sigma D`, i.e. `Δ=1 ↔ sigma D + 1 = 2*D ↔ σ(D)=2D-1`).

Unused hypotheses: `w606PmaxLE23`, `w8BetaA/B`, `D > 10^8`,
`w8ResidualCase D`, and even the `σ`-equation. Only `hadm`
(prime/`¬q∣M`/`M>0`), `D ∣ M*q`, squareness at `q`, and `q ∣ D` are used.
-/

namespace Erdos470

/-- `(M*q).factorization q = 1` when `q` is prime and `q ∤ M`. -/
theorem w18_delta1_q_factorization_eq_one {M q : ℕ}
    (hq : q.Prime) (hqn : ¬ q ∣ M) (hMne : M ≠ 0) :
    (M * q).factorization q = 1 := by
  rw [Nat.factorization_mul hMne hq.ne_zero]
  simp [Nat.factorization_eq_zero_of_not_dvd hqn, hq.factorization_self]

/-- Generic core: a square divisor `D` of `M*q` cannot be divisible by `q`. -/
theorem w18_delta1_false_of_q_dvd_square {M q D : ℕ}
    (hadm : w606Adm M q) (hDmem : D ∈ (M * q).properDivisors)
    (hDgt : 100000000 < D) (hsq : ∀ p : ℕ, Even (D.factorization p))
    (hqD : q ∣ D) : False := by
  obtain ⟨hq, hqn, -, hM0, -, -, -, -⟩ := hadm
  have hMne : M ≠ 0 := Nat.ne_of_gt hM0
  have hDne : D ≠ 0 := by omega
  have hMqne : M * q ≠ 0 := mul_ne_zero hMne hq.ne_zero
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
  have hqpos : 0 < D.factorization q := hq.factorization_pos_of_dvd hDne hqD
  have hle : D.factorization q ≤ (M * q).factorization q :=
    ((Nat.factorization_le_iff_dvd hDne hMqne).mpr hDdvd) q
  rw [w18_delta1_q_factorization_eq_one hq hqn hMne] at hle
  obtain ⟨k, hk⟩ := hsq q
  omega

/-- `w18Delta1QD` (StepCost53e:60-66), both `βa`/`βb` branches. -/
theorem w18Delta1QD_proved : w18Delta1QD := by
  refine ⟨?_, ?_⟩
  · intro M q hadm _hpmax _hβ D hD hgt _hres _hσ1 hsq hqD
    exact w18_delta1_false_of_q_dvd_square hadm hD hgt hsq hqD
  · intro M q hadm _hpmax _hβ D hD hgt _hres _hσ1 hsq hqD
    exact w18_delta1_false_of_q_dvd_square hadm hD hgt hsq hqD

/-- Downstream: full integrated Δ=1 square exclusion (StepCost53e assembly). -/
theorem w16Delta1SquareExclusion_proved : w16Delta1SquareExclusion :=
  w16Delta1SquareExclusion_of_q w18Delta1QD_proved

end Erdos470
