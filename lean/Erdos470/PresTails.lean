import Erdos470.Pres4
import Mathlib.Tactic

/-!
Scratch (wave9_06, W9-H tiny PRES tails + T7 tails + PRES-t, Lean component).

Algebraic strip lemmas behind the wave9_06 peel solver, over ℤ:
equation form `m * (S * σx) - q * (C * x^a) = r` for a core `(C,S)` times a
strip prime power `x^a` with `σx = σ(x^a)`:

* `strip_alpha_one`: `a = 1` (`σx = x+1`): `x * (q*C - m*S) = m*S - r`.
* `strip_alpha_ge`: `a ≥ 1` with `σx * (x-1) = x^(a+1) - 1`:
  `x^a * (m*S*x - q*C*(x-1)) = m*S + r*(x-1)`.
* `strip_den_pos`: if `q*C ≤ m*S` then the equation forces `r ≥ m*S`
  (positivity: `σx ≥ x^a + 1`), so Den `= q*C - m*S > 0` for solutions
  with `r < m*S`.
* `strip_B1_lt_den`: for `a ≥ 2`, `x ≥ 211`, `0 ≤ r ≤ 11`, the cofactor
  `B1 = q*C - x*Den` satisfies `1 ≤ B1 < Den` (when `B1 > 0`); hence
  `x = ⌊(q*C-1)/Den⌋` is the unique possible strip prime per core tuple.
* `prest_dvd`: PRES-t gcd forcing: a common divisor of `M` and `σ(M)`
  divides `t` (with `d = 2M - σ`, `t = σ - M - d*q`).
* `prest_modEq`: PRES-t mod-`P` congruence: `P ∣ M ⟹ σ*(q+1) ≡ t [ZMOD P]`.

No `sorry`.
-/
namespace Erdos470

/-- α=1 strip identity. -/
theorem strip_alpha_one {m q C S x r : ℤ}
    (h : m * (S * (x + 1)) - q * (C * x) = r) :
    x * (q * C - m * S) = m * S - r := by
  linear_combination -h

/-- α≥1 strip identity. -/
theorem strip_alpha_ge {m q C S x r σx : ℤ} {a : ℕ}
    (h : m * (S * σx) - q * (C * x ^ a) = r)
    (hσ : σx * (x - 1) = x ^ (a + 1) - 1) :
    x ^ a * (m * S * x - q * C * (x - 1)) = m * S + r * (x - 1) := by
  have h2 : (m * (S * σx) - q * (C * x ^ a)) * (x - 1) = r * (x - 1) := by
    rw [h]
  have h3 : m * S * (σx * (x - 1)) - q * C * x ^ a * (x - 1) = r * (x - 1) := by
    linear_combination h2
  rw [hσ] at h3
  have hxa : x ^ (a + 1) = x * x ^ a := by rw [pow_succ]; ring
  rw [hxa] at h3
  linear_combination h3

/-- Positivity: `q*C ≤ m*S` and `σx ≥ x^a + 1` force `r ≥ m*S`. -/
theorem strip_den_pos_of {m q C S x r σx : ℤ} {a : ℕ}
    (h : m * (S * σx) - q * (C * x ^ a) = r)
    (hσx : x ^ a + 1 ≤ σx) (hDen : q * C ≤ m * S)
    (hmS : 0 ≤ m * S) (hxa : (0 : ℤ) ≤ x ^ a) : m * S ≤ r := by
  have h1 : m * S * (x ^ a + 1) ≤ m * S * σx :=
    mul_le_mul_of_nonneg_left hσx hmS
  have h2 : q * C * x ^ a ≤ m * S * x ^ a :=
    mul_le_mul_of_nonneg_right hDen hxa
  nlinarith

/-- `σ(x^a) ≥ x^a + 1` from `σx * (x-1) = x^(a+1) - 1`, `2 ≤ x`, `1 ≤ a`. -/
theorem presT_sigma_prime_pow_ge {x σx : ℤ} {a : ℕ}
    (hσ : σx * (x - 1) = x ^ (a + 1) - 1) (hx : 2 ≤ x) (ha : 1 ≤ a) :
    x ^ a + 1 ≤ σx := by
  have hxa : x ≤ x ^ a := by
    calc x = x ^ 1 := (pow_one x).symm
    _ ≤ x ^ a := pow_le_pow_right₀ (by linarith) ha
  have hx1 : (0 : ℤ) < x - 1 := by linarith
  have key : (x ^ a + 1) * (x - 1) ≤ σx * (x - 1) := by
    rw [hσ]
    have e1 : (x ^ a + 1) * (x - 1) = x ^ (a + 1) - x ^ a + x - 1 := by
      rw [pow_succ]; ring
    rw [e1]
    have : x ^ (a + 1) - x ^ a + x - 1 ≤ x ^ (a + 1) - 1 := by
      have h2 : x ≤ x ^ a := hxa
      linarith [pow_nonneg (show (0 : ℤ) ≤ x by linarith) (a + 1)]
    exact this
  exact le_of_mul_le_mul_right key hx1

/-- α≥2 uniqueness, integer form (no division): from
`x^a * B1 = m*S + r*(x-1)` with `B1 = q*C - x*Den`, `Den = q*C - m*S > 0`,
`a ≥ 2`, `x ≥ 211`, `0 ≤ r ≤ 11`, `B1 > 0`, conclude `B1 < Den`. -/
theorem strip_B1_lt_den_int {q C m S x r B1 Den : ℤ} {a : ℕ}
    (hDenDef : Den = q * C - m * S)
    (hB1Def : B1 = q * C - x * Den)
    (hEq : x ^ a * B1 = m * S + r * (x - 1))
    (hDen : 1 ≤ Den) (hB1 : 1 ≤ B1) (hx : 211 ≤ x)
    (ha : 2 ≤ a) (hr0 : 0 ≤ r) (hr11 : r ≤ 11) :
    B1 < Den := by
  by_contra hcon
  push_neg at hcon  -- Den ≤ B1
  have hx0 : (0 : ℤ) ≤ x := by linarith
  have hxa2 : x ^ 2 ≤ x ^ a := pow_le_pow_right₀ (by linarith) ha
  have hB1nn : (0 : ℤ) ≤ B1 := by linarith
  have step1 : x ^ 2 * B1 ≤ m * S + r * (x - 1) := by
    have := mul_le_mul_of_nonneg_right hxa2 hB1nn
    rw [hEq] at this
    exact this
  -- m*S = B1 + (x-1)*Den
  have hmS : m * S = B1 + (x - 1) * Den := by
    rw [hB1Def, hDenDef]; ring
  rw [hmS] at step1
  -- (x^2-1)*B1 ≤ (x-1)*(Den+r)
  have step2 : (x ^ 2 - 1) * B1 ≤ (x - 1) * (Den + r) := by nlinarith [step1]
  have step3 : (x + 1) * B1 ≤ Den + r := by
    have hpos : (0 : ℤ) < x - 1 := by linarith
    have : (x - 1) * ((x + 1) * B1) ≤ (x - 1) * (Den + r) := by
      nlinarith [step2]
    exact le_of_mul_le_mul_left this hpos
  have step4 : (x + 1) * Den ≤ (x + 1) * B1 :=
    mul_le_mul_of_nonneg_left hcon (by linarith)
  nlinarith [step3, step4, hDen, hx, hr11]

/-- PRES-t gcd forcing. -/
theorem prest_dvd {g M σ d q t : ℤ}
    (hd : d = 2 * M - σ) (ht : t = σ - M - d * q)
    (hgM : g ∣ M) (hgσ : g ∣ σ) : g ∣ t := by
  have hgd : g ∣ d := by
    rw [hd]
    exact dvd_sub (dvd_mul_of_dvd_right hgM 2) hgσ
  rw [ht]
  exact dvd_sub (dvd_sub hgσ hgM) (dvd_mul_of_dvd_left hgd q)

/-- PRES-t mod-P congruence. -/
theorem prest_modEq {P M σ d q t : ℤ}
    (hd : d = 2 * M - σ) (ht : t = σ - M - d * q) (hP : P ∣ M) :
    σ * (q + 1) ≡ t [ZMOD P] := by
  obtain ⟨k, hk⟩ := hP
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k * (2 * q + 1)), ?_⟩
  rw [hk] at ht hd
  linear_combination ht - q * hd

end Erdos470
