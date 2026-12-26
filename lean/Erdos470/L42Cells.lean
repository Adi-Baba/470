import Erdos470.Qprime
import Mathlib.Tactic.LinearCombination

/-!
Wave-5 W5-3 scratch: `a = 2`, `ω(n) = 4` components for q-prime Lemma42_RE.
Imports integrated `Erdos470.Qprime` (which imports `MasterEq`, `BetaA1`).
Contents:
* `omega_four_bracket_pos`: pure-integer positivity of the ω=4 bracket
  `T3 - T2 + T1 - 1` (for `X,Y,Z,W > 1`).
* `deficit_four`: the product inequality `∏(1-δᵢ) ≥ 1 - Σδᵢ` for four
  rationals in `[0,1]` (the deficit step `D* ≤ Σδᵢ` for ω=4).
* `omega_four_a2_identity`: cleared master identity at `a = 2`, ω=4.
-/
namespace Erdos470

/-- **ω=4 bracket positivity (pure algebra).** For integers `X,Y,Z,W > 1`,
`T3 - T2 + T1 - 1 > 0`, where `T3,T2,T1` are the elementary symmetric sums
of `X,Y,Z,W`. Factorisation:
`T3-T2+T1-1 = (X-1)(Y-1)(Z-1) + W·((X-1)(Y-1) + Z(X+Y-1))`. -/
theorem omega_four_bracket_pos {X Y Z W : ℤ}
    (hX : 1 < X) (hY : 1 < Y) (hZ : 1 < Z) (hW : 1 < W) :
    0 < (X * Y * Z + X * Y * W + X * Z * W + Y * Z * W)
      - (X * Y + X * Z + X * W + Y * Z + Y * W + Z * W)
      + (X + Y + Z + W) - 1 := by
  have hfact : (X * Y * Z + X * Y * W + X * Z * W + Y * Z * W)
        - (X * Y + X * Z + X * W + Y * Z + Y * W + Z * W)
        + (X + Y + Z + W) - 1
      = (X - 1) * (Y - 1) * (Z - 1)
        + W * ((X - 1) * (Y - 1) + Z * (X + Y - 1)) := by ring
  rw [hfact]
  have h1 : (0 : ℤ) < (X - 1) * (Y - 1) * (Z - 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h2 : (0 : ℤ) < (X - 1) * (Y - 1) + Z * (X + Y - 1) := by
    have ha : (0 : ℤ) < (X - 1) * (Y - 1) :=
      mul_pos (by linarith) (by linarith)
    have hb : (0 : ℤ) < Z * (X + Y - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have h3 : (0 : ℤ) < W * ((X - 1) * (Y - 1) + Z * (X + Y - 1)) :=
    mul_pos (by linarith) h2
  linarith

/-- **Deficit product inequality, four factors (ℚ).** For
`0 ≤ a,b,c,d ≤ 1`: `(1-a)(1-b)(1-c)(1-d) ≥ 1-(a+b+c+d)`.
(Succession: `(1-a)(1-b) = 1-a-b+ab ≥ 1-a-b`, then multiply by the
nonnegative factor `(1-c)`, etc.) This is the step `D* ≤ Σδᵢ` in the
deficit method at ω=4, where `δᵢ = pᵢ^{-(eᵢ+1)}`. -/
theorem deficit_four {a b c d : ℚ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (_ha1 : a ≤ 1) (_hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1 : d ≤ 1) :
    1 - (a + b + c + d) ≤ (1 - a) * (1 - b) * (1 - c) * (1 - d) := by
  have h2 : 1 - a - b ≤ (1 - a) * (1 - b) := by
    have h : (1 - a) * (1 - b) = 1 - a - b + a * b := by ring
    have hab : (0 : ℚ) ≤ a * b := mul_nonneg ha0 hb0
    linarith
  have h3 : 1 - a - b - c ≤ (1 - a) * (1 - b) * (1 - c) := by
    have hstep : (1 - a - b) * (1 - c) ≤ (1 - a) * (1 - b) * (1 - c) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have hexp : (1 - a - b) * (1 - c) = 1 - a - b - c + (a + b) * c := by ring
    have hnonneg : (0 : ℚ) ≤ (a + b) * c :=
      mul_nonneg (add_nonneg ha0 hb0) hc0
    linarith
  have h4 : 1 - a - b - c - d ≤ (1 - a) * (1 - b) * (1 - c) * (1 - d) := by
    have hstep : (1 - a - b - c) * (1 - d)
        ≤ (1 - a) * (1 - b) * (1 - c) * (1 - d) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    have hexp : (1 - a - b - c) * (1 - d)
        = 1 - a - b - c - d + (a + b + c) * d := by ring
    have hnonneg : (0 : ℚ) ≤ (a + b + c) * d :=
      mul_nonneg (add_nonneg (add_nonneg ha0 hb0) hc0) hd0
    linarith
  have heq : (1 : ℚ) - (a + b + c + d) = 1 - a - b - c - d := by ring
  rw [heq]
  exact h4

/-- **The `a = 2`, `ω(n) = 4` master identity in ℤ.** For distinct primes
`p,q,s,t ≠ 3`, `u=p^e` etc., `X=p*u` etc., and
`P=(p-1)(q-1)(s-1)(t-1)`, a quasi-miss `M = 3^2 * (u*v*w*z)` satisfies
`uvwz * A4 = 13m * (T3 - T2 + T1 - 1) + r*P`,
where `A4 = 13*m*p*q*s*t - 9*(2m-1)*P` and `Tk` are the elementary
symmetric sums of `X,Y,Z,W`. -/
theorem omega_four_a2_identity {p q s t e f g h r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (ht : t.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hs3 : s ≠ 3) (ht3 : t ≠ 3)
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t)
    (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t) (hm : 0 < m)
    (hQM : QuasiMiss (3 ^ 2 * (p ^ e * q ^ f * s ^ g * t ^ h)) r m) :
    ((p : ℤ) ^ e * (q : ℤ) ^ f * (s : ℤ) ^ g * (t : ℤ) ^ h)
        * (13 * (m : ℤ) * (p : ℤ) * (q : ℤ) * (s : ℤ) * (t : ℤ)
          - 9 * (2 * (m : ℤ) - 1)
            * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * ((t : ℤ) - 1)))
      = 13 * (m : ℤ)
          * (((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g)
            + ((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f) * ((t : ℤ) * (t : ℤ) ^ h)
            + ((p : ℤ) * (p : ℤ) ^ e) * ((s : ℤ) * (s : ℤ) ^ g) * ((t : ℤ) * (t : ℤ) ^ h)
            + ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g) * ((t : ℤ) * (t : ℤ) ^ h)
            - (((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f)
              + ((p : ℤ) * (p : ℤ) ^ e) * ((s : ℤ) * (s : ℤ) ^ g)
              + ((p : ℤ) * (p : ℤ) ^ e) * ((t : ℤ) * (t : ℤ) ^ h)
              + ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g)
              + ((q : ℤ) * (q : ℤ) ^ f) * ((t : ℤ) * (t : ℤ) ^ h)
              + ((s : ℤ) * (s : ℤ) ^ g) * ((t : ℤ) * (t : ℤ) ^ h))
            + ((p : ℤ) * (p : ℤ) ^ e + (q : ℤ) * (q : ℤ) ^ f
              + (s : ℤ) * (s : ℤ) ^ g + (t : ℤ) * (t : ℤ) ^ h) - 1)
        + (r : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * ((t : ℤ) - 1)) := by
  have h3p : ¬ ((3 : ℕ) ∣ p) := by
    intro hd
    exact hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm)
  have h3q : ¬ ((3 : ℕ) ∣ q) := by
    intro hd
    exact hq3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm)
  have h3s : ¬ ((3 : ℕ) ∣ s) := by
    intro hd
    exact hs3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp hd).symm)
  have h3t : ¬ ((3 : ℕ) ∣ t) := by
    intro hd
    exact ht3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp hd).symm)
  have h3e : ¬ ((3 : ℕ) ∣ p ^ e * q ^ f * s ^ g * t ^ h) := by
    intro hd
    rcases (Nat.prime_three.dvd_mul.mp hd) with hd | hd
    · rcases (Nat.prime_three.dvd_mul.mp hd) with hd | hd
      · rcases (Nat.prime_three.dvd_mul.mp hd) with hd | hd
        · exact h3p (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
        · exact h3q (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
      · exact h3s (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
    · exact h3t (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
  have hcop9 : Nat.Coprime (3 ^ 2) (p ^ e * q ^ f * s ^ g * t ^ h) :=
    Nat.Coprime.pow_left 2 (coprime_of_prime_not_dvd Nat.prime_three h3e)
  have hcop_pq : Nat.Coprime (p ^ e) (q ^ f) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow e f
  have hcop_ps : Nat.Coprime (p ^ e) (s ^ g) :=
    ((Nat.coprime_primes hp hs).mpr hps).pow e g
  have hcop_pt : Nat.Coprime (p ^ e) (t ^ h) :=
    ((Nat.coprime_primes hp ht).mpr hpt).pow e h
  have hcop_qs : Nat.Coprime (q ^ f) (s ^ g) :=
    ((Nat.coprime_primes hq hs).mpr hqs).pow f g
  have hcop_qt : Nat.Coprime (q ^ f) (t ^ h) :=
    ((Nat.coprime_primes hq ht).mpr hqt).pow f h
  have hcop_st : Nat.Coprime (s ^ g) (t ^ h) :=
    ((Nat.coprime_primes hs ht).mpr hst).pow g h
  have hcop_pq_s : Nat.Coprime (p ^ e * q ^ f) (s ^ g) :=
    Nat.Coprime.mul_left hcop_ps hcop_qs
  have hcop_pqs_t : Nat.Coprime (p ^ e * q ^ f * s ^ g) (t ^ h) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left hcop_pt hcop_qt) hcop_st
  have hsig : sigma (3 ^ 2 * (p ^ e * q ^ f * s ^ g * t ^ h))
      = 13 * (sigma (p ^ e) * sigma (q ^ f) * sigma (s ^ g) * sigma (t ^ h)) := by
    rw [sigma_mul_of_coprime hcop9, sigma_three_pow_two,
      sigma_mul_of_coprime hcop_pqs_t,
      sigma_mul_of_coprime hcop_pq_s,
      sigma_mul_of_coprime hcop_pq]
  obtain ⟨hMne, heq⟩ := hQM
  rw [hsig] at heq
  have heqZ : (m : ℤ) * 13 * (sigma (p ^ e) : ℤ) * (sigma (q ^ f) : ℤ)
        * (sigma (s ^ g) : ℤ) * (sigma (t ^ h) : ℤ)
      = (2 * (m : ℤ) - 1) * ((3 : ℤ) ^ 2
          * ((p : ℤ) ^ e * (q : ℤ) ^ f * (s : ℤ) ^ g * (t : ℤ) ^ h)) + (r : ℤ) := by
    have hc : ((m * (13 * (sigma (p ^ e) * sigma (q ^ f) * sigma (s ^ g) * sigma (t ^ h))) : ℕ) : ℤ)
        = (((2 * m - 1) * (3 ^ 2 * (p ^ e * q ^ f * s ^ g * t ^ h)) + r : ℕ) : ℤ) := by
      exact_mod_cast heq
    have hm2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]; push_cast; ring
    push_cast at hc
    rw [hm2] at hc
    linear_combination hc
  have hgp : ((p : ℤ) - 1) * (sigma (p ^ e) : ℤ) = (p : ℤ) * (p : ℤ) ^ e - 1 := by
    have hh := prime_pow_sigma_mul hp e
    rw [pow_succ] at hh
    linear_combination hh
  have hgq : ((q : ℤ) - 1) * (sigma (q ^ f) : ℤ) = (q : ℤ) * (q : ℤ) ^ f - 1 := by
    have hh := prime_pow_sigma_mul hq f
    rw [pow_succ] at hh
    linear_combination hh
  have hgs : ((s : ℤ) - 1) * (sigma (s ^ g) : ℤ) = (s : ℤ) * (s : ℤ) ^ g - 1 := by
    have hh := prime_pow_sigma_mul hs g
    rw [pow_succ] at hh
    linear_combination hh
  have hgt : ((t : ℤ) - 1) * (sigma (t ^ h) : ℤ) = (t : ℤ) * (t : ℤ) ^ h - 1 := by
    have hh := prime_pow_sigma_mul ht h
    rw [pow_succ] at hh
    linear_combination hh
  have hprod : (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * ((t : ℤ) - 1))
        * ((sigma (p ^ e) : ℤ) * (sigma (q ^ f) : ℤ) * (sigma (s ^ g) : ℤ)
          * (sigma (t ^ h) : ℤ))
      = ((p : ℤ) * (p : ℤ) ^ e - 1) * ((q : ℤ) * (q : ℤ) ^ f - 1)
        * ((s : ℤ) * (s : ℤ) ^ g - 1) * ((t : ℤ) * (t : ℤ) ^ h - 1) := by
    calc (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * ((t : ℤ) - 1))
          * ((sigma (p ^ e) : ℤ) * (sigma (q ^ f) : ℤ) * (sigma (s ^ g) : ℤ)
            * (sigma (t ^ h) : ℤ))
        = (((p : ℤ) - 1) * (sigma (p ^ e) : ℤ))
          * (((q : ℤ) - 1) * (sigma (q ^ f) : ℤ))
          * (((s : ℤ) - 1) * (sigma (s ^ g) : ℤ))
          * (((t : ℤ) - 1) * (sigma (t ^ h) : ℤ)) := by ring
      _ = ((p : ℤ) * (p : ℤ) ^ e - 1) * ((q : ℤ) * (q : ℤ) ^ f - 1)
          * ((s : ℤ) * (s : ℤ) ^ g - 1) * ((t : ℤ) * (t : ℤ) ^ h - 1) := by
        rw [hgp, hgq, hgs, hgt]
  linear_combination (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * ((t : ℤ) - 1)) * heqZ
    - (13 * (m : ℤ)) * hprod

/-- Positivity corollary: `A4 > 0` in ℤ for `e,f,g,h ≥ 1`, `m ≥ 1`
(the right side of `omega_four_a2_identity` is positive: the bracket is
positive by `omega_four_bracket_pos` and `r*P ≥ 0`). -/
theorem omega_four_a2_A4_pos {p q s t e f g h r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (ht : t.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hs3 : s ≠ 3) (ht3 : t ≠ 3)
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t)
    (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    (_he : 0 < e) (_hf : 0 < f) (_hg : 0 < g) (_hh : 0 < h) (hm : 0 < m)
    (hQM : QuasiMiss (3 ^ 2 * (p ^ e * q ^ f * s ^ g * t ^ h)) r m) :
    0 < 13 * (m : ℤ) * (p : ℤ) * (q : ℤ) * (s : ℤ) * (t : ℤ)
      - 9 * (2 * (m : ℤ) - 1)
        * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * ((t : ℤ) - 1)) := by
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hs0 : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs.pos
  have ht0 : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht.pos
  have hX : (1 : ℤ) < (p : ℤ) * (p : ℤ) ^ e := by
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ e := by
      calc (1 : ℤ) = 1 ^ e := by rw [one_pow]
        _ ≤ (p : ℤ) ^ e := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.pos) e
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith only [hp2, h1]
  have hY : (1 : ℤ) < (q : ℤ) * (q : ℤ) ^ f := by
    have h1 : (1 : ℤ) ≤ (q : ℤ) ^ f := by
      calc (1 : ℤ) = 1 ^ f := by rw [one_pow]
        _ ≤ (q : ℤ) ^ f := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq.pos) f
    have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
    nlinarith only [hq2, h1]
  have hZ : (1 : ℤ) < (s : ℤ) * (s : ℤ) ^ g := by
    have h1 : (1 : ℤ) ≤ (s : ℤ) ^ g := by
      calc (1 : ℤ) = 1 ^ g := by rw [one_pow]
        _ ≤ (s : ℤ) ^ g := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hs.pos) g
    have hs2 : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs.two_le
    nlinarith only [hs2, h1]
  have hW : (1 : ℤ) < (t : ℤ) * (t : ℤ) ^ h := by
    have h1 : (1 : ℤ) ≤ (t : ℤ) ^ h := by
      calc (1 : ℤ) = 1 ^ h := by rw [one_pow]
        _ ≤ (t : ℤ) ^ h := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ht.pos) h
    have ht2 : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht.two_le
    nlinarith only [ht2, h1]
  have huvwz : (0 : ℤ) < (p : ℤ) ^ e * (q : ℤ) ^ f * (s : ℤ) ^ g * (t : ℤ) ^ h :=
    mul_pos (mul_pos (mul_pos (pow_pos hp0 e) (pow_pos hq0 f)) (pow_pos hs0 g))
      (pow_pos ht0 h)
  have hP : (0 : ℤ) ≤ (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * ((t : ℤ) - 1)) := by
    have h1 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have h2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
    have h3 : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs.two_le
    have h4 : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht.two_le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h1]) (by linarith only [h2]))
      (by linarith only [h3])) (by linarith only [h4])
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hbracket := omega_four_bracket_pos hX hY hZ hW
  have hRHS : (0 : ℤ) < 13 * (m : ℤ)
        * (((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g)
          + ((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f) * ((t : ℤ) * (t : ℤ) ^ h)
          + ((p : ℤ) * (p : ℤ) ^ e) * ((s : ℤ) * (s : ℤ) ^ g) * ((t : ℤ) * (t : ℤ) ^ h)
          + ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g) * ((t : ℤ) * (t : ℤ) ^ h)
          - (((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f)
            + ((p : ℤ) * (p : ℤ) ^ e) * ((s : ℤ) * (s : ℤ) ^ g)
            + ((p : ℤ) * (p : ℤ) ^ e) * ((t : ℤ) * (t : ℤ) ^ h)
            + ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g)
            + ((q : ℤ) * (q : ℤ) ^ f) * ((t : ℤ) * (t : ℤ) ^ h)
            + ((s : ℤ) * (s : ℤ) ^ g) * ((t : ℤ) * (t : ℤ) ^ h))
          + ((p : ℤ) * (p : ℤ) ^ e + (q : ℤ) * (q : ℤ) ^ f
            + (s : ℤ) * (s : ℤ) ^ g + (t : ℤ) * (t : ℤ) ^ h) - 1)
      + (r : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * ((t : ℤ) - 1)) := by
    have h1 : (0 : ℤ) < 13 * (m : ℤ)
        * (((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g)
          + ((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f) * ((t : ℤ) * (t : ℤ) ^ h)
          + ((p : ℤ) * (p : ℤ) ^ e) * ((s : ℤ) * (s : ℤ) ^ g) * ((t : ℤ) * (t : ℤ) ^ h)
          + ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g) * ((t : ℤ) * (t : ℤ) ^ h)
          - (((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f)
            + ((p : ℤ) * (p : ℤ) ^ e) * ((s : ℤ) * (s : ℤ) ^ g)
            + ((p : ℤ) * (p : ℤ) ^ e) * ((t : ℤ) * (t : ℤ) ^ h)
            + ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g)
            + ((q : ℤ) * (q : ℤ) ^ f) * ((t : ℤ) * (t : ℤ) ^ h)
            + ((s : ℤ) * (s : ℤ) ^ g) * ((t : ℤ) * (t : ℤ) ^ h))
          + ((p : ℤ) * (p : ℤ) ^ e + (q : ℤ) * (q : ℤ) ^ f
            + (s : ℤ) * (s : ℤ) ^ g + (t : ℤ) * (t : ℤ) ^ h) - 1) :=
      mul_pos (mul_pos (by norm_num : (0 : ℤ) < 13) hmpos) hbracket
    have h2 : (0 : ℤ) ≤ (r : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1)
        * ((t : ℤ) - 1)) :=
      mul_nonneg (by exact_mod_cast Nat.zero_le r) hP
    linarith only [h1, h2]
  have hid := omega_four_a2_identity hp hq hs ht hp3 hq3 hs3 ht3
    hpq hps hpt hqs hqt hst hm hQM
  have hA : (0 : ℤ) < ((p : ℤ) ^ e * (q : ℤ) ^ f * (s : ℤ) ^ g * (t : ℤ) ^ h)
      * (13 * (m : ℤ) * (p : ℤ) * (q : ℤ) * (s : ℤ) * (t : ℤ)
        - 9 * (2 * (m : ℤ) - 1)
          * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * ((t : ℤ) - 1))) := by
    rw [hid]
    exact hRHS
  exact (mul_pos_iff_of_pos_left huvwz).mp hA

end Erdos470
