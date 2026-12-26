import Erdos470.Qprime
import Mathlib.Tactic.LinearCombination

/-!
Wave-3 W3-E2 scratch: q-prime Lemma42_RE, `a = 2` components.
Imports integrated `Erdos470.Qprime` (which imports `MasterEq`, `BetaA1`).
-/
namespace Erdos470

/-- For `a = 2`, `m = 7` is impossible under the q-prime RE hypotheses:
`2m-1 = 13` divides `σ(3^2) = 13`, so the Qprime dichotomy would force
`(m, r, 2m-1) = (4, 7, 7)`, contradicting `m = 7`. -/
theorem a2_m_seven_impossible {n r : ℕ}
    (h : QuasiMiss (3 ^ 2 * n) r 7) (hn : ¬ (3 ∣ n))
    (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) : False := by
  have hq : (2 * 7 - 1).Prime := by decide
  have h3m : ¬ (3 : ℕ) ∣ 7 := by norm_num
  have hdvd : (2 * 7 - 1) ∣ sigma (3 ^ 2) := by
    rw [sigma_three_pow_two]
  obtain ⟨hm4, _, _⟩ :=
    qprime_dvd_sigma_three_imp h hn hq (by norm_num) h3m hr hdvd
  norm_num at hm4

/-- Under primality of `2m-1` with `m ≥ 3`, `m ≡ 7 (mod 13)` forces `m = 7`
(hence, for `a = 2`, is impossible by `a2_m_seven_impossible` whenever the
reciprocal RE hypotheses hold): `13 ∣ 2m-1` and `2m-1` prime give `2m-1 = 13`. -/
theorem qprime_mod13_eq_seven_imp {m : ℕ} (hm : 3 ≤ m)
    (hq : (2 * m - 1).Prime) (hmod : m % 13 = 7) : m = 7 := by
  have hdiv : (13 : ℕ) ∣ (2 * m - 1) := by omega
  have heq : 13 = 2 * m - 1 :=
    (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hq).mp hdiv
  omega

/-- **The `a = 2`, `ω(n) = 3` master identity in ℤ.** For distinct primes
`p, q, s ≠ 3`, `u = p^e`, `v = q^f`, `w = s^g`, a quasi-miss
`M = 3^2 * (u*v*w)` with parameters `r, m` satisfies, with `X = p*u` etc.
(casted to ℤ) and `P = (p-1)(q-1)(s-1)`:
`uvw * A3 = 13m * (XY + XZ + YZ - X - Y - Z + 1) + rP`,
where `A3 = 13m*p*q*s - 9*(2m-1)*P`. This is the cleared-denominator form
of `MasterEq.master_general_int` at `a = 2`, cleared by `P` using
`BetaA1.prime_pow_sigma_mul`. -/
theorem omega_three_a2_identity {p q s e f g r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hs3 : s ≠ 3)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hm : 0 < m)
    (h : QuasiMiss (3 ^ 2 * (p ^ e * q ^ f * s ^ g)) r m) :
    ((p : ℤ) ^ e * (q : ℤ) ^ f * (s : ℤ) ^ g)
        * (13 * (m : ℤ) * (p : ℤ) * (q : ℤ) * (s : ℤ)
          - 9 * (2 * (m : ℤ) - 1)
            * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1)))
      = 13 * (m : ℤ)
          * (((p : ℤ) * (p : ℤ) ^ e) * ((q : ℤ) * (q : ℤ) ^ f)
            + ((p : ℤ) * (p : ℤ) ^ e) * ((s : ℤ) * (s : ℤ) ^ g)
            + ((q : ℤ) * (q : ℤ) ^ f) * ((s : ℤ) * (s : ℤ) ^ g)
            - (p : ℤ) * (p : ℤ) ^ e - (q : ℤ) * (q : ℤ) ^ f
            - (s : ℤ) * (s : ℤ) ^ g + 1)
        + (r : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1)) := by
  have h3p : ¬ ((3 : ℕ) ∣ p) := by
    intro hd
    exact hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm)
  have h3q : ¬ ((3 : ℕ) ∣ q) := by
    intro hd
    exact hq3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm)
  have h3s : ¬ ((3 : ℕ) ∣ s) := by
    intro hd
    exact hs3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp hd).symm)
  have h3e : ¬ ((3 : ℕ) ∣ p ^ e * q ^ f * s ^ g) := by
    intro hd
    rcases (Nat.prime_three.dvd_mul.mp hd) with hd | hd
    · rcases (Nat.prime_three.dvd_mul.mp hd) with hd | hd
      · exact h3p (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
      · exact h3q (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
    · exact h3s (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
  have hcop9 : Nat.Coprime (3 ^ 2) (p ^ e * q ^ f * s ^ g) :=
    Nat.Coprime.pow_left 2 (coprime_of_prime_not_dvd Nat.prime_three h3e)
  have hcop_pq : Nat.Coprime (p ^ e) (q ^ f) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow e f
  have hcop_ps : Nat.Coprime (p ^ e) (s ^ g) :=
    ((Nat.coprime_primes hp hs).mpr hps).pow e g
  have hcop_qs : Nat.Coprime (q ^ f) (s ^ g) :=
    ((Nat.coprime_primes hq hs).mpr hqs).pow f g
  have hcop_pq_s : Nat.Coprime (p ^ e * q ^ f) (s ^ g) :=
    Nat.Coprime.mul_left hcop_ps hcop_qs
  have hsig : sigma (3 ^ 2 * (p ^ e * q ^ f * s ^ g))
      = 13 * (sigma (p ^ e) * sigma (q ^ f) * sigma (s ^ g)) := by
    rw [sigma_mul_of_coprime hcop9, sigma_three_pow_two,
      sigma_mul_of_coprime hcop_pq_s,
      sigma_mul_of_coprime hcop_pq]
  obtain ⟨hMne, heq⟩ := h
  rw [hsig] at heq
  have heqZ : (m : ℤ) * 13 * (sigma (p ^ e) : ℤ) * (sigma (q ^ f) : ℤ)
        * (sigma (s ^ g) : ℤ)
      = (2 * (m : ℤ) - 1) * ((3 : ℤ) ^ 2
          * ((p : ℤ) ^ e * (q : ℤ) ^ f * (s : ℤ) ^ g)) + (r : ℤ) := by
    have hc : ((m * (13 * (sigma (p ^ e) * sigma (q ^ f) * sigma (s ^ g))) : ℕ) : ℤ)
        = (((2 * m - 1) * (3 ^ 2 * (p ^ e * q ^ f * s ^ g)) + r : ℕ) : ℤ) := by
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
  have hprod : (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1))
        * ((sigma (p ^ e) : ℤ) * (sigma (q ^ f) : ℤ) * (sigma (s ^ g) : ℤ))
      = ((p : ℤ) * (p : ℤ) ^ e - 1) * ((q : ℤ) * (q : ℤ) ^ f - 1)
        * ((s : ℤ) * (s : ℤ) ^ g - 1) := by
    calc (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1))
          * ((sigma (p ^ e) : ℤ) * (sigma (q ^ f) : ℤ) * (sigma (s ^ g) : ℤ))
        = (((p : ℤ) - 1) * (sigma (p ^ e) : ℤ))
          * (((q : ℤ) - 1) * (sigma (q ^ f) : ℤ))
          * (((s : ℤ) - 1) * (sigma (s ^ g) : ℤ)) := by ring
      _ = ((p : ℤ) * (p : ℤ) ^ e - 1) * ((q : ℤ) * (q : ℤ) ^ f - 1)
          * ((s : ℤ) * (s : ℤ) ^ g - 1) := by rw [hgp, hgq, hgs]
  linear_combination (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1)) * heqZ
    - (13 * (m : ℤ)) * hprod

/-- Positivity corollary: `A3 > 0` in ℤ for `e, f, g ≥ 1`, `m ≥ 1`
(the right side of `omega_three_a2_identity` is positive, since with
`X,Y,Z > 1`: `XY+XZ+YZ-X-Y-Z+1 = (X-1)(Y-1) + Z(X+Y-1) > 0`). -/
theorem omega_three_a2_A3_pos {p q s e f g r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hs3 : s ≠ 3)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s)
    (_he : 0 < e) (_hf : 0 < f) (_hg : 0 < g) (hm : 0 < m)
    (h : QuasiMiss (3 ^ 2 * (p ^ e * q ^ f * s ^ g)) r m) :
    0 < 13 * (m : ℤ) * (p : ℤ) * (q : ℤ) * (s : ℤ)
      - 9 * (2 * (m : ℤ) - 1)
        * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1)) := by
  have hid := omega_three_a2_identity hp hq hs hp3 hq3 hs3 hpq hps hqs hm h
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hs0 : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs.pos
  have hX : (1 : ℤ) < (p : ℤ) * (p : ℤ) ^ e := by
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ e := by
      calc (1 : ℤ) = 1 ^ e := by rw [one_pow]
        _ ≤ (p : ℤ) ^ e := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.pos) e
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith [hp2, h1]
  have hY : (1 : ℤ) < (q : ℤ) * (q : ℤ) ^ f := by
    have h1 : (1 : ℤ) ≤ (q : ℤ) ^ f := by
      calc (1 : ℤ) = 1 ^ f := by rw [one_pow]
        _ ≤ (q : ℤ) ^ f := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq.pos) f
    have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
    nlinarith [hq2, h1]
  have hZ : (1 : ℤ) < (s : ℤ) * (s : ℤ) ^ g := by
    have h1 : (1 : ℤ) ≤ (s : ℤ) ^ g := by
      calc (1 : ℤ) = 1 ^ g := by rw [one_pow]
        _ ≤ (s : ℤ) ^ g := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hs.pos) g
    have hs2 : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs.two_le
    nlinarith [hs2, h1]
  have huvw : (0 : ℤ) < (p : ℤ) ^ e * (q : ℤ) ^ f * (s : ℤ) ^ g :=
    mul_pos (mul_pos (pow_pos hp0 e) (pow_pos hq0 f)) (pow_pos hs0 g)
  have hP : (0 : ℤ) ≤ (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1)) := by
    have h1 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have h2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
    have h3 : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs.two_le
    have ha : (0 : ℤ) ≤ (p : ℤ) - 1 := by linarith
    have hb : (0 : ℤ) ≤ (q : ℤ) - 1 := by linarith
    have hc : (0 : ℤ) ≤ (s : ℤ) - 1 := by linarith
    exact mul_nonneg (mul_nonneg ha hb) hc
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  set X : ℤ := (p : ℤ) * (p : ℤ) ^ e with hXdef
  set Y : ℤ := (q : ℤ) * (q : ℤ) ^ f with hYdef
  set Z : ℤ := (s : ℤ) * (s : ℤ) ^ g with hZdef
  have hpair : (0 : ℤ) < X * Y + X * Z + Y * Z - X - Y - Z + 1 := by
    have hfact : X * Y + X * Z + Y * Z - X - Y - Z + 1
        = (X - 1) * (Y - 1) + Z * (X + Y - 1) := by ring
    rw [hfact]
    have h1 : (0 : ℤ) < (X - 1) * (Y - 1) :=
      mul_pos (by linarith [hX]) (by linarith [hY])
    have h2 : (0 : ℤ) < Z * (X + Y - 1) :=
      mul_pos (by linarith [hZ]) (by linarith [hX, hY])
    linarith
  have hRHS : (0 : ℤ) < 13 * (m : ℤ) * (X * Y + X * Z + Y * Z - X - Y - Z + 1)
      + (r : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1)) := by
    have h1 := mul_pos (by norm_num : (0 : ℤ) < 13) (mul_pos hmpos hpair)
    have h2 : (0 : ℤ) ≤ (r : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1)) :=
      mul_nonneg (by exact_mod_cast Nat.zero_le r) hP
    linarith [h1, h2]
  have hA : (0 : ℤ) < ((p : ℤ) ^ e * (q : ℤ) ^ f * (s : ℤ) ^ g)
      * (13 * (m : ℤ) * (p : ℤ) * (q : ℤ) * (s : ℤ)
        - 9 * (2 * (m : ℤ) - 1)
          * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1))) := by
    rw [hid]
    have hgoal : 13 * (m : ℤ) * (X * Y + X * Z + Y * Z - X - Y - Z + 1)
        + (r : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1))
        = 13 * (m : ℤ) * (X * Y + X * Z + Y * Z - X - Y - Z + 1)
          + (r : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1)) := rfl
    exact hRHS
  exact (mul_pos_iff_of_pos_left huvw).mp hA

end Erdos470
