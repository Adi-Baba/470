import Erdos470.Qprime
import Mathlib.Tactic.LinearCombination

/-!
Wave-4 W4-F scratch: general-`a` `omega_two` components for q-prime Lemma42_RE.
Imports integrated `Erdos470.Qprime` (which imports `MasterEq`, `BetaA1`).
Generalises `Qprime.omega_two_a3_identity` from `a = 3` to arbitrary `a`,
in the `t`-collected form `t * B = R` (`t = 3^a`), plus `B > 0`, `A1 > 0`,
coefficient positivity, and the cross-multiplied monotonicity of `T = R / B`
in each prime-power variable.
-/
namespace Erdos470

/-- **General-`a` `omega_two` master identity in ℤ.** For distinct primes
`p, l ≠ 3`, `u = p^e`, `v = l^f`, and a quasi-miss `M = 3^a * (u * v)`:
with `A1 = -(m-2)pl + (4m-2)(p+l-1)`, `F = (p-1)(l-1)`,
`((3^a) * A1 - m*p*l) * u * v = m * (3^(a+1)-1) * (p*u + l*v - 1) + 2*r*F`.
(The `a = 3` case is `Qprime.omega_two_a3_identity`, after `A = (t*A1 - m*p*l)/2`.) -/
theorem omega_two_general_identity {a p l e f r m : ℕ}
    (hp : p.Prime) (hl : l.Prime) (hp3 : p ≠ 3) (hl3 : l ≠ 3) (hpl : p ≠ l)
    (hm : 0 < m) (h : QuasiMiss (3 ^ a * (p ^ e * l ^ f)) r m) :
    ((3 : ℤ) ^ a * (-((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
        + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1)) - (m : ℤ) * (p : ℤ) * (l : ℤ))
        * ((p : ℤ) ^ e * (l : ℤ) ^ f)
      = (m : ℤ) * ((3 : ℤ) ^ (a + 1) - 1)
          * ((p : ℤ) * (p : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1)
        + 2 * (r : ℤ) * (((p : ℤ) - 1) * ((l : ℤ) - 1)) := by
  have h3p : ¬ ((3 : ℕ) ∣ p) := by
    intro hd
    exact hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm)
  have h3l : ¬ ((3 : ℕ) ∣ l) := by
    intro hd
    exact hl3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp hd).symm)
  have h3e : ¬ ((3 : ℕ) ∣ p ^ e * l ^ f) := by
    intro hd
    rcases (Nat.prime_three.dvd_mul.mp hd) with hd | hd
    · exact h3p (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
    · exact h3l (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
  have hcop3 : Nat.Coprime (3 ^ a) (p ^ e * l ^ f) :=
    Nat.Coprime.pow_left a (coprime_of_prime_not_dvd Nat.prime_three h3e)
  have hcopl : Nat.Coprime (p ^ e) (l ^ f) :=
    ((Nat.coprime_primes hp hl).mpr hpl).pow e f
  have hsig : sigma (3 ^ a * (p ^ e * l ^ f))
      = sigma (3 ^ a) * (sigma (p ^ e) * sigma (l ^ f)) := by
    rw [sigma_mul_of_coprime hcop3, sigma_mul_of_coprime hcopl]
  obtain ⟨hMne, heq⟩ := h
  rw [hsig] at heq
  -- `m * σ(3^a) * σ(u) * σ(v) = (2m-1) * 3^a * (u*v) + r` in ℤ
  have heqZ : (m : ℤ) * (sigma (3 ^ a) : ℤ) * (sigma (p ^ e) : ℤ) * (sigma (l ^ f) : ℤ)
      = (2 * (m : ℤ) - 1) * ((3 : ℤ) ^ a * ((p : ℤ) ^ e * (l : ℤ) ^ f)) + (r : ℤ) := by
    have hc : ((m * (sigma (3 ^ a) * (sigma (p ^ e) * sigma (l ^ f))) : ℕ) : ℤ)
        = (((2 * m - 1) * (3 ^ a * (p ^ e * l ^ f)) + r : ℕ) : ℤ) := by
      exact_mod_cast heq
    have hm2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]; push_cast; ring
    push_cast at hc
    rw [hm2] at hc
    linear_combination hc
  have hS3 := sigma_three_pow_two_mul_int a
  have hgp : ((p : ℤ) - 1) * (sigma (p ^ e) : ℤ) = (p : ℤ) * (p : ℤ) ^ e - 1 := by
    have hh := prime_pow_sigma_mul hp e
    rw [pow_succ] at hh
    linear_combination hh
  have hgl : ((l : ℤ) - 1) * (sigma (l ^ f) : ℤ) = (l : ℤ) * (l : ℤ) ^ f - 1 := by
    have hh := prime_pow_sigma_mul hl f
    rw [pow_succ] at hh
    linear_combination hh
  have hprod : (((p : ℤ) - 1) * ((l : ℤ) - 1))
        * ((sigma (p ^ e) : ℤ) * (sigma (l ^ f) : ℤ))
      = ((p : ℤ) * (p : ℤ) ^ e - 1) * ((l : ℤ) * (l : ℤ) ^ f - 1) := by
    calc (((p : ℤ) - 1) * ((l : ℤ) - 1))
          * ((sigma (p ^ e) : ℤ) * (sigma (l ^ f) : ℤ))
        = (((p : ℤ) - 1) * (sigma (p ^ e) : ℤ))
          * (((l : ℤ) - 1) * (sigma (l ^ f) : ℤ)) := by ring
      _ = ((p : ℤ) * (p : ℤ) ^ e - 1) * ((l : ℤ) * (l : ℤ) ^ f - 1) := by
          rw [hgp, hgl]
  -- cleared form: `m(3^(a+1)-1)(pu-1)(lv-1) = 2F(2m-1)3^a uv + 2Fr`
  have heqZ2 : (m : ℤ) * ((3 : ℤ) ^ (a + 1) - 1)
        * (((p : ℤ) * (p : ℤ) ^ e - 1) * ((l : ℤ) * (l : ℤ) ^ f - 1))
      = 2 * (((p : ℤ) - 1) * ((l : ℤ) - 1))
          * ((2 * (m : ℤ) - 1) * ((3 : ℤ) ^ a * ((p : ℤ) ^ e * (l : ℤ) ^ f)) + (r : ℤ)) := by
    linear_combination (2 * (((p : ℤ) - 1) * ((l : ℤ) - 1))) * heqZ
      - ((m : ℤ) * (((p : ℤ) - 1) * ((l : ℤ) - 1))
          * ((sigma (p ^ e) : ℤ) * (sigma (l ^ f) : ℤ))) * hS3
      - ((m : ℤ) * ((3 : ℤ) ^ (a + 1) - 1)) * hprod
  linear_combination heqZ2

/-- **`t`-collected form:** `3^a * B = R` where
`B = u*v*A1 - 3m(pu+lv-1)`, `R = m(pu-1)(lv-1) + 2rF`. -/
theorem omega_two_general_t_eq {a p l e f r m : ℕ}
    (hp : p.Prime) (hl : l.Prime) (hp3 : p ≠ 3) (hl3 : l ≠ 3) (hpl : p ≠ l)
    (hm : 0 < m) (h : QuasiMiss (3 ^ a * (p ^ e * l ^ f)) r m) :
    (3 : ℤ) ^ a
        * (((p : ℤ) ^ e * (l : ℤ) ^ f)
            * (-((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
              + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1))
          - 3 * (m : ℤ) * ((p : ℤ) * (p : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1))
      = (m : ℤ) * (((p : ℤ) * (p : ℤ) ^ e - 1) * ((l : ℤ) * (l : ℤ) ^ f - 1))
        + 2 * (r : ℤ) * (((p : ℤ) - 1) * ((l : ℤ) - 1)) := by
  have hid := omega_two_general_identity hp hl hp3 hl3 hpl hm h
  linear_combination hid

/-- Positivity corollary: `B > 0` in ℤ. -/
theorem omega_two_general_B_pos {a p l e f r m : ℕ}
    (hp : p.Prime) (hl : l.Prime) (hp3 : p ≠ 3) (hl3 : l ≠ 3) (hpl : p ≠ l)
    (_he : 0 < e) (_hf : 0 < f) (hm : 0 < m)
    (h : QuasiMiss (3 ^ a * (p ^ e * l ^ f)) r m) :
    0 < ((p : ℤ) ^ e * (l : ℤ) ^ f)
          * (-((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
            + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1))
        - 3 * (m : ℤ) * ((p : ℤ) * (p : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1) := by
  have hid := omega_two_general_t_eq hp hl hp3 hl3 hpl hm h
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hl0 : (0 : ℤ) < (l : ℤ) := by exact_mod_cast hl.pos
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hX : (1 : ℤ) < (p : ℤ) * (p : ℤ) ^ e := by
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ e := by
      calc (1 : ℤ) = 1 ^ e := by rw [one_pow]
        _ ≤ (p : ℤ) ^ e := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.pos) e
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith [hp2, h1]
  have hY : (1 : ℤ) < (l : ℤ) * (l : ℤ) ^ f := by
    have h1 : (1 : ℤ) ≤ (l : ℤ) ^ f := by
      calc (1 : ℤ) = 1 ^ f := by rw [one_pow]
        _ ≤ (l : ℤ) ^ f := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hl.pos) f
    have hl2 : (2 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl.two_le
    nlinarith [hl2, h1]
  have ht : (0 : ℤ) < (3 : ℤ) ^ a := by positivity
  have hF : (0 : ℤ) ≤ ((p : ℤ) - 1) * ((l : ℤ) - 1) := by
    have h1 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have h2 : (2 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl.two_le
    apply mul_nonneg <;> linarith
  have hRHS : (0 : ℤ) < (m : ℤ) * (((p : ℤ) * (p : ℤ) ^ e - 1) * ((l : ℤ) * (l : ℤ) ^ f - 1))
      + 2 * (r : ℤ) * (((p : ℤ) - 1) * ((l : ℤ) - 1)) := by
    have h1 : (0 : ℤ) < (m : ℤ) * (((p : ℤ) * (p : ℤ) ^ e - 1) * ((l : ℤ) * (l : ℤ) ^ f - 1)) := by
      apply mul_pos hmpos
      apply mul_pos <;> linarith
    have h2 : (0 : ℤ) ≤ 2 * (r : ℤ) * (((p : ℤ) - 1) * ((l : ℤ) - 1)) := by
      have hr : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
      exact mul_nonneg (mul_nonneg (by norm_num) hr) hF
    linarith
  exact (mul_pos_iff_of_pos_left ht).mp (by rw [hid]; exact hRHS)

/-- Corollary: `A1 > 0` in ℤ (else `B < 0`). -/
theorem omega_two_general_A1_pos {a p l e f r m : ℕ}
    (hp : p.Prime) (hl : l.Prime) (hp3 : p ≠ 3) (hl3 : l ≠ 3) (hpl : p ≠ l)
    (he : 0 < e) (hf : 0 < f) (hm : 0 < m)
    (h : QuasiMiss (3 ^ a * (p ^ e * l ^ f)) r m) :
    0 < -((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
        + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1) := by
  have hB := omega_two_general_B_pos hp hl hp3 hl3 hpl he hf hm h
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hl0 : (0 : ℤ) < (l : ℤ) := by exact_mod_cast hl.pos
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have huv : (0 : ℤ) < (p : ℤ) ^ e * (l : ℤ) ^ f :=
    mul_pos (pow_pos hp0 e) (pow_pos hl0 f)
  have hS : (0 : ℤ) < (p : ℤ) * (p : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1 := by
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ e := by
      calc (1 : ℤ) = 1 ^ e := by rw [one_pow]
        _ ≤ (p : ℤ) ^ e := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.pos) e
    have h2 : (1 : ℤ) ≤ (l : ℤ) ^ f := by
      calc (1 : ℤ) = 1 ^ f := by rw [one_pow]
        _ ≤ (l : ℤ) ^ f := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hl.pos) f
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hl2 : (2 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl.two_le
    nlinarith [h1, h2, hp2, hl2]
  by_contra hle
  push_neg at hle
  have hprod : ((p : ℤ) ^ e * (l : ℤ) ^ f)
      * (-((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
        + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos huv.le hle
  have hterm : (0 : ℤ) < 3 * (m : ℤ)
      * ((p : ℤ) * (p : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1) :=
    mul_pos (mul_pos (by norm_num) hmpos) hS
  linarith

/-- Corollary: coefficient positivity `u * A1 - 3 * m * l > 0` in ℤ
(from `B = v * (u * A1 - 3 * m * l) - 3 * m * (p * u - 1) > 0`). -/
theorem omega_two_general_coeff_u_pos {a p l e f r m : ℕ}
    (hp : p.Prime) (hl : l.Prime) (hp3 : p ≠ 3) (hl3 : l ≠ 3) (hpl : p ≠ l)
    (he : 0 < e) (hf : 0 < f) (hm : 0 < m)
    (h : QuasiMiss (3 ^ a * (p ^ e * l ^ f)) r m) :
    0 < (p : ℤ) ^ e * (-((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
          + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1))
        - 3 * (m : ℤ) * (l : ℤ) := by
  have hB := omega_two_general_B_pos hp hl hp3 hl3 hpl he hf hm h
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hl0 : (0 : ℤ) < (l : ℤ) := by exact_mod_cast hl.pos
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hv : (0 : ℤ) < (l : ℤ) ^ f := pow_pos hl0 f
  have hpu : (1 : ℤ) < (p : ℤ) * (p : ℤ) ^ e := by
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ e := by
      calc (1 : ℤ) = 1 ^ e := by rw [one_pow]
        _ ≤ (p : ℤ) ^ e := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.pos) e
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith [hp2, h1]
  have hdecomp : ((p : ℤ) ^ e * (l : ℤ) ^ f)
        * (-((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
          + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1))
        - 3 * (m : ℤ) * ((p : ℤ) * (p : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1)
      = (l : ℤ) ^ f * ((p : ℤ) ^ e * (-((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
          + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1)) - 3 * (m : ℤ) * (l : ℤ))
        - 3 * (m : ℤ) * ((p : ℤ) * (p : ℤ) ^ e - 1) := by ring
  by_contra hle
  push_neg at hle
  have hprod : (l : ℤ) ^ f * ((p : ℤ) ^ e * (-((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
          + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1)) - 3 * (m : ℤ) * (l : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hv.le hle
  have hterm : (0 : ℤ) < 3 * (m : ℤ) * ((p : ℤ) * (p : ℤ) ^ e - 1) := by
    have h1 : (0 : ℤ) < (p : ℤ) * (p : ℤ) ^ e - 1 := by linarith
    exact mul_pos (mul_pos (by norm_num) hmpos) h1
  have hB2 : (0 : ℤ) < (l : ℤ) ^ f * ((p : ℤ) ^ e * (-((m : ℤ) - 2) * (p : ℤ) * (l : ℤ)
          + (4 * (m : ℤ) - 2) * ((p : ℤ) + (l : ℤ) - 1)) - 3 * (m : ℤ) * (l : ℤ))
        - 3 * (m : ℤ) * ((p : ℤ) * (p : ℤ) ^ e - 1) := by
    rw [← hdecomp]; exact hB
  linarith

/-- The `A1` coefficient as an integer polynomial (for the monotonicity lemma). -/
def A1z (p l m : ℤ) : ℤ := -(m - 2) * p * l + (4 * m - 2) * (p + l - 1)

/-- **Cross-multiplied monotonicity in `u`.** Pure algebra in ℤ: for fixed
`p, l, m, r, v` with `B(u), B(u') > 0` and `u < u'`, one has
`R(u') * B(u) < R(u) * B(u')`, i.e. `T = R/B` is strictly decreasing in `u`.
Here `B(w) = w*v*A1 - 3m(p*w + l*v - 1)`, `R(w) = m(p*w-1)(l*v-1) + 2rF`,
`A1 = A1z p l m`. The identity used is
`R(u)B(u') - R(u')B(u) = (u'-u) * (m(lv-1)v(4m-2)F + 2rF(v*A1-3mp))`
with `F = (p-1)(l-1)`, using `3*m*p*l - A1 = (4m-2)*F`. -/
theorem omega_two_Tmono_u {p l m r v u u' : ℤ}
    (hp1 : 1 < p) (hl1 : 1 < l) (hm : 0 < m) (hr : 0 ≤ r)
    (hv : 0 < v) (hu : 0 < u) (hlu : u < u')
    (hB : 0 < u * v * A1z p l m - 3 * m * (p * u + l * v - 1))
    (hB' : 0 < u' * v * A1z p l m - 3 * m * (p * u' + l * v - 1)) :
    (m * (p * u' - 1) * (l * v - 1) + 2 * r * ((p - 1) * (l - 1)))
        * (u * v * A1z p l m - 3 * m * (p * u + l * v - 1))
      < (m * (p * u - 1) * (l * v - 1) + 2 * r * ((p - 1) * (l - 1)))
        * (u' * v * A1z p l m - 3 * m * (p * u' + l * v - 1)) := by
  have hF : (0 : ℤ) < (p - 1) * (l - 1) := mul_pos (by linarith) (by linarith)
  have hlv : (1 : ℤ) < l * v := by
    have h := mul_le_mul (show (2 : ℤ) ≤ l by linarith) (show (1 : ℤ) ≤ v by linarith)
      (by norm_num) (by linarith)
    nlinarith [h]
  have hgam : (0 : ℤ) < v * A1z p l m - 3 * m * p := by
    by_contra hle
    push_neg at hle
    have hgu : (v * A1z p l m - 3 * m * p) * u ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hu.le
    have hBeq : u * v * A1z p l m - 3 * m * (p * u + l * v - 1)
        = (v * A1z p l m - 3 * m * p) * u - 3 * m * (l * v - 1) := by
      unfold A1z; ring
    have hpos : (0 : ℤ) < 3 * m * (l * v - 1) :=
      mul_pos (mul_pos (by norm_num) hm) (by linarith)
    linarith [hBeq ▸ hB]
  have hid : (m * (p * u - 1) * (l * v - 1) + 2 * r * ((p - 1) * (l - 1)))
        * (u' * v * A1z p l m - 3 * m * (p * u' + l * v - 1))
      - (m * (p * u' - 1) * (l * v - 1) + 2 * r * ((p - 1) * (l - 1)))
        * (u * v * A1z p l m - 3 * m * (p * u + l * v - 1))
      = (u' - u) * (m * (l * v - 1) * v * (4 * m - 2) * ((p - 1) * (l - 1))
        + 2 * r * ((p - 1) * (l - 1)) * (v * A1z p l m - 3 * m * p)) := by
    unfold A1z; ring
  have hDelta : (0 : ℤ) < m * (l * v - 1) * v * (4 * m - 2) * ((p - 1) * (l - 1))
      + 2 * r * ((p - 1) * (l - 1)) * (v * A1z p l m - 3 * m * p) := by
    apply add_pos_of_pos_of_nonneg
    · have hm2 : (0 : ℤ) < 4 * m - 2 := by linarith
      exact mul_pos (mul_pos (mul_pos (mul_pos hm (by linarith)) hv) hm2) hF
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) hF.le) hgam.le
  have hpos : (0 : ℤ) < (u' - u) * (m * (l * v - 1) * v * (4 * m - 2) * ((p - 1) * (l - 1))
      + 2 * r * ((p - 1) * (l - 1)) * (v * A1z p l m - 3 * m * p)) :=
    mul_pos (by linarith) hDelta
  linarith [hid, hpos]

/-- **Cross-multiplied monotonicity in `v`** (symmetric to `omega_two_Tmono_u`):
`R(v) * B(v') - R(v') * B(v) = (v'-v) * (m(pu-1)u(4m-2)F + 2rF(u*A1-3*m*l)) > 0`. -/
theorem omega_two_Tmono_v {p l m r u v v' : ℤ}
    (hp1 : 1 < p) (hl1 : 1 < l) (hm : 0 < m) (hr : 0 ≤ r)
    (hu : 0 < u) (hv : 0 < v) (hvv : v < v')
    (hB : 0 < u * v * A1z p l m - 3 * m * (p * u + l * v - 1))
    (hB' : 0 < u * v' * A1z p l m - 3 * m * (p * u + l * v' - 1)) :
    (m * (p * u - 1) * (l * v' - 1) + 2 * r * ((p - 1) * (l - 1)))
        * (u * v * A1z p l m - 3 * m * (p * u + l * v - 1))
      < (m * (p * u - 1) * (l * v - 1) + 2 * r * ((p - 1) * (l - 1)))
        * (u * v' * A1z p l m - 3 * m * (p * u + l * v' - 1)) := by
  have hF : (0 : ℤ) < (p - 1) * (l - 1) := mul_pos (by linarith) (by linarith)
  have hpu : (1 : ℤ) < p * u := by
    have h := mul_le_mul (show (2 : ℤ) ≤ p by linarith) (show (1 : ℤ) ≤ u by linarith)
      (by norm_num) (by linarith)
    nlinarith [h]
  have hgam : (0 : ℤ) < u * A1z p l m - 3 * m * l := by
    by_contra hle
    push_neg at hle
    have hgu : (u * A1z p l m - 3 * m * l) * v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hv.le
    have hBeq : u * v * A1z p l m - 3 * m * (p * u + l * v - 1)
        = (u * A1z p l m - 3 * m * l) * v - 3 * m * (p * u - 1) := by
      unfold A1z; ring
    have hpos : (0 : ℤ) < 3 * m * (p * u - 1) :=
      mul_pos (mul_pos (by norm_num) hm) (by linarith)
    linarith [hBeq ▸ hB]
  have hid : (m * (p * u - 1) * (l * v - 1) + 2 * r * ((p - 1) * (l - 1)))
        * (u * v' * A1z p l m - 3 * m * (p * u + l * v' - 1))
      - (m * (p * u - 1) * (l * v' - 1) + 2 * r * ((p - 1) * (l - 1)))
        * (u * v * A1z p l m - 3 * m * (p * u + l * v - 1))
      = (v' - v) * (m * (p * u - 1) * u * (4 * m - 2) * ((p - 1) * (l - 1))
        + 2 * r * ((p - 1) * (l - 1)) * (u * A1z p l m - 3 * m * l)) := by
    unfold A1z; ring
  have hDelta : (0 : ℤ) < m * (p * u - 1) * u * (4 * m - 2) * ((p - 1) * (l - 1))
      + 2 * r * ((p - 1) * (l - 1)) * (u * A1z p l m - 3 * m * l) := by
    apply add_pos_of_pos_of_nonneg
    · have hm2 : (0 : ℤ) < 4 * m - 2 := by linarith
      exact mul_pos (mul_pos (mul_pos (mul_pos hm (by linarith)) hu) hm2) hF
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) hF.le) hgam.le
  have hpos : (0 : ℤ) < (v' - v) * (m * (p * u - 1) * u * (4 * m - 2) * ((p - 1) * (l - 1))
      + 2 * r * ((p - 1) * (l - 1)) * (u * A1z p l m - 3 * m * l)) :=
    mul_pos (by linarith) hDelta
  linarith [hid, hpos]

end Erdos470
