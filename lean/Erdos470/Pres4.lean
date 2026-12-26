import Erdos470.Pres
import Erdos470.T4Tiny
import Erdos470.Parity
import Mathlib.Tactic

/-!
Scratch (wave8_06, W8-F tiny PRES ω≥4, Lean component).

Cross-divisibility lemmas used by the wave8_06 solver (`wave8_06_solver.py`):
from `QuasiMiss M r m` (i.e. `m * σ(M) = (2m-1) * M + r`, the `mσ - qM = r` form
with `q = 2m-1`) and `gcd_dvd_residue` (integrated, T4Tiny):

* a prime divisor `P ∣ M` with `P ∤ r` does not divide `σ(M)`;
* hence for a two-prime shape `M = p^a * s^b` (`p ≠ s` primes), `p ∤ σ(s^b)` and
  `s ∤ σ(p^a)` whenever `p ∤ r` resp. `s ∤ r` — the cross conditions;
* the forbidden-residue form: if `s ≡ 1 [MOD p]` and `p ∣ b+1` then `p ∣ σ(s^b)`,
  so such an exponent is impossible under the cross condition;
* the `9 ∤ σ(M)` budget form at `r = 3` when `9 ∣ M` (the `v₃(σ(M)) ≤ 1` input);
* T7 square leaf, `ω = 1` shape: `M = p^(2a)` is excluded by abundancy alone
  (wrapper around integrated `pres6_omega1_shape_false`).

No `sorry`.
-/
namespace Erdos470

open Finset

/-- A prime divisor of `M` that does not divide the residue `r` cannot divide
`σ(M)` in a quasi-miss: `gcd(M, σ(M)) ∣ r` (integrated `gcd_dvd_residue`). -/
theorem prime_not_dvd_sigma_of_quasimiss {M r m P : ℕ} (h : QuasiMiss M r m)
    (hP : P.Prime) (hPM : P ∣ M) (hPr : ¬ P ∣ r) : ¬ P ∣ sigma M := by
  intro hPS
  exact hPr (dvd_trans (Nat.dvd_gcd hPM hPS) (gcd_dvd_residue h))

/-- `σ(p^a) ≡ 1 [MOD p]`, in particular `p ∤ σ(p^a)`. -/
lemma sum_range_pow_mod {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (∑ i ∈ Finset.range (a + 1), p ^ i) % p = 1 % p := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have h1 : (p ^ (k + 1)) % p = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact dvd_pow_self p (by omega : k + 1 ≠ 0)
    rw [h1]
    simp

theorem not_dvd_sigma_prime_pow_self {p a : ℕ} (hp : p.Prime) :
    ¬ p ∣ sigma (p ^ a) := by
  rw [sigma_prime_pow_sum hp]
  intro hdvd
  have hmod := sum_range_pow_mod hp a
  rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_of_lt hp.one_lt] at hmod
  exact absurd hmod (by norm_num)

/-- Cross condition, two-prime shape: `p ∤ σ(s^b)` whenever `p ∤ r`. -/
theorem cross_p_not_dvd_sigma_of_quasimiss {p s a b r m : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hps : p ≠ s) (ha : 0 < a)
    (h : QuasiMiss (p ^ a * s ^ b) r m) (hpr : ¬ p ∣ r) :
    ¬ p ∣ sigma (s ^ b) := by
  have hcop1 : Nat.Coprime p s := (Nat.coprime_primes hp hs).mpr hps
  have hcop : (p ^ a).Coprime (s ^ b) := Nat.Coprime.pow a b hcop1
  have hsig : sigma (p ^ a * s ^ b) = sigma (p ^ a) * sigma (s ^ b) :=
    sigma_mul_of_coprime hcop
  have hpM : p ∣ p ^ a * s ^ b :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) _
  have hnot := prime_not_dvd_sigma_of_quasimiss h hp hpM hpr
  rw [hsig] at hnot
  exact fun hd => hnot (dvd_mul_of_dvd_right hd _)

/-- Cross condition, symmetric: `s ∤ σ(p^a)` whenever `s ∤ r`. -/
theorem cross_s_not_dvd_sigma_of_quasimiss {p s a b r m : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hps : p ≠ s) (hb : 0 < b)
    (h : QuasiMiss (p ^ a * s ^ b) r m) (hsr : ¬ s ∣ r) :
    ¬ s ∣ sigma (p ^ a) := by
  have hcop1 : Nat.Coprime p s := (Nat.coprime_primes hp hs).mpr hps
  have hcop : (p ^ a).Coprime (s ^ b) := Nat.Coprime.pow a b hcop1
  have hsig : sigma (p ^ a * s ^ b) = sigma (p ^ a) * sigma (s ^ b) :=
    sigma_mul_of_coprime hcop
  have hsM : s ∣ p ^ a * s ^ b :=
    dvd_mul_of_dvd_right (dvd_pow_self s (by omega : b ≠ 0)) _
  have hnot := prime_not_dvd_sigma_of_quasimiss h hs hsM hsr
  rw [hsig] at hnot
  exact fun hd => hnot (dvd_mul_of_dvd_left hd _)

/-- Forbidden residue (the `s ≡ 1 [MOD p]` case): if `p ∣ b + 1` then
`p ∣ σ(s^b)`, since every term `s^i ≡ 1 [MOD p]`. -/
theorem dvd_sigma_prime_pow_of_modEq_one {p s b : ℕ} (hp : p.Prime) (hs : s.Prime)
    (hmod : s ≡ 1 [MOD p]) (hb : p ∣ b + 1) : p ∣ sigma (s ^ b) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hs1 : (s : ZMod p) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff s 1 p).mpr hmod
    simpa using h
  have hb0 : ((b + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hb
  have hsum : ((sigma (s ^ b) : ℕ) : ZMod p) = 0 := by
    rw [sigma_prime_pow_sum hs]
    push_cast
    have hterm : ∀ i ∈ Finset.range (b + 1), ((s : ZMod p) ^ i) = 1 :=
      fun i _ => by rw [hs1, one_pow]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.sum_const, Finset.card_range, hb0]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hsum

/-- Corollary (shape form): in a quasi-miss `M = p^a * s^b` with `p ∤ r`,
the exponent of `s ≡ 1 [MOD p]` cannot satisfy `p ∣ b + 1`. -/
theorem cross_exponent_not_dvd_add_one {p s a b r m : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hps : p ≠ s) (ha : 0 < a)
    (h : QuasiMiss (p ^ a * s ^ b) r m) (hpr : ¬ p ∣ r)
    (hmod : s ≡ 1 [MOD p]) : ¬ p ∣ b + 1 := by
  intro hb
  exact cross_p_not_dvd_sigma_of_quasimiss hp hs hps ha h hpr
    (dvd_sigma_prime_pow_of_modEq_one hp hs hmod hb)

/-- `v₃` budget at `r = 3`: if `9 ∣ M` then `9 ∤ σ(M)` (else `9 ∣ gcd ∣ 3`). -/
theorem nine_not_dvd_sigma_of_quasimiss_three {M m : ℕ}
    (h : QuasiMiss M 3 m) (h9 : 9 ∣ M) : ¬ 9 ∣ sigma M := by
  intro hs
  have h93 : 9 ∣ 3 := dvd_trans (Nat.dvd_gcd h9 hs) (gcd_dvd_residue h)
  norm_num at h93

/-- Shape form of the `v₃` budget: `M = 3^a * s^b`, `a ≥ 2`, `s ≠ 3` prime,
`QuasiMiss M 3 m` gives `9 ∤ σ(s^b)` (hence `v₃(σ(s^b)) ≤ 1`). -/
theorem nine_not_dvd_sigma_prime_pow_of_quasimiss_three {s a b m : ℕ}
    (hs : s.Prime) (hs3 : s ≠ 3) (ha : 2 ≤ a)
    (h : QuasiMiss (3 ^ a * s ^ b) 3 m) : ¬ 9 ∣ sigma (s ^ b) := by
  have hcop1 : Nat.Coprime 3 s := (Nat.coprime_primes (by norm_num) hs).mpr (by omega)
  have hcop : (3 ^ a).Coprime (s ^ b) := Nat.Coprime.pow a b hcop1
  have hsig : sigma (3 ^ a * s ^ b) = sigma (3 ^ a) * sigma (s ^ b) :=
    sigma_mul_of_coprime hcop
  have h9M : 9 ∣ 3 ^ a * s ^ b := by
    have h92 : (3 : ℕ) ^ 2 ∣ 3 ^ a := pow_dvd_pow 3 ha
    exact dvd_mul_of_dvd_left h92 _
  have hnot := nine_not_dvd_sigma_of_quasimiss_three h h9M
  rw [hsig] at hnot
  exact fun hd => hnot (dvd_mul_of_dvd_right hd _)

/-- **T7 square leaf, `ω = 1` shape.** `M = p^(2a)` (a square prime power) with
`2q/(q+1) < I(M)` is impossible by abundancy alone (`I ≤ p/(p-1) ≤ 3/2 ≤ 2q/(q+1)`),
wrapper around integrated `pres6_omega1_shape_false`. -/
theorem t7_square_omega1_false {p a q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hq3 : 3 ≤ q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < (sigma (p ^ (2 * a)) : ℚ) / ((p : ℚ) ^ (2 * a))) :
    False :=
  pres6_omega1_shape_false hp hp3 hq hq3 hIlo

end Erdos470
