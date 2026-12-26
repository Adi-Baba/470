import Erdos470.TinyLeaves
import Erdos470.Omega3
import Mathlib.Tactic

/-!
Scratch (wave7_07, W7-G tiny PRES lemmas, Lean component).

Proved here (no sorry):

* **ω ≤ 2 shape exclusions for PRES6.**  No admissible pair of the explicit
  shapes `M = p^a` (ω=1) or `M = p^a·s^b` (ω=2, `p < s` primes, exponents ≥ 1)
  can have `E = 6` with `q ≠ 5` and `5 ∤ M`: in fact admissibility
  `2q/(q+1) < I(M)` alone is already impossible in these shapes under the
  stated exclusions (`q ≠ 5`, `5 ∤ M`, `q ∤ M`).  (Script proof for ω=3 and the
  ω=2 PRES18 shape are in `wave7_07_pres6_omega3.py` /
  `wave7_07_pres18_omega3.py`; this file covers ω ≤ 2 shapes in Lean.)
* **ω = 1 shape exclusion for PRES18** (admissibility alone).
* **Per-leaf PRES18 failure shapes** (pure divisibility logic): the
  five-disjunct failure, under `3 ∣ N`, gives `5 ∤ N ∧ 17 ∤ N ∧ ¬(7∣N ∧ 11∣N)`;
  under `3 ∤ N` gives `17 ∤ N ∧ ¬(5∧13) ∧ ¬(7∧11)`.

Admissibility lower bound is stated as `(2*q : ℚ)/(q+1) < sigma M / M`
(the `I M` form of `Main.main_lemma`, unfolded).
-/
namespace Erdos470

open Finset

/-- A prime `≥ 3` different from `3` and `5` is `≥ 7`. -/
lemma prime_ge_seven {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    7 ≤ p := by
  by_contra h
  push Not at h
  have hcases : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact h3 rfl
  · norm_num at hp
  · exact h5 rfl
  · norm_num at hp

/-- `7/4 ≤ 2q/(q+1)` for `q ≥ 7` (in ℚ). -/
lemma T_ge_seven_fourth {q : ℕ} (hq : 7 ≤ q) :
    (7 : ℚ) / 4 ≤ 2 * (q : ℚ) / ((q : ℚ) + 1) := by
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
  have h7 : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  nlinarith

/-- `3/2 ≤ 2q/(q+1)` for `q ≥ 3` (in ℚ). -/
lemma T_ge_three_half {q : ℕ} (hq : 3 ≤ q) :
    (3 : ℚ) / 2 ≤ 2 * (q : ℚ) / ((q : ℚ) + 1) := by
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
  have h3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  nlinarith

/-- `σ(p^a)/p^a ≤ 7/6` for prime `p ≥ 7`. -/
lemma sigma_prime_pow_div_le_sixth {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ 7 / 6 :=
  le_trans (sigma_prime_pow_div_le p a hp (by omega)) (q_div_q_sub_one_le p hp7)

/-- Product identity: `I(p^a·s^b) = I(p^a)·I(s^b)` for distinct primes `p < s`. -/
lemma I_two_prime_pow {p s a b : ℕ} (hp : p.Prime) (hs : s.Prime) (hps : p < s) :
    (sigma (p ^ a * s ^ b) : ℚ) / ((p ^ a * s ^ b : ℕ) : ℚ)
      = ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) * ((sigma (s ^ b) : ℚ) / (s ^ b : ℚ)) := by
  have hcop : p.Coprime s := prime_cop_of_lt hp hs hps
  have hcop' : (p ^ a).Coprime (s ^ b) := Nat.Coprime.pow a b hcop
  rw [sigma_mul_of_coprime hcop']
  push_cast
  have hp0 : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a (by exact_mod_cast hp.ne_zero)
  have hs0 : (s : ℚ) ^ b ≠ 0 := pow_ne_zero b (by exact_mod_cast hs.ne_zero)
  field_simp

/-- **PRES6, ω=1 shape.**  `M = p^a` prime power, `q` odd prime ∤ M,
`2q/(q+1) < I(M)`: impossible (already `I(M) ≤ 3/2 ≤ 2q/(q+1)`).
Hence a fortiori no `E = 6` pair of this shape, regardless of `5 ∤ M`. -/
theorem pres6_omega1_shape_false {p a q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hq3 : 3 ≤ q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < (sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) :
    False := by
  have hI : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ 3 / 2 :=
    le_trans (sigma_prime_pow_div_le p a hp hp3) (p_div_p_sub_one_le p hp3)
  have hT := T_ge_three_half hq3
  linarith

/-- **PRES6, ω=2 shape.**  `M = p^a·s^b`, `p < s` primes, exponents `≥ 1`,
`5 ∤ M` (`p, s ≠ 5`), `q` odd prime `≠ 5`, `q ∤ M`, `2q/(q+1) < I(M)`: impossible.
Proof: if `q = 3` then `p ≠ 3`, so `p ≥ 7` and both factors `≤ 7/6`,
`I ≤ 49/36 < 3/2 = T(3)`; if `q ≥ 7` then `s ≥ 7` (as `s > p ≥ 3`, `s ≠ 3, 5`),
so `I ≤ (3/2)(7/6) = 7/4 ≤ T(q)`. -/
theorem pres6_omega2_shape_false {p s a b q : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hps : p < s) (hp3 : 3 ≤ p)
    (hp5 : p ≠ 5) (hs5 : s ≠ 5)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hq5 : q ≠ 5) (hqn : ¬ q ∣ p ^ a * s ^ b)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1)
      < (sigma (p ^ a * s ^ b) : ℚ) / ((p ^ a * s ^ b : ℕ) : ℚ)) :
    False := by
  rw [I_two_prime_pow hp hs hps] at hIlo
  by_cases hqeq : q = 3
  · subst hqeq
    have hpne3 : p ≠ 3 := by
      rintro rfl
      exact hqn (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : a ≠ 0)) _)
    have hp7 : 7 ≤ p := prime_ge_seven hp hp3 hpne3 hp5
    have hs7 : 7 ≤ s := by omega
    have hf1 := sigma_prime_pow_div_le_sixth hp hp7 (a := a)
    have hf2 := sigma_prime_pow_div_le_sixth hs hs7 (a := b)
    have hprod : ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ))
        * ((sigma (s ^ b) : ℚ) / (s ^ b : ℚ)) ≤ 49 / 36 := by
      calc _ ≤ (7 / 6) * (7 / 6) :=
            mul_le_mul hf1 hf2 (by positivity) (by norm_num)
        _ = 49 / 36 := by norm_num
    have hT : (2 : ℚ) * ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) + 1) = 3 / 2 := by norm_num
    rw [hT] at hIlo
    linarith
  · have hq7 : 7 ≤ q := prime_ge_seven hq hq3 hqeq hq5
    have hs7 : 7 ≤ s := prime_ge_seven hs (by omega) (by omega) hs5
    have hf1 : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ 3 / 2 :=
      le_trans (sigma_prime_pow_div_le p a hp hp3) (p_div_p_sub_one_le p hp3)
    have hf2 := sigma_prime_pow_div_le_sixth hs hs7 (a := b)
    have hprod : ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ))
        * ((sigma (s ^ b) : ℚ) / (s ^ b : ℚ)) ≤ 7 / 4 := by
      calc _ ≤ (3 / 2) * (7 / 6) :=
            mul_le_mul hf1 hf2 (by positivity) (by norm_num)
        _ = 7 / 4 := by norm_num
    have hT := T_ge_seven_fourth hq7
    linarith

/-- **PRES18, ω=1 shape.**  Same abundancy exclusion as ω=1 PRES6:
`I(p^a) ≤ 3/2 ≤ T(q)`, contradicting `T(q) < I(p^a)`. -/
theorem pres18_omega1_shape_false {p a q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hq3 : 3 ≤ q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < (sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) :
    False :=
  pres6_omega1_shape_false hp hp3 hq hq3 hIlo

/-- `15 ∣ N` from `3 ∣ N` and `5 ∣ N`. -/
lemma fifteen_dvd_of_three_five {N : ℕ} (h3 : 3 ∣ N) (h5 : 5 ∣ N) : 15 ∣ N := by
  have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 5) h3 h5
  norm_num at h ⊢
  exact h

/-- **PRES18 failure shape, `3 ∣ N` leaf (L2/L3).**  Failure of all five
disjuncts gives `¬17∣N ∧ ¬5∣N ∧ ¬(7∣N ∧ 11∣N)` (the `15`, `5∧13`, `5∧9`
disjuncts all imply `5∣N`). -/
theorem pres18_failure_shape_three_dvd {N : ℕ} (h3 : 3 ∣ N)
    (hfail : ¬ (17 ∣ N ∨ 15 ∣ N ∨ (5 ∣ N ∧ 13 ∣ N) ∨ (7 ∣ N ∧ 11 ∣ N)
      ∨ (5 ∣ N ∧ 9 ∣ N))) :
    ¬ 17 ∣ N ∧ ¬ 5 ∣ N ∧ ¬ (7 ∣ N ∧ 11 ∣ N) := by
  push Not at hfail
  refine ⟨hfail.1, ?_, ?_⟩
  · intro h5
    exact hfail.2.1 (fifteen_dvd_of_three_five h3 h5)
  · rintro ⟨h7, h11⟩
    exact hfail.2.2.2.1 h7 h11

/-- **PRES18 failure shape, `3 ∤ N` leaves (q=3, L4, q=7 with `3 ∤ M`).**
Failure gives `¬17∣N ∧ ¬(5∣N ∧ 13∣N) ∧ ¬(7∣N ∧ 11∣N)`. -/
theorem pres18_failure_shape_three_not_dvd {N : ℕ}
    (hfail : ¬ (17 ∣ N ∨ 15 ∣ N ∨ (5 ∣ N ∧ 13 ∣ N) ∨ (7 ∣ N ∧ 11 ∣ N)
      ∨ (5 ∣ N ∧ 9 ∣ N))) :
    ¬ 17 ∣ N ∧ ¬ (5 ∣ N ∧ 13 ∣ N) ∧ ¬ (7 ∣ N ∧ 11 ∣ N) := by
  push Not at hfail
  refine ⟨hfail.1, ?_, ?_⟩
  · rintro ⟨h5, h13⟩
    exact hfail.2.2.1 h5 h13
  · rintro ⟨h7, h11⟩
    exact hfail.2.2.2.1 h7 h11

/-- **PRES18, ω=2 shape.**  `M = p^a·s^b`, `p < s` primes, exponents `≥ 1`,
`q` odd prime ∤ `M`, `2q/(q+1) < I(M)`, and `N = M·q` satisfies none of the
five PRES18 disjuncts: impossible.  Proof: `s ≠ 5` (else `p = 3` and `15 ∣ N`),
so `s ≥ 7` and `I(M) ≤ (3/2)(7/6) = 7/4`, forcing `q < 7`, i.e. `q = 3` or `5`.
In both cases the failure of `15 ∣ N` (with `3` resp. `5` supplied by `q`)
together with `q ∤ M` gives `p ≥ 7`, whence `I(M) ≤ 49/36 < T(3), T(5)`. -/
theorem pres18_omega2_shape_false {p s a b q : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hps : p < s) (hp3 : 3 ≤ p)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hqn : ¬ q ∣ p ^ a * s ^ b)
    (hfail : ¬ (17 ∣ p ^ a * s ^ b * q ∨ 15 ∣ p ^ a * s ^ b * q
      ∨ (5 ∣ p ^ a * s ^ b * q ∧ 13 ∣ p ^ a * s ^ b * q)
      ∨ (7 ∣ p ^ a * s ^ b * q ∧ 11 ∣ p ^ a * s ^ b * q)
      ∨ (5 ∣ p ^ a * s ^ b * q ∧ 9 ∣ p ^ a * s ^ b * q)))
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1)
      < (sigma (p ^ a * s ^ b) : ℚ) / ((p ^ a * s ^ b : ℕ) : ℚ)) :
    False := by
  rw [I_two_prime_pow hp hs hps] at hIlo
  -- helper: prime powers divide N, and 15 ∣ N from 3,5 ∣ N, contradict failure
  have h15contra : ∀ {x y : ℕ}, x ∣ p ^ a * s ^ b * q → y ∣ p ^ a * s ^ b * q →
      (x = 3 ∧ y = 5) → False := by
    intro x y hx hy hxy
    obtain ⟨rfl, rfl⟩ := hxy
    exact hfail (Or.inr (Or.inl (fifteen_dvd_of_three_five hx hy)))
  have hsne5 : s ≠ 5 := by
    intro hs5
    have hp_eq : p = 3 := by
      have hcases : p = 3 ∨ p = 4 := by omega
      rcases hcases with h | h
      · exact h
      · subst h; norm_num at hp
    subst hs5; subst hp_eq
    apply h15contra (x := 3) (y := 5) _ _ ⟨rfl, rfl⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : a ≠ 0)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega : b ≠ 0)) _) _
  have hs7 : 7 ≤ s := prime_ge_seven hs (by omega) (by omega) hsne5
  have hf1 : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ 3 / 2 :=
    le_trans (sigma_prime_pow_div_le p a hp hp3) (p_div_p_sub_one_le p hp3)
  have hf2 := sigma_prime_pow_div_le_sixth hs hs7 (a := b)
  have hprod74 : ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ))
      * ((sigma (s ^ b) : ℚ) / (s ^ b : ℚ)) ≤ 7 / 4 := by
    calc _ ≤ (3 / 2) * (7 / 6) := mul_le_mul hf1 hf2 (by positivity) (by norm_num)
      _ = 7 / 4 := by norm_num
  have hqlt : q < 7 := by
    by_contra hge
    push Not at hge
    have hT := T_ge_seven_fourth hge
    linarith
  have hqcases : q = 3 ∨ q = 5 := by
    have hcases : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    rcases hcases with h | h | h | h
    · exact Or.inl h
    · subst h; norm_num at hq
    · exact Or.inr h
    · subst h; norm_num at hq
  -- in both cases p ≥ 7, so I(M) ≤ 49/36
  have hp7 : 7 ≤ p := by
    rcases hqcases with hqeq | hqeq
    · -- q = 3: p ≠ 3 (q ∤ M) and p ≠ 5 (else 15 ∣ N with 3 ∣ N via q)
      subst hqeq
      have hpne3 : p ≠ 3 := by
        rintro rfl
        exact hqn (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : a ≠ 0)) _)
      have hpne5 : p ≠ 5 := by
        intro hp5
        subst hp5
        apply h15contra (x := 3) (y := 5) _ _ ⟨rfl, rfl⟩
        · exact dvd_mul_left 3 _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega : a ≠ 0)) _) _
      exact prime_ge_seven hp hp3 hpne3 hpne5
    · -- q = 5: p ≠ 5 (q ∤ M) and p ≠ 3 (else 15 ∣ N with 5 ∣ N via q)
      subst hqeq
      have hpne5 : p ≠ 5 := by
        rintro rfl
        exact hqn (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega : a ≠ 0)) _)
      have hpne3 : p ≠ 3 := by
        intro hp3eq
        subst hp3eq
        apply h15contra (x := 3) (y := 5) _ _ ⟨rfl, rfl⟩
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : a ≠ 0)) _) _
        · exact dvd_mul_left 5 _
      exact prime_ge_seven hp hp3 hpne3 hpne5
  have hf1' := sigma_prime_pow_div_le_sixth hp hp7 (a := a)
  have hprod : ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ))
      * ((sigma (s ^ b) : ℚ) / (s ^ b : ℚ)) ≤ 49 / 36 := by
    calc _ ≤ (7 / 6) * (7 / 6) := mul_le_mul hf1' hf2 (by positivity) (by norm_num)
      _ = 49 / 36 := by norm_num
  rcases hqcases with hqeq | hqeq
  · subst hqeq
    have hT : (2 : ℚ) * ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) + 1) = 3 / 2 := by norm_num
    rw [hT] at hIlo
    linarith
  · subst hqeq
    have hT : (2 : ℚ) * ((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) + 1) = 5 / 3 := by norm_num
    rw [hT] at hIlo
    linarith

end Erdos470
