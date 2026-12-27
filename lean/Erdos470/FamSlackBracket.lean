import Erdos470.Final
import Erdos470.RmaxLift
import Mathlib.Tactic

/-!
# Wave-12 W12-C: H10 `w8FamCond` (powerful ω=3 family slack)

CORRECTION (wave14#06): `w12Bracket` below is FALSE as stated (missing
hypotheses `2 ≤ a,b,c` and `276 < D`; counterexample `(r,a,b,c,x,y,z) =
(7,(2,2,2),(0,0,2))`, `D=49`). `w12_famCond_of_bracket` is therefore vacuous.
The corrected bracket `w14Bracket` is proved by kernel `decide` (4608
instances) in `FamCondFull.lean`, giving unconditional `w14_w8FamCond`.
This file is retained as the (vacuous-hypothesis) cross-check route only.

Target (`Final.lean:767`): for `N = 3^a·5^b·r^c`, `a,b,c ≥ 2`, `r ∈ {7,11,13}`,
`2N < σ(N)` ⟹ `slack N D ≥ 71` at all proper `D > 47`, and `24 + 2N ≤ σ(N)`.

Components proved here:
* `w12_slack71_triple_le276`: the `D ≤ 276` slice, unconditional modulo
  abundance, from integrated `w7_slack71_of_le_276` with `q = 277`
  (`2·277/278 < 2 < I(N)`).
* `w12_excess_triple`: `24 + 2N ≤ σ(N)`, via dominance of the minimal
  abundant patterns `(2,2,2)` (r=7), `(3,2,2)` (r=11), `(3,3,2)`,`(4,2,2)`
  (r=13) and monotonicity of `f_p(e) = σ(p^e)/p^e` (excess at patterns:
  921 / 1570 / 1170 / 1983).
* `w12_Psi_ge_contrib`: generic full-layer lemma. For `N = A·p^a`, `D = d·p^i`,
  `i < a`, `p ∤ A`, `d ∣ A`:
  `Ψ'_N(D) ≥ σ(D) + D · Σ_{t∣d} G_p(min(log_p t, a−i))/t` in ℚ, where
  `G_p(m) = Σ_{j<m} p^{j+1}`. (Divisors of `D` give `σ(D)`; the extra layers
  `e·p^{i+m}`, `e ∣ d`, `e·p^m ≤ d`, are disjoint from them; reindexing
  `t = d/e` gives the contribution sum.)
* `w12_famCond_of_bracket`: `w8FamCond` modulo the explicit bracket
  proposition `w12Bracket` (the `D > 276` inequality
  `47 ≤ D·(I(D) − 2 + contrib_p)` for some strict prime `p`), proved in the
  accompanying math note by finite level-pattern analysis.

No `sorry`.
-/

set_option maxRecDepth 8192

namespace Erdos470

/-- Abundancy factor `σ(p^e)/p^e` in ℚ. -/
noncomputable def w12f (p e : ℕ) : ℚ := (sigma (p ^ e) : ℚ) / (p ^ e : ℚ)

/-- Geometric sum `p + p^2 + … + p^m` (as a natural). -/
def w12G (p m : ℕ) : ℕ := ∑ j ∈ Finset.range m, p ^ (j + 1)

/-- Full-layer contribution of the prime `p` at cofactor `d`, with `A = a − i`
extra layers available. -/
noncomputable def w12Contrib (p d A : ℕ) : ℚ :=
  ∑ t ∈ d.divisors, (w12G p (min (Nat.log p t) A) : ℚ) / (t : ℚ)

/-! ## 0. The factor `f_p` -/

theorem w12f_eq_sum {p : ℕ} (hp : p.Prime) (a : ℕ) :
    w12f p a = ∑ i ∈ Finset.range (a + 1), ((p : ℚ)⁻¹) ^ i := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold w12f
  rw [sigma_prime_pow_sum hp]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_range_reflect (fun j => ((p : ℚ)⁻¹) ^ j) (a + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hi' : i ≤ a := by omega
  have hpi : (p : ℚ) ^ i ≠ 0 := pow_ne_zero i hp0
  have hpai : (p : ℚ) ^ (a - i) ≠ 0 := pow_ne_zero _ hp0
  have h1 : (p : ℚ) ^ a = (p : ℚ) ^ i * (p : ℚ) ^ (a - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  have hterm : ((p : ℚ)⁻¹) ^ (a - i) = (p : ℚ) ^ i / (p : ℚ) ^ a := by
    rw [inv_pow, h1, eq_div_iff (mul_ne_zero hpi hpai),
      mul_comm ((p : ℚ) ^ i) ((p : ℚ) ^ (a - i)), ← mul_assoc,
      inv_mul_cancel₀ hpai, one_mul]
  rw [show a + 1 - 1 - i = a - i by omega, hterm]

theorem w12f_nonneg (p e : ℕ) : 0 ≤ w12f p e := by
  unfold w12f
  exact div_nonneg (by positivity) (by positivity)

theorem w12f_mono {p : ℕ} (hp : p.Prime) {a b : ℕ} (h : a ≤ b) :
    w12f p a ≤ w12f p b := by
  rw [w12f_eq_sum hp a, w12f_eq_sum hp b]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.range_subset.mpr
    intro x hx
    exact Finset.mem_range.mpr (by omega)
  · intro i _ _
    exact pow_nonneg (by positivity) i

theorem w12f_le_sup {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (a : ℕ) :
    w12f p a ≤ (p : ℚ) / ((p : ℚ) - 1) :=
  sigma_prime_pow_div_le p a hp hp3

theorem w12f_two {p : ℕ} (hp : p.Prime) :
    w12f p 2 = 1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2 := by
  rw [w12f_eq_sum hp]
  simp [Finset.sum_range_succ]

theorem w12f_three {p : ℕ} (hp : p.Prime) :
    w12f p 3 = 1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2 + ((p : ℚ)⁻¹) ^ 3 := by
  rw [w12f_eq_sum hp]
  simp [Finset.sum_range_succ]

/-- `σ(3^x·5^y·r^z) = N · f_3(x) f_5(y) f_r(z)` in ℚ. -/
theorem w12_sigma_triple {r x y z : ℕ} (hrp : r.Prime) (hr3 : r ≠ 3) (hr5 : r ≠ 5) :
    (sigma (3 ^ x * 5 ^ y * r ^ z) : ℚ)
      = ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ) * (w12f 3 x * w12f 5 y * w12f r z) := by
  have hc55 : Nat.Coprime (3 ^ x) (5 ^ y) := (by norm_num : Nat.Coprime 3 5).pow x y
  have hc3r : Nat.Coprime (3 ^ x) (r ^ z) :=
    (((Nat.coprime_primes (by norm_num) hrp).mpr (fun h => hr3 h.symm))).pow x z
  have hc5r : Nat.Coprime (5 ^ y) (r ^ z) :=
    (((Nat.coprime_primes (by norm_num) hrp).mpr (fun h => hr5 h.symm))).pow y z
  have hc2 : Nat.Coprime (3 ^ x * 5 ^ y) (r ^ z) :=
    hc3r.mul_left hc5r
  have hpf : ∀ {p e : ℕ}, p.Prime →
      (sigma (p ^ e) : ℚ) = (p ^ e : ℚ) * w12f p e := by
    intro p e hp
    have hp0 : (p : ℚ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp.ne_zero)
    unfold w12f
    field_simp [hp0]
  have hσ : sigma (3 ^ x * 5 ^ y * r ^ z)
      = sigma (3 ^ x) * sigma (5 ^ y) * sigma (r ^ z) := by
    rw [sigma_mul_of_coprime hc2, sigma_mul_of_coprime hc55]
  calc (sigma (3 ^ x * 5 ^ y * r ^ z) : ℚ)
      = (sigma (3 ^ x) : ℚ) * (sigma (5 ^ y) : ℚ) * (sigma (r ^ z) : ℚ) := by
        rw [hσ]; push_cast; ring
    _ = ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ) * (w12f 3 x * w12f 5 y * w12f r z) := by
        rw [hpf (by norm_num), hpf (by norm_num), hpf hrp]; push_cast; ring

/-! ## 1. The `D ≤ 276` slice via Cap276 with `q = 277` -/

theorem w12_slack71_triple_le276 {a b c r D : ℕ} (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hab : (2 * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℤ)) < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℤ))
    (hD : D ∣ 3 ^ a * 5 ^ b * r ^ c) (h47 : 47 < D) (h276 : D ≤ 276) :
    71 ≤ slack (3 ^ a * 5 ^ b * r ^ c) D := by
  have hrp : r.Prime := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hN0 : (3 ^ a * 5 ^ b * r ^ c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero a (by norm_num)) (pow_ne_zero b (by norm_num)))
      (pow_ne_zero c hrp.ne_zero)
  have hodd : Odd (3 ^ a * 5 ^ b * r ^ c) := by
    rcases hr with rfl | rfl | rfl <;>
      refine Odd.mul (Odd.mul ?_ ?_) ?_ <;> apply Odd.pow <;> norm_num
  have hpmax : ∀ p : ℕ, p.Prime → p ∣ 3 ^ a * 5 ^ b * r ^ c → p ≤ 23 := by
    intro p hp hpd
    have h1 : p ∣ 3 ^ a ∨ p ∣ 5 ^ b ∨ p ∣ r ^ c := by
      rcases (hp.dvd_mul.mp hpd) with h | h
      · rcases (hp.dvd_mul.mp h) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h)
    rcases h1 with h | h | h
    · have hd3 : p ∣ 3 := hp.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime (by norm_num)).mp hd3 with e | e
      · subst e; norm_num
      · omega
    · have hd5 : p ∣ 5 := hp.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime (by norm_num)).mp hd5 with e | e
      · subst e; norm_num
      · omega
    · have hdr : p ∣ r := hp.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime hrp).mp hdr with e | e
      · subst e; norm_num
      · rcases hr with rfl | rfl | rfl <;> omega
  have hNpos : (0 : ℚ) < ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN0
  have hI2 : (2 : ℚ) < I (3 ^ a * 5 ^ b * r ^ c) := by
    rw [I, lt_div_iff₀ hNpos]
    have habQ : (2 : ℚ) * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ)
        < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) := by exact_mod_cast hab
    exact habQ
  have hIlo : 2 * ((277 : ℕ) : ℚ) / (((277 : ℕ) : ℚ) + 1) < I (3 ^ a * 5 ^ b * r ^ c) := by
    have h277 : (2 : ℚ) * ((277 : ℕ) : ℚ) / (((277 : ℕ) : ℚ) + 1) < 2 := by norm_num
    linarith
  exact w7_slack71_of_le_276 hN0 hodd hpmax hD h276 h47 (by omega) hIlo

/-! ## 2. Excess `≥ 24` via minimal-pattern dominance -/

theorem w12_excess_aux {r a b c a0 b0 c0 : ℕ} (hrp : r.Prime) (hr3 : r ≠ 3) (hr5 : r ≠ 5)
    (ha : a0 ≤ a) (hb : b0 ≤ b) (hc : c0 ≤ c)
    (hE0 : (24 : ℚ) ≤ ((3 ^ a0 * 5 ^ b0 * r ^ c0 : ℕ) : ℚ)
      * (w12f 3 a0 * w12f 5 b0 * w12f r c0 - 2)) :
    24 + 2 * (3 ^ a * 5 ^ b * r ^ c) ≤ sigma (3 ^ a * 5 ^ b * r ^ c) := by
  have hσ := w12_sigma_triple hrp hr3 hr5 (x := a) (y := b) (z := c)
  have hIge : w12f 3 a0 * w12f 5 b0 * w12f r c0 ≤ w12f 3 a * w12f 5 b * w12f r c := by
    apply mul_le_mul _ _ (w12f_nonneg r c0)
      (mul_nonneg (w12f_nonneg 3 a) (w12f_nonneg 5 b))
    · exact mul_le_mul (w12f_mono (by norm_num) ha) (w12f_mono (by norm_num) hb)
        (w12f_nonneg 5 b0) (w12f_nonneg 3 a)
    · exact w12f_mono hrp hc
  have hNge : ((3 ^ a0 * 5 ^ b0 * r ^ c0 : ℕ) : ℚ)
      ≤ ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ) := by
    exact_mod_cast mul_le_mul
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) ha) (pow_le_pow_right₀ (by norm_num) hb)
        (Nat.zero_le _) (Nat.zero_le _))
      (pow_le_pow_right₀ (by have h2 := hrp.two_le; omega) hc) (Nat.zero_le _) (Nat.zero_le _)
  have hI0pos : (0 : ℚ) < w12f 3 a0 * w12f 5 b0 * w12f r c0 - 2 := by
    by_contra hle
    push_neg at hle
    have hnn : (0 : ℚ) ≤ ((3 ^ a0 * 5 ^ b0 * r ^ c0 : ℕ) : ℚ) := by positivity
    have : ((3 ^ a0 * 5 ^ b0 * r ^ c0 : ℕ) : ℚ)
        * (w12f 3 a0 * w12f 5 b0 * w12f r c0 - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn hle
    linarith
  have hle : ((3 ^ a0 * 5 ^ b0 * r ^ c0 : ℕ) : ℚ)
        * (w12f 3 a0 * w12f 5 b0 * w12f r c0 - 2)
      ≤ ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ) * (w12f 3 a * w12f 5 b * w12f r c - 2) :=
    mul_le_mul hNge (by linarith [hIge]) hI0pos.le (by positivity)
  have hgoalQ : (24 : ℚ) + 2 * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ)
      ≤ (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) := by
    rw [hσ]
    have hexp : ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ)
        * (w12f 3 a * w12f 5 b * w12f r c - 2)
        = ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ)
          * (w12f 3 a * w12f 5 b * w12f r c) - 2 * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ) := by ring
    linarith [hE0, hle]
  exact_mod_cast hgoalQ

theorem w12_excess_triple {a b c r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hab : (2 * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℤ)) < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℤ)) :
    24 + 2 * (3 ^ a * 5 ^ b * r ^ c) ≤ sigma (3 ^ a * 5 ^ b * r ^ c) := by
  have hrp : r.Prime := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr3 : r ≠ 3 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr5 : r ≠ 5 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hNpos : (0 : ℚ) < ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ) := by
    exact_mod_cast mul_pos (mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b))
      (pow_pos hrp.pos c)
  have hI2 : (2 : ℚ) < w12f 3 a * w12f 5 b * w12f r c := by
    have hσ := w12_sigma_triple hrp hr3 hr5 (x := a) (y := b) (z := c)
    have habQ : (2 : ℚ) * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℚ)
        < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) := by exact_mod_cast hab
    by_contra hle
    push_neg at hle
    have hmul := mul_le_mul_of_nonneg_left hle hNpos.le
    rw [hσ] at habQ
    linarith [habQ, hmul]
  have hv32 : w12f 3 2 = 13 / 9 := by rw [w12f_two (by norm_num)]; norm_num
  have hv52 : w12f 5 2 = 31 / 25 := by rw [w12f_two (by norm_num)]; norm_num
  have hv33 : w12f 3 3 = 40 / 27 := by rw [w12f_three (by norm_num)]; norm_num
  have hv53 : w12f 5 3 = 156 / 125 := by rw [w12f_three (by norm_num)]; norm_num
  have hsup5 : ∀ e : ℕ, w12f 5 e ≤ 5 / 4 := by
    intro e
    have h := w12f_le_sup (p := 5) (by norm_num) (by norm_num) e
    norm_num at h
    exact h
  have hsup11 : ∀ e : ℕ, w12f 11 e ≤ 11 / 10 := by
    intro e
    have h := w12f_le_sup (p := 11) (by norm_num) (by norm_num) e
    norm_num at h
    exact h
  have hsup13 : ∀ e : ℕ, w12f 13 e ≤ 13 / 12 := by
    intro e
    have h := w12f_le_sup (p := 13) (by norm_num) (by norm_num) e
    norm_num at h
    exact h
  rcases hr with rfl | rfl | rfl
  · have hv72 : w12f 7 2 = 57 / 49 := by rw [w12f_two (by norm_num)]; norm_num
    refine w12_excess_aux (r := 7) (by norm_num) (by norm_num) (by norm_num) ha hb hc ?_
    rw [hv32, hv52, hv72]; norm_num
  · have hv112 : w12f 11 2 = 133 / 121 := by rw [w12f_two (by norm_num)]; norm_num
    have ha3 : 3 ≤ a := by
      by_contra hlt
      push_neg at hlt
      have ha2 : a = 2 := by omega
      have hle : w12f 3 a * w12f 5 b * w12f 11 c ≤ 2 := by
        have e1 : w12f 3 a = 13 / 9 := by rw [ha2]; exact hv32
        rw [e1]
        refine le_trans (mul_le_mul
          (mul_le_mul le_rfl (hsup5 b) (w12f_nonneg 5 b) (by norm_num))
          (hsup11 c) (w12f_nonneg 11 c) (by norm_num : (0 : ℚ) ≤ 13 / 9 * (5 / 4))) ?_
        norm_num
      exact (not_le.mpr hI2) hle
    refine w12_excess_aux (r := 11) (by norm_num) (by norm_num) (by norm_num) ha3 hb hc ?_
    rw [hv33, hv52, hv112]; norm_num
  · have hv132 : w12f 13 2 = 183 / 169 := by rw [w12f_two (by norm_num)]; norm_num
    have ha3 : 3 ≤ a := by
      by_contra hlt
      push_neg at hlt
      have ha2 : a = 2 := by omega
      have hle : w12f 3 a * w12f 5 b * w12f 13 c ≤ 2 := by
        have e1 : w12f 3 a = 13 / 9 := by rw [ha2]; exact hv32
        rw [e1]
        refine le_trans (mul_le_mul
          (mul_le_mul le_rfl (hsup5 b) (w12f_nonneg 5 b) (by norm_num))
          (hsup13 c) (w12f_nonneg 13 c) (by norm_num : (0 : ℚ) ≤ 13 / 9 * (5 / 4))) ?_
        norm_num
      exact (not_le.mpr hI2) hle
    by_cases ha4 : 4 ≤ a
    · refine w12_excess_aux (r := 13) (by norm_num) (by norm_num) (by norm_num) ha4 hb hc ?_
      rw [show w12f 3 4 = 121 / 81 from by
        rw [w12f_eq_sum (by norm_num)]; norm_num [Finset.sum_range_succ], hv52, hv132]
      norm_num
    · have haeq : a = 3 := by omega
      have hb3 : 3 ≤ b := by
        by_contra hlt
        push_neg at hlt
        have hb2 : b = 2 := by omega
        have hle : w12f 3 a * w12f 5 b * w12f 13 c ≤ 2 := by
          have e1 : w12f 3 a = 40 / 27 := by rw [haeq]; exact hv33
          have e2 : w12f 5 b = 31 / 25 := by rw [hb2]; exact hv52
          rw [e1, e2]
          refine le_trans (mul_le_mul le_rfl (hsup13 c) (w12f_nonneg 13 c)
            (by norm_num : (0 : ℚ) ≤ 40 / 27 * (31 / 25))) ?_
          norm_num
        exact (not_le.mpr hI2) hle
      refine w12_excess_aux (r := 13) (by norm_num) (by norm_num) (by norm_num)
        (le_of_eq haeq.symm) hb3 hc ?_
      rw [hv33, hv53, hv132]; norm_num

/-! ## 3. Generic full-layer contribution lemma -/

theorem w12_Psi_ge_contrib {A p a d i : ℕ} (hA : A ≠ 0) (hp : p.Prime) (hpA : ¬ p ∣ A)
    (hdA : d ∣ A) (hd0 : d ≠ 0) (hi : i < a) :
    (sigma (d * p ^ i) : ℚ) + ((d * p ^ i : ℕ) : ℚ) * w12Contrib p d (a - i)
      ≤ (Psi (A * p ^ a) (d * p ^ i + 1) : ℚ) := by
  have hp_pos : 0 < p := hp.pos
  have hpd : ¬ p ∣ d := fun h => hpA (dvd_trans h hdA)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  set D := d * p ^ i with hDdef
  have hinv : ∀ {e : ℕ}, e ∣ d → d / (d / e) = e := by
    intro e he
    have he0 : e ≠ 0 := by
      rintro rfl
      simp at he
      exact hd0 he
    have h1 : (d / e) * e = d := Nat.div_mul_cancel he
    have hpos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd hd_pos he) (Nat.pos_of_ne_zero he0)
    calc d / (d / e) = ((d / e) * e) / (d / e) := by rw [h1]
      _ = e := Nat.mul_div_cancel_left e hpos
  set F : Finset (ℕ × ℕ) :=
    (d.divisors ×ˢ Finset.range (a + 1)).filter (fun q => q.1 * p ^ q.2 ≤ D) with hFdef
  have hsub : F.image (fun q => q.1 * p ^ q.2)
      ⊆ (A * p ^ a).divisors.filter (fun e => e ≤ D) := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨⟨e, k⟩, hkF, rfl⟩ := hu
    rw [hFdef, Finset.mem_filter, Finset.mem_product] at hkF
    obtain ⟨⟨he_mem, hk_rng⟩, hkle⟩ := hkF
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, mul_ne_zero hA (pow_ne_zero a hp.ne_zero)⟩, hkle⟩
    have heA : e ∣ A := dvd_trans (Nat.dvd_of_mem_divisors he_mem) hdA
    have hk_le : k ≤ a := by
      rw [Finset.mem_range] at hk_rng; omega
    exact Nat.mul_dvd_mul heA (pow_dvd_pow p hk_le)
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 * p ^ q.2) ↑F := by
    rintro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
    simp only [hFdef, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h1 h2
    have h := mul_pow_inj hp hpd h1.1.1 h2.1.1 heq
    exact Prod.ext h.1 h.2
  have hPsi_le : ∑ u ∈ F.image (fun q => q.1 * p ^ q.2), u ≤ Psi (A * p ^ a) (D + 1) := by
    rw [Psi_eq_sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le x)
  have hsum_image : ∑ u ∈ F.image (fun q => q.1 * p ^ q.2), u
      = ∑ q ∈ F, q.1 * p ^ q.2 := by
    rw [Finset.sum_image hinj]
  have hsumF : ∑ q ∈ F, q.1 * p ^ q.2
      = ∑ k ∈ Finset.range (a + 1),
          ∑ e ∈ d.divisors.filter (fun e => e * p ^ k ≤ D), e * p ^ k := by
    calc ∑ q ∈ F, q.1 * p ^ q.2
        = ∑ q ∈ (d.divisors ×ˢ Finset.range (a + 1)),
            (fun e k => if e * p ^ k ≤ D then e * p ^ k else 0) q.1 q.2 := by
          rw [hFdef, Finset.sum_filter]
      _ = ∑ k ∈ Finset.range (a + 1),
            ∑ e ∈ d.divisors, (if e * p ^ k ≤ D then e * p ^ k else 0) :=
          Finset.sum_product_right' d.divisors (Finset.range (a + 1))
            (fun e k => if e * p ^ k ≤ D then e * p ^ k else 0)
      _ = ∑ k ∈ Finset.range (a + 1),
            ∑ e ∈ d.divisors.filter (fun e => e * p ^ k ≤ D), e * p ^ k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_filter]
  have hfirst : ∑ k ∈ Finset.range (i + 1),
        ∑ e ∈ d.divisors.filter (fun e => e * p ^ k ≤ D), e * p ^ k = sigma D := by
    have hσD : sigma D = sigma d * sigma (p ^ i) := by
      rw [hDdef, sigma_mul_of_coprime]
      exact (coprime_of_prime_not_dvd hp hpd).symm.pow_right i
    rw [hσD, sigma_prime_pow_sum hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ i := by omega
    have hfilter : d.divisors.filter (fun e => e * p ^ k ≤ D) = d.divisors := by
      apply Finset.filter_true_of_mem
      intro e he
      have he_le : e ≤ d := Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_divisors he)
      calc e * p ^ k ≤ d * p ^ i :=
            Nat.mul_le_mul he_le (pow_le_pow_right₀ hp_pos hk_le)
        _ = D := hDdef.symm
    rw [hfilter, ← Finset.sum_mul]
    rfl
  have hsecond : ∑ k ∈ Finset.Ico (i + 1) (a + 1),
        ∑ e ∈ d.divisors.filter (fun e => e * p ^ k ≤ D), e * p ^ k
      = ∑ j ∈ Finset.range (a - i),
          ∑ e ∈ d.divisors.filter (fun e => e * p ^ (j + 1) ≤ d), e * p ^ (i + (j + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range, show a + 1 - (i + 1) = a - i by omega]
    apply Finset.sum_congr rfl
    intro j _
    have hfilter : d.divisors.filter (fun e => e * p ^ (i + 1 + j) ≤ D)
        = d.divisors.filter (fun e => e * p ^ (j + 1) ≤ d) := by
      apply Finset.filter_congr
      intro e _
      show e * p ^ (i + 1 + j) ≤ D ↔ e * p ^ (j + 1) ≤ d
      have hpow : e * p ^ (i + 1 + j) = (e * p ^ (j + 1)) * p ^ i := by
        rw [show i + 1 + j = i + (j + 1) by ring, pow_add]; ring
      rw [hpow, hDdef]
      constructor
      · intro hle
        exact Nat.le_of_mul_le_mul_right hle (pow_pos hp_pos i)
      · intro hle
        exact Nat.mul_le_mul hle le_rfl
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro e _
    rw [show i + 1 + j = i + (j + 1) by ring]
  have htotal_ℕ : sigma D
      + (∑ j ∈ Finset.range (a - i),
          ∑ e ∈ d.divisors.filter (fun e => e * p ^ (j + 1) ≤ d), e * p ^ (i + (j + 1)))
      ≤ Psi (A * p ^ a) (D + 1) := by
    calc sigma D
          + (∑ j ∈ Finset.range (a - i),
              ∑ e ∈ d.divisors.filter (fun e => e * p ^ (j + 1) ≤ d), e * p ^ (i + (j + 1)))
        = ∑ k ∈ Finset.range (a + 1),
            ∑ e ∈ d.divisors.filter (fun e => e * p ^ k ≤ D), e * p ^ k := by
          rw [← hfirst, ← hsecond]
          exact Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ a + 1 by omega)
      _ = ∑ q ∈ F, q.1 * p ^ q.2 := hsumF.symm
      _ = ∑ u ∈ F.image (fun q => q.1 * p ^ q.2), u := hsum_image.symm
      _ ≤ Psi (A * p ^ a) (D + 1) := hPsi_le
  -- Bijection `e ↦ d/e` on divisors, in ℚ.
  have hbij : ∀ m : ℕ,
      ∑ e ∈ d.divisors.filter (fun e => e * p ^ m ≤ d), (e : ℚ)
        = (d : ℚ) * ∑ t ∈ d.divisors.filter (fun t => p ^ m ≤ t), (1 / (t : ℚ)) := by
    intro m
    have himage : (d.divisors.filter (fun e => e * p ^ m ≤ d)).image (fun e => d / e)
        = d.divisors.filter (fun t => p ^ m ≤ t) := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨he_mem, he_le⟩, rfl⟩
        have he_dvd : e ∣ d := Nat.dvd_of_mem_divisors he_mem
        have he0 : e ≠ 0 := by
          rintro rfl
          simp at he_dvd
          exact hd0 he_dvd
        refine ⟨?_, ?_⟩
        · rw [Nat.mem_divisors]
          exact ⟨⟨e, (Nat.div_mul_cancel he_dvd).symm⟩, hd0⟩
        · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero he0), mul_comm]
          exact he_le
      · rintro ⟨ht_mem, ht_le⟩
        have ht_dvd : t ∣ d := Nat.dvd_of_mem_divisors ht_mem
        have ht0 : t ≠ 0 := by
          rintro rfl
          simp at ht_dvd
          exact hd0 ht_dvd
        refine ⟨d / t, ⟨?_, ?_⟩, hinv ht_dvd⟩
        · rw [Nat.mem_divisors]
          exact ⟨⟨t, (Nat.div_mul_cancel ht_dvd).symm⟩, hd0⟩
        · have hpos : 0 < d / t :=
            Nat.div_pos (Nat.le_of_dvd hd_pos ht_dvd) (Nat.pos_of_ne_zero ht0)
          rw [mul_comm, ← Nat.le_div_iff_mul_le hpos, hinv ht_dvd]
          exact ht_le
    have hinj2 : Set.InjOn (fun e => d / e)
        ↑(d.divisors.filter (fun e => e * p ^ m ≤ d)) := by
      intro e1 h1 e2 h2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have hEq' : d / e1 = d / e2 := hEq
      calc e1 = d / (d / e1) := (hinv (Nat.dvd_of_mem_divisors h1.1)).symm
        _ = d / (d / e2) := by rw [hEq']
        _ = e2 := hinv (Nat.dvd_of_mem_divisors h2.1)
    calc ∑ e ∈ d.divisors.filter (fun e => e * p ^ m ≤ d), (e : ℚ)
        = ∑ e ∈ d.divisors.filter (fun e => e * p ^ m ≤ d), ((d : ℚ) / ((d / e : ℕ) : ℚ)) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.mem_filter] at he
          have he_dvd : e ∣ d := Nat.dvd_of_mem_divisors he.1
          have he0 : e ≠ 0 := by
            rintro rfl
            simp at he_dvd
            exact hd0 he_dvd
          have h1 : ((d / e : ℕ) : ℚ) * (e : ℚ) = (d : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel he_dvd
          have h2 : ((d / e : ℕ) : ℚ) ≠ 0 := by
            have hpos : 0 < d / e :=
              Nat.div_pos (Nat.le_of_dvd hd_pos he_dvd) (Nat.pos_of_ne_zero he0)
            exact_mod_cast (Nat.ne_of_gt hpos)
          field_simp [h2]
          linarith [h1]
      _ = ∑ t ∈ (d.divisors.filter (fun e => e * p ^ m ≤ d)).image (fun e => d / e),
            ((d : ℚ) / (t : ℚ)) := by
          rw [Finset.sum_image hinj2]
      _ = ∑ t ∈ d.divisors.filter (fun t => p ^ m ≤ t), ((d : ℚ) / (t : ℚ)) := by
          rw [himage]
      _ = (d : ℚ) * ∑ t ∈ d.divisors.filter (fun t => p ^ m ≤ t), (1 / (t : ℚ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [div_eq_mul_one_div]
  have hcontrib_eq : ((∑ j ∈ Finset.range (a - i),
          ∑ e ∈ d.divisors.filter (fun e => e * p ^ (j + 1) ≤ d),
            e * p ^ (i + (j + 1)) : ℕ) : ℚ)
      = ((d * p ^ i : ℕ) : ℚ) * w12Contrib p d (a - i) := by
    calc ((∑ j ∈ Finset.range (a - i),
            ∑ e ∈ d.divisors.filter (fun e => e * p ^ (j + 1) ≤ d),
              e * p ^ (i + (j + 1)) : ℕ) : ℚ)
        = ((d * p ^ i : ℕ) : ℚ)
            * ∑ j ∈ Finset.range (a - i),
                ∑ t ∈ d.divisors.filter (fun t => p ^ (j + 1) ≤ t), (p : ℚ) ^ (j + 1) / (t : ℚ) := by
          push_cast
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          calc ∑ e ∈ d.divisors.filter (fun e => e * p ^ (j + 1) ≤ d),
                (e : ℚ) * (p : ℚ) ^ (i + (j + 1))
              = (∑ e ∈ d.divisors.filter (fun e => e * p ^ (j + 1) ≤ d), (e : ℚ))
                * (p : ℚ) ^ (i + (j + 1)) := by rw [Finset.sum_mul]
            _ = (((d : ℚ)
                  * ∑ t ∈ d.divisors.filter (fun t => p ^ (j + 1) ≤ t), (1 / (t : ℚ)))
                * (p : ℚ) ^ (i + (j + 1))) := by rw [hbij (j + 1)]
            _ = ∑ t ∈ d.divisors.filter (fun t => p ^ (j + 1) ≤ t),
                  ((d : ℚ) * (p : ℚ) ^ i) * ((p : ℚ) ^ (j + 1) / (t : ℚ)) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro t _
                rw [pow_add]
                ring
            _ = ((d : ℚ) * (p : ℚ) ^ i)
                  * ∑ t ∈ d.divisors.filter (fun t => p ^ (j + 1) ≤ t),
                      (p : ℚ) ^ (j + 1) / (t : ℚ) := by rw [Finset.mul_sum]
      _ = ((d * p ^ i : ℕ) : ℚ) * w12Contrib p d (a - i) := by
          congr 1
          rw [Finset.sum_comm' (s := Finset.range (a - i))
            (t := fun j => d.divisors.filter (fun t => p ^ (j + 1) ≤ t))
            (t' := d.divisors)
            (s' := fun t => (Finset.range (a - i)).filter (fun j => p ^ (j + 1) ≤ t))
            (fun j t => by
              simp only [Finset.mem_filter, Finset.mem_range]
              tauto)]
          unfold w12Contrib
          apply Finset.sum_congr rfl
          intro t ht
          rw [Nat.mem_divisors] at ht
          have ht0 : t ≠ 0 := by
            rintro rfl
            simp at ht
          have hset : (Finset.range (a - i)).filter (fun j => p ^ (j + 1) ≤ t)
              = Finset.range (min (Nat.log p t) (a - i)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            rw [← Nat.le_log_iff_pow_le hp.one_lt ht0]
            omega
          rw [hset, ← Finset.sum_div]
          simp only [w12G, Nat.cast_sum, Nat.cast_pow]
  have htotalQ : (sigma D : ℚ)
      + ((∑ j ∈ Finset.range (a - i),
          ∑ e ∈ d.divisors.filter (fun e => e * p ^ (j + 1) ≤ d),
            e * p ^ (i + (j + 1)) : ℕ) : ℚ)
      ≤ (Psi (A * p ^ a) (D + 1) : ℚ) := by
    exact_mod_cast htotal_ℕ
  rw [hcontrib_eq] at htotalQ
  exact htotalQ

/-! ## 4. Divisor form in the triple, the bracket, and assembly -/

theorem w12_dvd_triple {a b c r D : ℕ} (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hD : D ∣ 3 ^ a * 5 ^ b * r ^ c) (hD0 : D ≠ 0) :
    ∃ x y z : ℕ, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ D = 3 ^ x * 5 ^ y * r ^ z := by
  have hrp : r.Prime := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr3 : r ≠ 3 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr5 : r ≠ 5 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hN0 : (3 ^ a * 5 ^ b * r ^ c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero a (by norm_num)) (pow_ne_zero b (by norm_num)))
      (pow_ne_zero c hrp.ne_zero)
  have hpsupp : ∀ p : ℕ, p.Prime → p ∣ D → p = 3 ∨ p = 5 ∨ p = r := by
    intro p hp hpd
    have hpdvd : p ∣ 3 ^ a * 5 ^ b * r ^ c := dvd_trans hpd hD
    rcases (hp.dvd_mul.mp hpdvd) with h | h
    · rcases (hp.dvd_mul.mp h) with h1 | h1
      · have hd3 : p ∣ 3 := hp.dvd_of_dvd_pow h1
        rcases (Nat.dvd_prime (by norm_num)).mp hd3 with e | e
        · exact absurd e hp.ne_one
        · exact Or.inl e
      · have hd5 : p ∣ 5 := hp.dvd_of_dvd_pow h1
        rcases (Nat.dvd_prime (by norm_num)).mp hd5 with e | e
        · exact absurd e hp.ne_one
        · exact Or.inr (Or.inl e)
    · have hdr : p ∣ r := hp.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime hrp).mp hdr with e | e
      · exact absurd e hp.ne_one
      · exact Or.inr (Or.inr e)
  have hfactN : ∀ (aa bb cc p : ℕ), (3 ^ aa * 5 ^ bb * r ^ cc).factorization p
      = (if p = 3 then aa else if p = 5 then bb else if p = r then cc else 0) := by
    intro aa bb cc p
    have h35 : ((3 ^ aa * 5 ^ bb : ℕ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero aa (by norm_num)) (pow_ne_zero bb (by norm_num))
    have hrc : (r ^ cc) ≠ 0 := pow_ne_zero cc hrp.ne_zero
    have h3n : (3 ^ aa : ℕ) ≠ 0 := pow_ne_zero aa (by norm_num)
    have h5n : (5 ^ bb : ℕ) ≠ 0 := pow_ne_zero bb (by norm_num)
    have hr3' : (3 : ℕ) ≠ r := Ne.symm hr3
    have hr5' : (5 : ℕ) ≠ r := Ne.symm hr5
    simp only [Nat.factorization_mul h35 hrc, Nat.factorization_mul h3n h5n,
      Nat.factorization_pow, (by norm_num : Nat.Prime 3).factorization,
      (by norm_num : Nat.Prime 5).factorization, hrp.factorization,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h3 : p = 3 <;> by_cases h5 : p = 5 <;> by_cases hrr : p = r <;>
      simp [h3, h5, hrr, hr3, hr5, hr3', hr5', eq_comm] <;> intro hrrp <;>
        exact absurd hrrp.symm hrr
  have hfact_le : ∀ p : ℕ, D.factorization p ≤ (3 ^ a * 5 ^ b * r ^ c).factorization p :=
    (Nat.factorization_le_iff_dvd hD0 hN0).mpr hD
  refine ⟨D.factorization 3, D.factorization 5, D.factorization r, ?_, ?_, ?_, ?_⟩
  · have h := hfact_le 3
    rw [hfactN] at h
    simpa using h
  · have h := hfact_le 5
    rw [hfactN] at h
    simpa using h
  · have h := hfact_le r
    rw [hfactN] at h
    simpa [hr3, hr5] using h
  · have hsupp : D.factorization.support ⊆ ({3, 5, r} : Finset ℕ) := by
      intro p hp
      rw [Nat.support_factorization] at hp
      obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
      rcases hpsupp p hpprime hpdvd with e | e | e <;> simp [e]
    have hprod := Finsupp.prod_of_support_subset D.factorization hsupp
      (fun p e => p ^ e) (fun i _ => by simp)
    rw [Nat.factorization_prod_pow_eq_self hD0] at hprod
    have h3mem : (3 : ℕ) ∉ ({5, r} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push_neg
      exact ⟨by norm_num, fun h => hr3 h.symm⟩
    have h5mem : (5 : ℕ) ∉ ({r} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      exact fun h => hr5 h.symm
    calc D = ∏ p ∈ ({3, 5, r} : Finset ℕ), p ^ (D.factorization p) := hprod
      _ = 3 ^ (D.factorization 3) * (5 ^ (D.factorization 5) * r ^ (D.factorization r)) := by
          rw [Finset.prod_insert h3mem, Finset.prod_insert h5mem, Finset.prod_singleton]
      _ = 3 ^ (D.factorization 3) * 5 ^ (D.factorization 5) * r ^ (D.factorization r) :=
          (mul_assoc _ _ _).symm

/-- The `D > 276` bracket: some strict prime's contribution closes the
deficit `2D + 47 − σ(D)`. Proved by level-pattern analysis in the math note
**⚠ AUDIT 2026-12-27: FALSE AS STATED (missing 2<=a,b,c and 276<D; counterexample at D=49). Corrected w14Bracket in FamCondFull.lean (proved). w12_famCond_of_bracket is vacuous. Header correction above applies.**
(`wave12_03_famslack.md`, scripts `wave12_03_patterns*.py`). -/
def w12Bracket : Prop :=
  ∀ (r a b c x y z : ℕ), (r = 7 ∨ r = 11 ∨ r = 13) → x ≤ a → y ≤ b → z ≤ c →
    (x < a ∨ y < b ∨ z < c) →
    ∃ p d A aa i : ℕ, p.Prime ∧ ¬ p ∣ A ∧ A ≠ 0 ∧ d ∣ A ∧ d ≠ 0 ∧ i < aa ∧
      ((p = 3 ∧ d = 5 ^ y * r ^ z ∧ A = 5 ^ b * r ^ c ∧ aa = a ∧ i = x) ∨
       (p = 5 ∧ d = 3 ^ x * r ^ z ∧ A = 3 ^ a * r ^ c ∧ aa = b ∧ i = y) ∨
       (p = r ∧ d = 3 ^ x * 5 ^ y ∧ A = 3 ^ a * 5 ^ b ∧ aa = c ∧ i = z)) ∧
      (47 : ℚ) ≤ ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ)
        * (w12f 3 x * w12f 5 y * w12f r z - 2 + w12Contrib p d (aa - i))

theorem w12_slack71_of_bracket (hB : w12Bracket) {a b c r D : ℕ}
    (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hDmem : D ∈ (3 ^ a * 5 ^ b * r ^ c).properDivisors) (h47 : 47 < D) :
    71 ≤ slack (3 ^ a * 5 ^ b * r ^ c) D := by
  have hrp : r.Prime := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr3 : r ≠ 3 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr5 : r ≠ 5 := by rcases hr with rfl | rfl | rfl <;> norm_num
  obtain ⟨hDdvd, hDlt⟩ := Nat.mem_properDivisors.mp hDmem
  have hNpos : 0 < 3 ^ a * 5 ^ b * r ^ c :=
    mul_pos (mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)) (pow_pos hrp.pos c)
  have hD0 : D ≠ 0 := by
    rintro rfl
    simp at hDdvd
    omega
  obtain ⟨x, y, z, hxa, hyb, hzc, hDform⟩ := w12_dvd_triple hr hDdvd hD0
  have hstrict : x < a ∨ y < b ∨ z < c := by
    by_contra h
    push_neg at h
    obtain ⟨h1, h2, h3⟩ := h
    have ex : x = a := le_antisymm hxa h1
    have ey : y = b := le_antisymm hyb h2
    have ez : z = c := le_antisymm hzc h3
    rw [hDform, ex, ey, ez] at hDlt
    exact lt_irrefl _ hDlt
  obtain ⟨p, d, A, aa, i, hpp, hpA, hA0, hdA, hd0, hiaa, hcase, hineq⟩ :=
    hB r a b c x y z hr hxa hyb hzc hstrict
  have hσ := w12_sigma_triple hrp hr3 hr5 (x := x) (y := y) (z := z)
  have hΨ : (sigma (3 ^ x * 5 ^ y * r ^ z) : ℚ)
      + ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ) * w12Contrib p d (aa - i)
      ≤ (Psi (3 ^ a * 5 ^ b * r ^ c) (3 ^ x * 5 ^ y * r ^ z + 1) : ℚ) := by
    rcases hcase with ⟨hp_eq, hd_eq, hA_eq, haa_eq, hi_eq⟩
      | ⟨hp_eq, hd_eq, hA_eq, haa_eq, hi_eq⟩ | ⟨hp_eq, hd_eq, hA_eq, haa_eq, hi_eq⟩
    · have hg := w12_Psi_ge_contrib (A := A) (p := p) (a := aa) (d := d) (i := i)
        hA0 hpp hpA hdA hd0 hiaa
      rw [hp_eq, hd_eq, hA_eq, haa_eq, hi_eq] at hg
      rw [hp_eq, hd_eq, haa_eq, hi_eq]
      have e1 : (5 ^ y * r ^ z) * 3 ^ x = 3 ^ x * 5 ^ y * r ^ z := by ring
      have e2 : (5 ^ b * r ^ c) * 3 ^ a = 3 ^ a * 5 ^ b * r ^ c := by ring
      rw [e1, e2] at hg
      exact hg
    · have hg := w12_Psi_ge_contrib (A := A) (p := p) (a := aa) (d := d) (i := i)
        hA0 hpp hpA hdA hd0 hiaa
      rw [hp_eq, hd_eq, hA_eq, haa_eq, hi_eq] at hg
      rw [hp_eq, hd_eq, haa_eq, hi_eq]
      have e1 : (3 ^ x * r ^ z) * 5 ^ y = 3 ^ x * 5 ^ y * r ^ z := by ring
      have e2 : (3 ^ a * r ^ c) * 5 ^ b = 3 ^ a * 5 ^ b * r ^ c := by ring
      rw [e1, e2] at hg
      exact hg
    · have hg := w12_Psi_ge_contrib (A := A) (p := p) (a := aa) (d := d) (i := i)
        hA0 hpp hpA hdA hd0 hiaa
      rw [hp_eq, hd_eq, hA_eq, haa_eq, hi_eq] at hg
      rw [hp_eq, hd_eq, haa_eq, hi_eq]
      have e1 : (3 ^ x * 5 ^ y) * r ^ z = 3 ^ x * 5 ^ y * r ^ z := by ring
      have e2 : (3 ^ a * 5 ^ b) * r ^ c = 3 ^ a * 5 ^ b * r ^ c := by ring
      rw [e1, e2] at hg
      exact hg
  have hΨ2 : 2 * ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ) + 47
      ≤ (Psi (3 ^ a * 5 ^ b * r ^ c) (3 ^ x * 5 ^ y * r ^ z + 1) : ℚ) := by
    rw [hσ] at hΨ
    linarith [hΨ, hineq]
  have hℕ : 2 * (3 ^ x * 5 ^ y * r ^ z) + 47
      ≤ Psi (3 ^ a * 5 ^ b * r ^ c) (3 ^ x * 5 ^ y * r ^ z + 1) := by
    exact_mod_cast hΨ2
  rw [hDform]
  have hZ : (2 : ℤ) * ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℤ) + 47
      ≤ ((Psi (3 ^ a * 5 ^ b * r ^ c) (3 ^ x * 5 ^ y * r ^ z + 1) : ℕ) : ℤ) := by
    exact_mod_cast hℕ
  unfold slack
  linarith [hZ]

/-- **`w8FamCond` modulo the bracket.** -/
theorem w12_famCond_of_bracket (hB : w12Bracket) : w8FamCond := by
  intro a b c r ha hb hc hr hab
  constructor
  · intro D hDmem h47
    obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hDmem
    by_cases h276 : D ≤ 276
    · exact w12_slack71_triple_le276 hr hab hDdvd h47 h276
    · exact w12_slack71_of_bracket hB hr hDmem h47
  · exact w12_excess_triple ha hb hc hr hab

end Erdos470
