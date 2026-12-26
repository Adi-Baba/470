import Erdos470.FamSlackBracket
import Mathlib.Tactic

/-!
# Wave-14 W14-F: discharge H10 `w8FamCond` unconditionally

`w12Bracket` (integrated `FamSlackBracket.lean:639`) as stated is **false**:
it has no `D > 276` hypothesis and no `2 ≤ a,b,c`, so it demands the bracket
inequality also for `D ≤ 276`, where the integrated assembly instead uses
Cap276. Counterexample (exact, `wave14_06_replica.py` §A/B): `r=7`,
`(a,b,c)=(2,2,2)`, `(x,y,z)=(0,0,2)`, `D=49`: the best strict prime (`p=5`)
gives `D*(I(D)-2+C_5) = 24 < 47`; in fact 807 of 5103 tuples with exponents
`≤ 4` fail for every valid `p`, all with `D ≤ 276`.

So we prove the corrected bracket `w14Bracket`: same statement plus
`2 ≤ a,b,c` and `276 < D`. Proof by level patterns `l_p = min(x_p, 3)`:

* lower bounds monotone: `I(D) ≥ Π f_p(l_p)`, and for the chosen strict prime
  `p`, `C_p ≥ C_p^lb` at level exponents with `A_min = 2 if l_p = 0 else 1`
  (lemma `w14CLB2_le_contrib`);
* choose `p` maximising `C_p^lb` over the actual strict set `S`
  (`Finset.exists_max_image`); `S` contains every forced prime (`l_p ≤ 1`
  implies `x_p ≤ 1 < 2 ≤ a_p`);
* finite checker `w14_patterns` (kernel `decide`, all-ℕ/ℤ form because
  `Rat` arithmetic does not kernel-reduce): for every pattern, `S`, argmax
  `i`: vacuous (`D = Dmin ≤ 276`, excluded by `D > 276`) or
  `276 * B_i ≥ 47` or `Dmin * B_i ≥ 47`, where
  `B_i = Π f_p(l_p) - 2 + C_i^lb`. Verified in python first (544 instances,
  §C of the replica script).

Then `w14_w8FamCond : w8FamCond` unconditional via the integrated
`w12_Psi_ge_contrib` machinery (copied assembly `w14_slack71_of_bracket`).
-/

set_option maxRecDepth 8192

namespace Erdos470

/-! ## 0. Definitions (kernel-computable patterns) -/

/-- `A_min` at level `l`: layers `a_p - x_p` are `>= 2` if `l = 0`
(`x_p = 0`, `a_p >= 2`), else `>= 1` (strict). -/
def w14Amin (l : ℕ) : ℕ := if l = 0 then 2 else 1

/-- `σ(p^e) = ∑_{k≤e} p^k` (nat). -/
def w14Spow (p e : ℕ) : ℕ := ∑ k ∈ Finset.range (e + 1), p ^ k

/-- `G_p(min(log_p t, A))` as a `j`-sum (kernel-computable form). -/
def w14Gterm (p t A : ℕ) : ℕ :=
  ∑ j ∈ Finset.range A, if p ^ (j + 1) ≤ t then p ^ (j + 1) else 0

/-- `C_lb(p)` over the other two primes, at exponent bounds `e1, e2` (ℚ). -/
def w14CLB2 (p q1 e1 q2 e2 A : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (e1 + 1), ∑ j ∈ Finset.range (e2 + 1),
    (w14Gterm p (q1 ^ i * q2 ^ j) A : ℚ) / ((q1 ^ i * q2 ^ j : ℕ) : ℚ)

/-- `C_lb` (ℚ) for prime index `i` (`0`: `p=3`, `1`: `p=5`, `2`: `p=r`). -/
def w14CLB (r l1 l2 l3 i : ℕ) : ℚ :=
  match i with
  | 0 => w14CLB2 3 5 l2 r l3 (w14Amin l1)
  | 1 => w14CLB2 5 3 l1 r l3 (w14Amin l2)
  | _ => w14CLB2 r 3 l1 5 l2 (w14Amin l3)

/-- Numerator of `C_lb` over common denominator `d_lb` (nat, for `decide`). -/
def w14CLB2num (p q1 e1 q2 e2 A : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (e1 + 1), ∑ j ∈ Finset.range (e2 + 1),
    w14Gterm p (q1 ^ i * q2 ^ j) A * ((q1 ^ e1 * q2 ^ e2) / (q1 ^ i * q2 ^ j))

/-- `C_lb` numerator for prime index `i`. -/
def w14CLBnum (r l1 l2 l3 i : ℕ) : ℕ :=
  match i with
  | 0 => w14CLB2num 3 5 l2 r l3 (w14Amin l1)
  | 1 => w14CLB2num 5 3 l1 r l3 (w14Amin l2)
  | _ => w14CLB2num r 3 l1 5 l2 (w14Amin l3)

/-- Common denominator `d_lb` of `C_lb` for prime index `i`. -/
def w14CLBden (r l1 l2 l3 i : ℕ) : ℕ :=
  match i with
  | 0 => 5 ^ l2 * r ^ l3
  | 1 => 3 ^ l1 * r ^ l3
  | _ => 3 ^ l1 * 5 ^ l2

/-- Level of prime index `j`. -/
def w14Lev (l1 l2 l3 j : ℕ) : ℕ :=
  match j with
  | 0 => l1
  | 1 => l2
  | _ => l3

/-- `Dmin = 3^l1 * 5^l2 * r^l3 ≤ D`. -/
def w14Dmin (r l1 l2 l3 : ℕ) : ℕ := 3 ^ l1 * 5 ^ l2 * r ^ l3

/-- Numerator of `Π f_p(l_p)` over `Dmin` (nat): `Π σ(p^{l_p})`. -/
def w14FlbNum (r l1 l2 l3 : ℕ) : ℕ :=
  w14Spow 3 l1 * w14Spow 5 l2 * w14Spow r l3

/-- `B_i * Dmin` as an integer. -/
def w14Bnum (r l1 l2 l3 i : ℕ) : ℤ :=
  (w14FlbNum r l1 l2 l3 : ℤ) - 2 * (w14Dmin r l1 l2 l3 : ℤ)
    + (w14CLBnum r l1 l2 l3 i : ℤ)
      * ((w14Dmin r l1 l2 l3 / w14CLBden r l1 l2 l3 i : ℕ) : ℤ)

/-- Cross-multiplied `C_lb(j) ≤ C_lb(i)` in ℕ. -/
def w14CLBle (r l1 l2 l3 j i : ℕ) : Prop :=
  w14CLBnum r l1 l2 l3 j * w14CLBden r l1 l2 l3 i
    ≤ w14CLBnum r l1 l2 l3 i * w14CLBden r l1 l2 l3 j

instance (r l1 l2 l3 j i : ℕ) : Decidable (w14CLBle r l1 l2 l3 j i) := by
  unfold w14CLBle
  infer_instance

/-- Pattern bound in ℤ: `47*Dmin ≤ 276*Bnum` or `47 ≤ Bnum`. -/
def w14BndZ (r l1 l2 l3 i : ℕ) : Prop :=
  (47 : ℤ) * (w14Dmin r l1 l2 l3 : ℤ) ≤ 276 * w14Bnum r l1 l2 l3 i ∨
    (47 : ℤ) ≤ w14Bnum r l1 l2 l3 i

instance (r l1 l2 l3 i : ℕ) : Decidable (w14BndZ r l1 l2 l3 i) := by
  unfold w14BndZ
  infer_instance

/-- Strictness at prime index `i`, as a Bool (for the strict set `S`). -/
def w14StrictB (a b c x y z i : ℕ) : Bool :=
  match i with
  | 0 => decide (x < a)
  | 1 => decide (y < b)
  | _ => decide (z < c)

/-! ## 1. The finite checker (kernel decide over ℕ/ℤ) -/

/-- **Finite pattern check.** For every `r ∈ {7,11,13}`, level pattern
`l ∈ {0,1,2,3}^3`, strict set `S ⊆ {0,1,2}` containing all forced primes
(`l_p ≤ 1`), and argmax `i` of `C_lb` over `S`: either the pattern is
vacuous (all levels `< 3` and `Dmin ≤ 276`, so `D = Dmin ≤ 276`), or
`276 * B_i ≥ 47` or `Dmin * B_i ≥ 47` (in ℤ cross-multiplied form). -/
theorem w14_patterns : ∀ r ∈ ({7, 11, 13} : Finset ℕ),
    ∀ l1 ∈ Finset.range 4, ∀ l2 ∈ Finset.range 4, ∀ l3 ∈ Finset.range 4,
    ∀ S ∈ Finset.powerset (Finset.range 3), ∀ i ∈ Finset.range 3,
    (i ∈ S ∧ (∀ j ∈ S, w14CLBle r l1 l2 l3 j i) ∧
      (∀ j ∈ Finset.range 3, w14Lev l1 l2 l3 j ≤ 1 → j ∈ S)) →
    ((l1 < 3 ∧ l2 < 3 ∧ l3 < 3 ∧ w14Dmin r l1 l2 l3 ≤ 276) ∨
      w14BndZ r l1 l2 l3 i) := by
  decide

/-! ## 2. Monotonicity bridges (ℚ side) -/

theorem w14Gterm_eq {p : ℕ} (hp : p.Prime) {t A : ℕ} (ht0 : t ≠ 0) :
    w14Gterm p t A = w12G p (min (Nat.log p t) A) := by
  have hset : (Finset.range A).filter (fun j => p ^ (j + 1) ≤ t)
      = Finset.range (min (Nat.log p t) A) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [← Nat.le_log_iff_pow_le hp.one_lt ht0]
    omega
  unfold w14Gterm w12G
  rw [← Finset.sum_filter, hset]

theorem w14G_mono {p m n : ℕ} (h : m ≤ n) : w12G p m ≤ w12G p n := by
  unfold w12G
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hx) h)
  · intro x _ _
    positivity

/-- `pow` injectivity in the exponent, for base `≥ 2`. -/
theorem w14pow_inj {q i j : ℕ} (hq : 2 ≤ q) (h : q ^ i = q ^ j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exfalso
    have hlt' : q ^ i < q ^ j := pow_lt_pow_right₀ (by omega) hlt
    omega
  · exact heq
  · exfalso
    have hlt' : q ^ j < q ^ i := pow_lt_pow_right₀ (by omega) hgt
    omega

/-- Level contribution `C_lb` (ℚ) is below the true contribution. -/
theorem w14CLB2_le_contrib {p q1 q2 e1 e2 d A1 A2 : ℕ}
    (hp : p.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime) (hne : q1 ≠ q2)
    (hdvd : q1 ^ e1 * q2 ^ e2 ∣ d) (hd0 : d ≠ 0) (hA : A1 ≤ A2) :
    w14CLB2 p q1 e1 q2 e2 A1 ≤ w12Contrib p d A2 := by
  have hG : ∀ t : ℕ, t ≠ 0 →
      (w14Gterm p t A1 : ℚ) / (t : ℚ) ≤ (w14Gterm p t A2 : ℚ) / (t : ℚ) := by
    intro t ht0
    have ht : (0 : ℚ) < (t : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
    rw [div_le_div_iff_of_pos_right ht]
    rw [w14Gterm_eq hp ht0, w14Gterm_eq hp ht0]
    exact_mod_cast w14G_mono (min_le_min le_rfl hA)
  have step1 : w14CLB2 p q1 e1 q2 e2 A1 ≤ w14CLB2 p q1 e1 q2 e2 A2 := by
    unfold w14CLB2
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply hG
    exact mul_ne_zero (pow_ne_zero _ hq1.ne_zero) (pow_ne_zero _ hq2.ne_zero)
  refine le_trans step1 ?_
  -- double sum = sum over image of exponent pairs ≤ sum over divisors of d
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q1 ^ q.1 * q2 ^ q.2)
      ↑(Finset.range (e1 + 1) ×ˢ Finset.range (e2 + 1)) := by
    rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
    simp only [Finset.coe_product, Finset.mem_range, Set.mem_prod, Finset.coe_range,
      Set.mem_Iio] at h1 h2
    have hA1 : q1 ^ i1 ∈ (q1 ^ e1).divisors := by
      rw [Nat.mem_divisors]
      exact ⟨pow_dvd_pow q1 (by omega), pow_ne_zero _ hq1.ne_zero⟩
    have hA2 : q1 ^ i2 ∈ (q1 ^ e1).divisors := by
      rw [Nat.mem_divisors]
      exact ⟨pow_dvd_pow q1 (by omega), pow_ne_zero _ hq1.ne_zero⟩
    have hpA : ¬ q2 ∣ q1 ^ e1 := by
      intro hd
      have hd1 : q2 ∣ q1 := hq2.dvd_of_dvd_pow hd
      rcases (Nat.dvd_prime hq1).mp hd1 with h | h
      · exact hq2.ne_one h
      · exact hne h.symm
    have hmul := mul_pow_inj hq2 hpA hA1 hA2 heq
    obtain ⟨hpow, hj⟩ := hmul
    have hi : i1 = i2 := w14pow_inj hq1.two_le hpow
    exact Prod.ext hi hj
  have hsub : (Finset.range (e1 + 1) ×ˢ Finset.range (e2 + 1)).image
        (fun q : ℕ × ℕ => q1 ^ q.1 * q2 ^ q.2)
      ⊆ d.divisors := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨⟨i, j⟩, hmem, rfl⟩ := ht
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
    rw [Nat.mem_divisors]
    refine ⟨?_, hd0⟩
    exact dvd_trans (Nat.mul_dvd_mul (pow_dvd_pow q1 (by omega))
      (pow_dvd_pow q2 (by omega))) hdvd
  have hsum_image : ∑ t ∈ (Finset.range (e1 + 1) ×ˢ Finset.range (e2 + 1)).image
        (fun q : ℕ × ℕ => q1 ^ q.1 * q2 ^ q.2),
        (w14Gterm p t A2 : ℚ) / (t : ℚ)
      = ∑ q ∈ (Finset.range (e1 + 1) ×ˢ Finset.range (e2 + 1)),
          (w14Gterm p (q1 ^ q.1 * q2 ^ q.2) A2 : ℚ) / ((q1 ^ q.1 * q2 ^ q.2 : ℕ) : ℚ) := by
    rw [Finset.sum_image hinj]
  have hprod : (∑ q ∈ (Finset.range (e1 + 1) ×ˢ Finset.range (e2 + 1)),
        (w14Gterm p (q1 ^ q.1 * q2 ^ q.2) A2 : ℚ) / ((q1 ^ q.1 * q2 ^ q.2 : ℕ) : ℚ))
      = w14CLB2 p q1 e1 q2 e2 A2 := by
    unfold w14CLB2
    exact Finset.sum_product' _ _
      (fun i j => (w14Gterm p (q1 ^ i * q2 ^ j) A2 : ℚ)
        / ((q1 ^ i * q2 ^ j : ℕ) : ℚ))
  have hcontrib : w12Contrib p d A2
      = ∑ t ∈ d.divisors, (w14Gterm p t A2 : ℚ) / (t : ℚ) := by
    unfold w12Contrib
    apply Finset.sum_congr rfl
    intro t ht
    rw [Nat.mem_divisors] at ht
    rw [w14Gterm_eq hp (by
      rintro rfl
      simp at ht)]
  rw [hcontrib]
  calc w14CLB2 p q1 e1 q2 e2 A2
      = ∑ q ∈ (Finset.range (e1 + 1) ×ˢ Finset.range (e2 + 1)),
          (w14Gterm p (q1 ^ q.1 * q2 ^ q.2) A2 : ℚ)
            / ((q1 ^ q.1 * q2 ^ q.2 : ℕ) : ℚ) := hprod.symm
    _ = ∑ t ∈ (Finset.range (e1 + 1) ×ˢ Finset.range (e2 + 1)).image
          (fun q : ℕ × ℕ => q1 ^ q.1 * q2 ^ q.2),
          (w14Gterm p t A2 : ℚ) / (t : ℚ) := hsum_image.symm
    _ ≤ ∑ t ∈ d.divisors, (w14Gterm p t A2 : ℚ) / (t : ℚ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro t _ _
        exact div_nonneg (by positivity) (by positivity)

/-! ## 3. Bridges between the ℚ quantities and the ℕ/ℤ checker -/

theorem w14term_eq {G t d : ℕ} (ht : t ∣ d) (ht0 : t ≠ 0) (hd0 : d ≠ 0) :
    (G : ℚ) / (t : ℚ) = ((G * (d / t) : ℕ) : ℚ) / (d : ℚ) := by
  have hdt0 : ((d / t : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < d / t :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) ht)
        (Nat.pos_of_ne_zero ht0)
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
  have hden : ((t : ℕ) : ℚ) * ((d / t : ℕ) : ℚ) = ((d : ℕ) : ℚ) := by
    exact_mod_cast (show t * (d / t) = d by
      rw [mul_comm]; exact Nat.div_mul_cancel ht)
  calc (G : ℚ) / (t : ℚ)
      = ((G : ℚ) * ((d / t : ℕ) : ℚ)) / ((t : ℚ) * ((d / t : ℕ) : ℚ)) :=
        (mul_div_mul_right _ _ hdt0).symm
    _ = ((G * (d / t) : ℕ) : ℚ) / (d : ℚ) := by
        push_cast
        rw [hden]

theorem w14CLB2_eq_num {p q1 q2 e1 e2 A : ℕ} (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) :
    w14CLB2 p q1 e1 q2 e2 A
      = (w14CLB2num p q1 e1 q2 e2 A : ℚ) / ((q1 ^ e1 * q2 ^ e2 : ℕ) : ℚ) := by
  unfold w14CLB2 w14CLB2num
  simp only [Nat.cast_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  apply w14term_eq
  · exact Nat.mul_dvd_mul (pow_dvd_pow q1 (by omega)) (pow_dvd_pow q2 (by omega))
  · exact mul_ne_zero (pow_ne_zero _ hq1) (pow_ne_zero _ hq2)
  · exact mul_ne_zero (pow_ne_zero _ hq1) (pow_ne_zero _ hq2)

theorem w14CLB_eq_num {r : ℕ} (hr0 : r ≠ 0) (l1 l2 l3 i : ℕ) :
    w14CLB r l1 l2 l3 i
      = (w14CLBnum r l1 l2 l3 i : ℚ) / (w14CLBden r l1 l2 l3 i : ℚ) := by
  rcases i with _ | _ | i
  · simp only [w14CLB, w14CLBnum, w14CLBden]
    exact w14CLB2_eq_num (by norm_num) hr0
  · simp only [w14CLB, w14CLBnum, w14CLBden]
    exact w14CLB2_eq_num (by norm_num) hr0
  · simp only [w14CLB, w14CLBnum, w14CLBden]
    exact w14CLB2_eq_num (by norm_num) (by norm_num)

theorem w14f_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    w12f p e = (w14Spow p e : ℚ) / ((p ^ e : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  calc w12f p e = ∑ k ∈ Finset.range (e + 1), ((p : ℚ)⁻¹) ^ k :=
        w12f_eq_sum hp e
    _ = ∑ k ∈ Finset.range (e + 1), ((p : ℚ)⁻¹) ^ (e - k) := by
        conv_lhs => rw [← Finset.sum_range_reflect (fun j => ((p : ℚ)⁻¹) ^ j) (e + 1)]
        apply Finset.sum_congr rfl
        intro k _
        rw [show e + 1 - 1 - k = e - k by omega]
    _ = ∑ k ∈ Finset.range (e + 1), (p : ℚ) ^ k / (p : ℚ) ^ e := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have hke : k ≤ e := by omega
        have hpk : (p : ℚ) ^ e = (p : ℚ) ^ k * (p : ℚ) ^ (e - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hke]
        rw [inv_pow, hpk]
        field_simp
    _ = (∑ k ∈ Finset.range (e + 1), (p : ℚ) ^ k) / (p : ℚ) ^ e := by
        rw [Finset.sum_div]
    _ = (w14Spow p e : ℚ) / ((p ^ e : ℕ) : ℚ) := by
        unfold w14Spow
        push_cast
        ring_nf

theorem w14Flb_eq {r : ℕ} (hrp : r.Prime) (l1 l2 l3 : ℕ) :
    w12f 3 l1 * w12f 5 l2 * w12f r l3
      = (w14FlbNum r l1 l2 l3 : ℚ) / ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) := by
  rw [w14f_eq (by norm_num), w14f_eq (by norm_num), w14f_eq hrp]
  unfold w14FlbNum w14Dmin
  push_cast
  rw [div_mul_div_comm, div_mul_div_comm]

theorem w14CLBden_dvd {r : ℕ} (l1 l2 l3 i : ℕ) :
    w14CLBden r l1 l2 l3 i ∣ w14Dmin r l1 l2 l3 := by
  rcases i with _ | _ | i
  · simp only [w14CLBden, w14Dmin]
    exact ⟨3 ^ l1, by ring⟩
  · simp only [w14CLBden, w14Dmin]
    exact ⟨5 ^ l2, by ring⟩
  · simp only [w14CLBden, w14Dmin]
    exact ⟨r ^ l3, by ring⟩

theorem w14CLBden_pos {r : ℕ} (hr0 : r ≠ 0) (l1 l2 l3 i : ℕ) :
    0 < w14CLBden r l1 l2 l3 i := by
  have hrp : 0 < r := Nat.pos_of_ne_zero hr0
  rcases i with _ | _ | i <;> simp only [w14CLBden] <;> positivity

/-- `B_i = (Bnum_i : ℚ) / Dmin`. -/
theorem w14B_eq {r : ℕ} (hrp : r.Prime) (hr0 : r ≠ 0) (l1 l2 l3 i : ℕ) :
    w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i
      = (w14Bnum r l1 l2 l3 i : ℚ) / ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) := by
  have hdvd : w14CLBden r l1 l2 l3 i ∣ w14Dmin r l1 l2 l3 :=
    w14CLBden_dvd l1 l2 l3 i
  have hden0 : w14CLBden r l1 l2 l3 i ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (w14CLBden_pos hr0 l1 l2 l3 i)
  have hD0 : w14Dmin r l1 l2 l3 ≠ 0 := by
    unfold w14Dmin
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ hr0)
  have hterm : ((w14CLBnum r l1 l2 l3 i : ℚ)
        * ((w14Dmin r l1 l2 l3 / w14CLBden r l1 l2 l3 i : ℕ) : ℚ))
        / ((w14Dmin r l1 l2 l3 : ℕ) : ℚ)
      = (w14CLBnum r l1 l2 l3 i : ℚ) / (w14CLBden r l1 l2 l3 i : ℚ) := by
    have hcast : ((w14CLBden r l1 l2 l3 i
        * (w14Dmin r l1 l2 l3 / w14CLBden r l1 l2 l3 i) : ℕ) : ℚ)
        = ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hdenQ : ((w14CLBden r l1 l2 l3 i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hden0
    have hDQ : ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD0
    have hquot0 : ((w14Dmin r l1 l2 l3 / w14CLBden r l1 l2 l3 i : ℕ) : ℚ) ≠ 0 := by
      have hpos : 0 < w14Dmin r l1 l2 l3 / w14CLBden r l1 l2 l3 i :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr hD0) hdvd)
          (Nat.pos_iff_ne_zero.mpr hden0)
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
    rw [← hcast]
    push_cast
    field_simp [hquot0, hdenQ]
  have hDQ : ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD0
  calc w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i
      = (w14FlbNum r l1 l2 l3 : ℚ) / ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) - 2
          + (w14CLBnum r l1 l2 l3 i : ℚ) / (w14CLBden r l1 l2 l3 i : ℚ) := by
          rw [w14Flb_eq hrp, w14CLB_eq_num hr0]
    _ = ((w14FlbNum r l1 l2 l3 : ℚ) - 2 * ((w14Dmin r l1 l2 l3 : ℕ) : ℚ)
          + (w14CLBnum r l1 l2 l3 i : ℚ)
            * ((w14Dmin r l1 l2 l3 / w14CLBden r l1 l2 l3 i : ℕ) : ℚ))
          / ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) := by
          rw [← hterm]
          field_simp
    _ = (w14Bnum r l1 l2 l3 i : ℚ) / ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) := by
          have hcast : (w14Bnum r l1 l2 l3 i : ℚ)
              = (w14FlbNum r l1 l2 l3 : ℚ)
                - 2 * ((w14Dmin r l1 l2 l3 : ℕ) : ℚ)
                + (w14CLBnum r l1 l2 l3 i : ℚ)
                  * ((w14Dmin r l1 l2 l3 / w14CLBden r l1 l2 l3 i : ℕ) : ℚ) := by
            unfold w14Bnum
            simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
              Int.cast_ofNat]
          rw [hcast]

/-- Argmax in ℚ implies the ℕ cross-multiplied comparison. -/
theorem w14CLBle_of_le {r : ℕ} (hr0 : r ≠ 0) {l1 l2 l3 j i : ℕ}
    (h : w14CLB r l1 l2 l3 j ≤ w14CLB r l1 l2 l3 i) :
    w14CLBle r l1 l2 l3 j i := by
  have hj : 0 < w14CLBden r l1 l2 l3 j := w14CLBden_pos hr0 l1 l2 l3 j
  have hi : 0 < w14CLBden r l1 l2 l3 i := w14CLBden_pos hr0 l1 l2 l3 i
  rw [w14CLB_eq_num hr0, w14CLB_eq_num hr0] at h
  rw [div_le_div_iff₀ (by exact_mod_cast hj) (by exact_mod_cast hi)] at h
  unfold w14CLBle
  exact_mod_cast h

/-! ## 4. The corrected bracket and its proof -/

/-- Corrected bracket: `w12Bracket` plus `2 ≤ a,b,c` and `276 < D`
(the slice `D ≤ 276` is handled by Cap276 in the assembly; without these
hypotheses the statement is false, see the file header). -/
def w14Bracket : Prop :=
  ∀ (r a b c x y z : ℕ), (r = 7 ∨ r = 11 ∨ r = 13) → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    x ≤ a → y ≤ b → z ≤ c →
    276 < 3 ^ x * 5 ^ y * r ^ z →
    (x < a ∨ y < b ∨ z < c) →
    ∃ p d A aa i : ℕ, p.Prime ∧ ¬ p ∣ A ∧ A ≠ 0 ∧ d ∣ A ∧ d ≠ 0 ∧ i < aa ∧
      ((p = 3 ∧ d = 5 ^ y * r ^ z ∧ A = 5 ^ b * r ^ c ∧ aa = a ∧ i = x) ∨
       (p = 5 ∧ d = 3 ^ x * r ^ z ∧ A = 3 ^ a * r ^ c ∧ aa = b ∧ i = y) ∨
       (p = r ∧ d = 3 ^ x * 5 ^ y ∧ A = 3 ^ a * 5 ^ b ∧ aa = c ∧ i = z)) ∧
      (47 : ℚ) ≤ ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ)
        * (w12f 3 x * w12f 5 y * w12f r z - 2 + w12Contrib p d (aa - i))

/-- Finishing lemma: from the pattern bound and `C_lb ≤ C_p`, assemble the
bracket witness inequality. -/
theorem w14_exists_of_pattern {r a b c x y z l1 l2 l3 i p d A aa ei : ℕ}
    (hrp : r.Prime) (hr0 : r ≠ 0)
    (hl1 : l1 = min x 3) (hl2 : l2 = min y 3) (hl3 : l3 = min z 3)
    (hD276 : 276 < 3 ^ x * 5 ^ y * r ^ z)
    (hp : p.Prime) (hpA : ¬ p ∣ A) (hA0 : A ≠ 0) (hdA : d ∣ A) (hd0 : d ≠ 0)
    (hei : ei < aa)
    (hcase : (p = 3 ∧ d = 5 ^ y * r ^ z ∧ A = 5 ^ b * r ^ c ∧ aa = a ∧ ei = x) ∨
      (p = 5 ∧ d = 3 ^ x * r ^ z ∧ A = 3 ^ a * r ^ c ∧ aa = b ∧ ei = y) ∨
      (p = r ∧ d = 3 ^ x * 5 ^ y ∧ A = 3 ^ a * 5 ^ b ∧ aa = c ∧ ei = z))
    (hCLB : w14CLB r l1 l2 l3 i ≤ w12Contrib p d (aa - ei))
    (hpat : (l1 < 3 ∧ l2 < 3 ∧ l3 < 3 ∧ w14Dmin r l1 l2 l3 ≤ 276) ∨
      w14BndZ r l1 l2 l3 i) :
    ∃ p' d' A' aa' i' : ℕ, p'.Prime ∧ ¬ p' ∣ A' ∧ A' ≠ 0 ∧ d' ∣ A' ∧ d' ≠ 0 ∧
      i' < aa' ∧
      ((p' = 3 ∧ d' = 5 ^ y * r ^ z ∧ A' = 5 ^ b * r ^ c ∧ aa' = a ∧ i' = x) ∨
       (p' = 5 ∧ d' = 3 ^ x * r ^ z ∧ A' = 3 ^ a * r ^ c ∧ aa' = b ∧ i' = y) ∨
       (p' = r ∧ d' = 3 ^ x * 5 ^ y ∧ A' = 3 ^ a * 5 ^ b ∧ aa' = c ∧ i' = z)) ∧
      (47 : ℚ) ≤ ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ)
        * (w12f 3 x * w12f 5 y * w12f r z - 2 + w12Contrib p' d' (aa' - i')) := by
  refine ⟨p, d, A, aa, ei, hp, hpA, hA0, hdA, hd0, hei, hcase, ?_⟩
  have hrl : l1 ≤ x := by rw [hl1]; exact Nat.min_le_left x 3
  have hrl2 : l2 ≤ y := by rw [hl2]; exact Nat.min_le_left y 3
  have hrl3 : l3 ≤ z := by rw [hl3]; exact Nat.min_le_left z 3
  have hDmin_le : w14Dmin r l1 l2 l3 ≤ 3 ^ x * 5 ^ y * r ^ z := by
    unfold w14Dmin
    apply Nat.mul_le_mul _ (pow_le_pow_right₀ hrp.pos hrl3)
    apply Nat.mul_le_mul (pow_le_pow_right₀ (by norm_num) hrl)
      (pow_le_pow_right₀ (by norm_num) hrl2)
  have hDmin_pos : 0 < w14Dmin r l1 l2 l3 := by
    unfold w14Dmin
    positivity
  have hIge : w12f 3 l1 * w12f 5 l2 * w12f r l3
      ≤ w12f 3 x * w12f 5 y * w12f r z := by
    apply mul_le_mul _ _ (w12f_nonneg r l3)
      (mul_nonneg (w12f_nonneg 3 x) (w12f_nonneg 5 y))
    · exact mul_le_mul (w12f_mono (by norm_num) hrl) (w12f_mono (by norm_num) hrl2)
        (w12f_nonneg 5 l2) (w12f_nonneg 3 x)
    · exact w12f_mono hrp hrl3
  have hBge : w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i
      ≤ w12f 3 x * w12f 5 y * w12f r z - 2 + w12Contrib p d (aa - ei) := by
    linarith [hIge, hCLB]
  have hBeq := w14B_eq hrp hr0 l1 l2 l3 i
  rcases hpat with ⟨hl1lt, hl2lt, hl3lt, hDmin276⟩ | hbnd
  · -- vacuous pattern: levels are the exponents, so D = Dmin ≤ 276, contra
    exfalso
    have hxlt : x < 3 := by
      by_contra hge
      push_neg at hge
      have : l1 = 3 := by rw [hl1]; exact Nat.min_eq_right hge
      omega
    have hylt : y < 3 := by
      by_contra hge
      push_neg at hge
      have : l2 = 3 := by rw [hl2]; exact Nat.min_eq_right hge
      omega
    have hzlt : z < 3 := by
      by_contra hge
      push_neg at hge
      have : l3 = 3 := by rw [hl3]; exact Nat.min_eq_right hge
      omega
    have ex : x = l1 := by
      rw [hl1, Nat.min_eq_left (by omega)]
    have ey : y = l2 := by
      rw [hl2, Nat.min_eq_left (by omega)]
    have ez : z = l3 := by
      rw [hl3, Nat.min_eq_left (by omega)]
    rw [ex, ey, ez] at hD276
    unfold w14Dmin at hDmin276
    omega
  · have hDposQ : (0 : ℚ) < ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) := by
      exact_mod_cast hDmin_pos
    have hDQ : ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ)
        ≥ ((w14Dmin r l1 l2 l3 : ℕ) : ℚ) := by exact_mod_cast hDmin_le
    rcases hbnd with hbz | hbz
    · -- 47 * Dmin ≤ 276 * Bnum, and D > 276
      have hB47 : (47 : ℚ)
          ≤ 276 * (w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i) := by
        rw [hBeq, ← mul_div_assoc, le_div_iff₀ hDposQ]
        have hcast : ((47 : ℤ) * (w14Dmin r l1 l2 l3 : ℤ) : ℚ)
            ≤ ((276 * w14Bnum r l1 l2 l3 i : ℤ) : ℚ) := by exact_mod_cast hbz
        push_cast at hcast
        linarith [hcast]
      have hBnn : (0 : ℚ)
          ≤ w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i := by
        linarith [hB47]
      calc (47 : ℚ)
          ≤ 276 * (w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i) := hB47
        _ ≤ ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ)
            * (w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hD276.le) hBnn
        _ ≤ ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ)
            * (w12f 3 x * w12f 5 y * w12f r z - 2 + w12Contrib p d (aa - ei)) :=
          mul_le_mul_of_nonneg_left hBge (by positivity)
    · -- 47 ≤ Bnum = Dmin * B_i, and Dmin ≤ D
      have hB47 : (47 : ℚ)
          ≤ ((w14Dmin r l1 l2 l3 : ℕ) : ℚ)
            * (w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i) := by
        rw [hBeq, mul_div_cancel₀ _ (ne_of_gt hDposQ)]
        exact_mod_cast hbz
      have hBnn : (0 : ℚ)
          ≤ w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i := by
        by_contra hneg
        push_neg at hneg
        have hneg' := mul_neg_of_pos_of_neg hDposQ hneg
        linarith [hB47, hneg']
      calc (47 : ℚ)
          ≤ ((w14Dmin r l1 l2 l3 : ℕ) : ℚ)
            * (w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i) := hB47
        _ ≤ ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ)
            * (w12f 3 l1 * w12f 5 l2 * w12f r l3 - 2 + w14CLB r l1 l2 l3 i) :=
          mul_le_mul_of_nonneg_right hDQ hBnn
        _ ≤ ((3 ^ x * 5 ^ y * r ^ z : ℕ) : ℚ)
            * (w12f 3 x * w12f 5 y * w12f r z - 2 + w12Contrib p d (aa - ei)) :=
          mul_le_mul_of_nonneg_left hBge (by positivity)

theorem w14_bracket : w14Bracket := by
  intro r a b c x y z hr ha hb hc hxa hyb hzc hD276 hstrict
  have hrp : r.Prime := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr0 : r ≠ 0 := hrp.ne_zero
  have hr3 : r ≠ 3 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr5 : r ≠ 5 := by rcases hr with rfl | rfl | rfl <;> norm_num
  set l1 := min x 3 with hl1
  set l2 := min y 3 with hl2
  set l3 := min z 3 with hl3
  have hl1x : l1 ≤ x := Nat.min_le_left x 3
  have hl2y : l2 ≤ y := Nat.min_le_left y 3
  have hl3z : l3 ≤ z := Nat.min_le_left z 3
  have hl13 : l1 < 4 := by have := Nat.min_le_right x 3; omega
  have hl23 : l2 < 4 := by have := Nat.min_le_right y 3; omega
  have hl33 : l3 < 4 := by have := Nat.min_le_right z 3; omega
  -- non-divisibility of the three cofactors
  have h3A : ¬ (3 : ℕ) ∣ 5 ^ b * r ^ c := by
    intro hd
    rcases (by norm_num : (3 : ℕ).Prime).dvd_mul.mp hd with h | h
    · have h1 : (3 : ℕ) ∣ 5 := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h
      norm_num at h1
    · have h1 : (3 : ℕ) ∣ r := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h
      rcases hr with rfl | rfl | rfl <;> norm_num at h1
  have h5A : ¬ (5 : ℕ) ∣ 3 ^ a * r ^ c := by
    intro hd
    rcases (by norm_num : (5 : ℕ).Prime).dvd_mul.mp hd with h | h
    · have h1 : (5 : ℕ) ∣ 3 := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h
      norm_num at h1
    · have h1 : (5 : ℕ) ∣ r := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h
      rcases hr with rfl | rfl | rfl <;> norm_num at h1
  have hrA : ¬ r ∣ 3 ^ a * 5 ^ b := by
    intro hd
    rcases hrp.dvd_mul.mp hd with h | h
    · have h1 : r ∣ 3 := hrp.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime (by norm_num)).mp h1 with h2 | h2
      · exact hrp.ne_one h2
      · exact hr3 h2
    · have h1 : r ∣ 5 := hrp.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime (by norm_num)).mp h1 with h2 | h2
      · exact hrp.ne_one h2
      · exact hr5 h2
  -- forced primes are strict: level ≤ 1 ⟹ exponent < 2 ≤ a_p
  have key0 : l1 ≤ 1 → x < a := by
    intro h
    rw [hl1] at h
    rcases min_choice x 3 with hm | hm <;> omega
  have key1 : l2 ≤ 1 → y < b := by
    intro h
    rw [hl2] at h
    rcases min_choice y 3 with hm | hm <;> omega
  have key2 : l3 ≤ 1 → z < c := by
    intro h
    rw [hl3] at h
    rcases min_choice z 3 with hm | hm <;> omega
  -- the actual strict set and its argmax for C_lb
  set S : Finset ℕ := Finset.filter
    (fun i => w14StrictB a b c x y z i = true) (Finset.range 3) with hSdef
  have hSne : S.Nonempty := by
    rcases hstrict with h | h | h
    · exact ⟨0, by simp [hSdef, w14StrictB, h]⟩
    · exact ⟨1, by simp [hSdef, w14StrictB, h]⟩
    · exact ⟨2, by simp [hSdef, w14StrictB, h]⟩
  obtain ⟨i, hiS, hiarg⟩ :=
    Finset.exists_max_image S (w14CLB r l1 l2 l3) hSne
  have hi3 : i < 3 := by
    have h := Finset.mem_filter.mp hiS
    exact Finset.mem_range.mp h.1
  have hstricti : w14StrictB a b c x y z i = true :=
    (Finset.mem_filter.mp hiS).2
  have hcross : ∀ j ∈ S, w14CLBle r l1 l2 l3 j i := by
    intro j hj
    exact w14CLBle_of_le hr0 (hiarg j hj)
  have hforced : ∀ j ∈ Finset.range 3, w14Lev l1 l2 l3 j ≤ 1 → j ∈ S := by
    intro j hj hj1
    have hj3 : j < 3 := Finset.mem_range.mp hj
    interval_cases j
    · simp only [w14Lev] at hj1
      simp [hSdef, w14StrictB, key0 hj1]
    · simp only [w14Lev] at hj1
      simp [hSdef, w14StrictB, key1 hj1]
    · simp only [w14Lev] at hj1
      simp [hSdef, w14StrictB, key2 hj1]
  have hrmem : r ∈ ({7, 11, 13} : Finset ℕ) := by
    rcases hr with rfl | rfl | rfl <;> simp
  have hpat := w14_patterns r hrmem l1 (Finset.mem_range.mpr hl13)
    l2 (Finset.mem_range.mpr hl23) l3 (Finset.mem_range.mpr hl33)
    S (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    i (Finset.mem_range.mpr hi3) ⟨hiS, hcross, hforced⟩
  -- case on the chosen prime index
  interval_cases i
  · -- i = 0, p = 3
    have hxs : x < a := by
      have h := hstricti
      simp [w14StrictB] at h
      exact h
    have hAmin : w14Amin l1 ≤ a - x := by
      unfold w14Amin
      by_cases h0 : l1 = 0
      · have hx0 : x = 0 := by
          rw [hl1] at h0
          rcases min_choice x 3 with hm | hm <;> omega
        simp [h0]; omega
      · simp [h0]; omega
    have hCLB : w14CLB r l1 l2 l3 0 ≤ w12Contrib 3 (5 ^ y * r ^ z) (a - x) := by
      show w14CLB2 3 5 l2 r l3 (w14Amin l1) ≤ w12Contrib 3 (5 ^ y * r ^ z) (a - x)
      refine w14CLB2_le_contrib (by norm_num) (by norm_num) hrp (by omega) ?_ ?_ hAmin
      · exact Nat.mul_dvd_mul (pow_dvd_pow 5 hl2y) (pow_dvd_pow r hl3z)
      · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hr0)
    exact w14_exists_of_pattern hrp hr0 hl1 hl2 hl3 hD276
      (by norm_num) h3A
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hr0))
      (Nat.mul_dvd_mul (pow_dvd_pow 5 hyb) (pow_dvd_pow r hzc))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hr0))
      hxs (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) hCLB hpat
  · -- i = 1, p = 5
    have hys : y < b := by
      have h := hstricti
      simp [w14StrictB] at h
      exact h
    have hAmin : w14Amin l2 ≤ b - y := by
      unfold w14Amin
      by_cases h0 : l2 = 0
      · have hy0 : y = 0 := by
          rw [hl2] at h0
          rcases min_choice y 3 with hm | hm <;> omega
        simp [h0]; omega
      · simp [h0]; omega
    have hCLB : w14CLB r l1 l2 l3 1 ≤ w12Contrib 5 (3 ^ x * r ^ z) (b - y) := by
      show w14CLB2 5 3 l1 r l3 (w14Amin l2) ≤ w12Contrib 5 (3 ^ x * r ^ z) (b - y)
      refine w14CLB2_le_contrib (by norm_num) (by norm_num) hrp (by omega) ?_ ?_ hAmin
      · exact Nat.mul_dvd_mul (pow_dvd_pow 3 hl1x) (pow_dvd_pow r hl3z)
      · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hr0)
    exact w14_exists_of_pattern hrp hr0 hl1 hl2 hl3 hD276
      (by norm_num) h5A
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hr0))
      (Nat.mul_dvd_mul (pow_dvd_pow 3 hxa) (pow_dvd_pow r hzc))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hr0))
      hys (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)) hCLB hpat
  · -- i = 2, p = r
    have hzs : z < c := by
      have h := hstricti
      simp [w14StrictB] at h
      exact h
    have hAmin : w14Amin l3 ≤ c - z := by
      unfold w14Amin
      by_cases h0 : l3 = 0
      · have hz0 : z = 0 := by
          rw [hl3] at h0
          rcases min_choice z 3 with hm | hm <;> omega
        simp [h0]; omega
      · simp [h0]; omega
    have hCLB : w14CLB r l1 l2 l3 2 ≤ w12Contrib r (3 ^ x * 5 ^ y) (c - z) := by
      show w14CLB2 r 3 l1 5 l2 (w14Amin l3) ≤ w12Contrib r (3 ^ x * 5 ^ y) (c - z)
      refine w14CLB2_le_contrib hrp (by norm_num) (by norm_num) (by omega) ?_ ?_ hAmin
      · exact Nat.mul_dvd_mul (pow_dvd_pow 3 hl1x) (pow_dvd_pow 5 hl2y)
      · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    exact w14_exists_of_pattern hrp hr0 hl1 hl2 hl3 hD276
      hrp hrA
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      (Nat.mul_dvd_mul (pow_dvd_pow 3 hxa) (pow_dvd_pow 5 hyb))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      hzs (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)) hCLB hpat

/-! ## 5. Assembly: `w14_slack71_of_bracket` (copy of the integrated proof,
with the corrected bracket) and `w14_w8FamCond` -/

theorem w14_slack71_of_bracket (hB : w14Bracket) {a b c r D : ℕ}
    (hr : r = 7 ∨ r = 11 ∨ r = 13) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hDmem : D ∈ (3 ^ a * 5 ^ b * r ^ c).properDivisors) (h47 : 47 < D)
    (h276 : 276 < D) :
    71 ≤ slack (3 ^ a * 5 ^ b * r ^ c) D := by
  have hrp : r.Prime := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr3 : r ≠ 3 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr5 : r ≠ 5 := by rcases hr with rfl | rfl | rfl <;> norm_num
  obtain ⟨hDdvd, hDlt⟩ := Nat.mem_properDivisors.mp hDmem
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
  have hD276 : 276 < 3 ^ x * 5 ^ y * r ^ z := by
    rw [← hDform]; exact h276
  obtain ⟨p, d, A, aa, i, hpp, hpA, hA0, hdA, hd0, hiaa, hcase, hineq⟩ :=
    hB r a b c x y z hr ha hb hc hxa hyb hzc hD276 hstrict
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

/-- **`w8FamCond` modulo the corrected bracket.** -/
theorem w14_famCond_of_bracket (hB : w14Bracket) : w8FamCond := by
  intro a b c r ha hb hc hr hab
  constructor
  · intro D hDmem h47
    obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hDmem
    by_cases h276 : D ≤ 276
    · exact w12_slack71_triple_le276 hr hab hDdvd h47 h276
    · exact w14_slack71_of_bracket hB hr ha hb hc hDmem h47 (by omega)
  · exact w12_excess_triple ha hb hc hr hab

/-- **Headline: `w8FamCond` (H10) unconditional.** -/
theorem w14_w8FamCond : w8FamCond :=
  w14_famCond_of_bracket w14_bracket

end Erdos470
