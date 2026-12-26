import Erdos470.F1F2
import Erdos470.Sigma

/-! Wave-11 W11-H: F2 recursion over the 12 supports.

`w11_f2_recursion`: `sigma D + 1 = 2D`, `D > 10^8`, odd, 23-smooth is impossible.
Cites `w9_support_mem_twelve` (F1F2.lean) for the 12 supports + even exponents ≥ 2.
Per support the exponents `e_p = 2 a_p` (`a_p ≥ 1`) satisfy
`I D = ∏ φ_p(a_p) = 2 - 1/D ∈ (2 - 10⁻⁸, 2)`, `φ_p(a) = σ(p^{2a})/p^{2a}` increasing,
`< p/(p-1)`. Bootstrap bounds (lower bounds from `I > 2-10⁻⁸` with others at suprema,
upper bounds from `I < 2` with others at current lower bounds) contradict each other
for 11 supports; `{3,7,13,19}` closes by a 6-case split. All rational product
comparisons are `norm_num`. -/

namespace Erdos470

/-- Even-exponent abundancy factor `φ(p,a) = σ(p^{2a}) / p^{2a}` in ℚ. -/
def w11phi (p a : ℕ) : ℚ := (sigma (p ^ (2 * a)) : ℚ) / ((p : ℚ) ^ (2 * a))

theorem w11phi_eq {p a : ℕ} (hp : p.Prime) :
    w11phi p a = ((p : ℚ) / ((p : ℚ) - 1)) * (1 - ((p : ℚ) ^ (2 * a + 1))⁻¹) :=
  w9factor_eq hp

theorem w11phi_pos {p a : ℕ} (hp : p.Prime) : 0 < w11phi p a := by
  rw [w11phi_eq hp]
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have h2 : (0 : ℚ) < 1 - ((p : ℚ) ^ (2 * a + 1))⁻¹ := by
    have hlt : ((p : ℚ) ^ (2 * a + 1))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith : (1 : ℚ) < p) (by omega))
    linarith
  exact mul_pos h1 h2

theorem w11phi_lt_sup {p a : ℕ} (hp : p.Prime) :
    w11phi p a < (p : ℚ) / ((p : ℚ) - 1) := by
  rw [w11phi_eq hp]
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have h3 : (1 : ℚ) - ((p : ℚ) ^ (2 * a + 1))⁻¹ < 1 := by
    have : (0 : ℚ) < ((p : ℚ) ^ (2 * a + 1))⁻¹ := by positivity
    linarith
  calc ((p : ℚ) / ((p : ℚ) - 1)) * (1 - ((p : ℚ) ^ (2 * a + 1))⁻¹)
      < ((p : ℚ) / ((p : ℚ) - 1)) * 1 := mul_lt_mul_of_pos_left h3 h1
    _ = (p : ℚ) / ((p : ℚ) - 1) := mul_one _

theorem w11phi_mono {p a b : ℕ} (hp : p.Prime) (h : a ≤ b) :
    w11phi p a ≤ w11phi p b := by
  rw [w11phi_eq hp, w11phi_eq hp]
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hnn : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
  have hinv : ((p : ℚ) ^ (2 * b + 1))⁻¹ ≤ ((p : ℚ) ^ (2 * a + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have hsub : (1 : ℚ) - ((p : ℚ) ^ (2 * a + 1))⁻¹ ≤ 1 - ((p : ℚ) ^ (2 * b + 1))⁻¹ := by
    linarith [hinv]
  exact mul_le_mul_of_nonneg_left hsub hnn

theorem w11phi_one {p : ℕ} (hp : p.Prime) :
    w11phi p 1 = (1 + (p : ℚ) + (p : ℚ) ^ 2) / (p : ℚ) ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [w11phi_eq hp]; field_simp; ring

theorem w11phi_two {p : ℕ} (hp : p.Prime) :
    w11phi p 2 = (1 + (p : ℚ) + (p : ℚ) ^ 2 + (p : ℚ) ^ 3 + (p : ℚ) ^ 4) / (p : ℚ) ^ 4 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [w11phi_eq hp]; field_simp; ring

theorem w11phi_three {p : ℕ} (hp : p.Prime) :
    w11phi p 3 = (1 + (p : ℚ) + (p : ℚ) ^ 2 + (p : ℚ) ^ 3 + (p : ℚ) ^ 4
      + (p : ℚ) ^ 5 + (p : ℚ) ^ 6) / (p : ℚ) ^ 6 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [w11phi_eq hp]; field_simp; ring

theorem w11phi_four {p : ℕ} (hp : p.Prime) :
    w11phi p 4 = (1 + (p : ℚ) + (p : ℚ) ^ 2 + (p : ℚ) ^ 3 + (p : ℚ) ^ 4
      + (p : ℚ) ^ 5 + (p : ℚ) ^ 6 + (p : ℚ) ^ 7 + (p : ℚ) ^ 8) / (p : ℚ) ^ 8 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [w11phi_eq hp]; field_simp; ring

theorem w11le3 {a b c x y z : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (h1 : a ≤ x) (h2 : b ≤ y) (h3 : c ≤ z) : a * (b * c) ≤ x * (y * z) := by
  apply mul_le_mul h1 _ (mul_nonneg hb hc) hx
  exact mul_le_mul h2 h3 hc hy

theorem w11le4 {a b c d x y z w : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (h1 : a ≤ x) (h2 : b ≤ y) (h3 : c ≤ z)
    (h4 : d ≤ w) : a * (b * (c * d)) ≤ x * (y * (z * w)) := by
  apply mul_le_mul h1 _ (mul_nonneg hb (mul_nonneg hc hd)) hx
  apply mul_le_mul h2 _ (mul_nonneg hc hd) hy
  exact mul_le_mul h3 h4 hd hz

theorem w11le5 {a b c d e x y z w v : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (h1 : a ≤ x) (h2 : b ≤ y) (h3 : c ≤ z) (h4 : d ≤ w) (h5 : e ≤ v) :
    a * (b * (c * (d * e))) ≤ x * (y * (z * (w * v))) := by
  apply mul_le_mul h1 _ (mul_nonneg hb (mul_nonneg hc (mul_nonneg hd he))) hx
  apply mul_le_mul h2 _ (mul_nonneg hc (mul_nonneg hd he)) hy
  apply mul_le_mul h3 _ (mul_nonneg hd he) hz
  exact mul_le_mul h4 h5 he hw


theorem w11_S3_5_11 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 5, 11})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a5, ha5⟩ := (hexp 5 (by rw [hPF]; decide)).1
  obtain ⟨a11, ha11⟩ := (hexp 11 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha51 : 1 ≤ a5 := by have h := (hexp 5 (by rw [hPF]; decide)).2; rw [ha5] at h; omega
  have ha111 : 1 ≤ a11 := by have h := (hexp 11 (by rw [hPF]; decide)).2; rw [ha11] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 5 a5 * (w11phi 11 a11)) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha5, ha11]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp5 : (0 : ℚ) ≤ w11phi 5 a5 := (w11phi_pos (show Nat.Prime 5 by norm_num)).le
  have pp11 : (0 : ℚ) ≤ w11phi 11 a11 := (w11phi_pos (show Nat.Prime 11 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v5_1 : w11phi 5 1 = (31/25 : ℚ) := by rw [w11phi_one (show Nat.Prime 5 by norm_num)]; norm_num
  have v11_1 : w11phi 11 1 = (133/121 : ℚ) := by rw [w11phi_one (show Nat.Prime 11 by norm_num)]; norm_num
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB5 : w11phi 5 a5 ≤ (5/4 : ℚ) := by
      have h := w11phi_lt_sup (p := 5) (a := a5) (show Nat.Prime 5 by norm_num)
      norm_num at h
      exact h.le
    have hB11 : w11phi 11 a11 ≤ (11/10 : ℚ) := by
      have h := w11phi_lt_sup (p := 11) (a := a11) (show Nat.Prime 11 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (13/9 : ℚ) * ((5/4 : ℚ) * ((11/10 : ℚ))) := by
      rw [hIprod]
      exact w11le3 pp5 pp11 (by norm_num) (by norm_num) (by norm_num) hB3 hB5 hB11
    have hnum : (13/9 : ℚ) * ((5/4 : ℚ) * ((11/10 : ℚ))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le1 : a3 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a3 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge2
      rwa [v3_2] at h
    have hB5 : (31/25 : ℚ) ≤ w11phi 5 a5 := by
      have h := w11phi_mono (p := 5) (show Nat.Prime 5 by norm_num) ha51
      rwa [v5_1] at h
    have hB11 : (133/121 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha111
      rwa [v11_1] at h
    have hge : (121/81 : ℚ) * ((31/25 : ℚ) * ((133/121 : ℚ))) ≤ I D := by
      rw [hIprod]
      exact w11le3 (by norm_num) (by norm_num) pp3 pp5 pp11 hB3 hB5 hB11
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((31/25 : ℚ) * ((133/121 : ℚ))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  omega

theorem w11_S3_5_13 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 5, 13})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a5, ha5⟩ := (hexp 5 (by rw [hPF]; decide)).1
  obtain ⟨a13, ha13⟩ := (hexp 13 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha51 : 1 ≤ a5 := by have h := (hexp 5 (by rw [hPF]; decide)).2; rw [ha5] at h; omega
  have ha131 : 1 ≤ a13 := by have h := (hexp 13 (by rw [hPF]; decide)).2; rw [ha13] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 5 a5 * (w11phi 13 a13)) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha5, ha13]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp5 : (0 : ℚ) ≤ w11phi 5 a5 := (w11phi_pos (show Nat.Prime 5 by norm_num)).le
  have pp13 : (0 : ℚ) ≤ w11phi 13 a13 := (w11phi_pos (show Nat.Prime 13 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v5_1 : w11phi 5 1 = (31/25 : ℚ) := by rw [w11phi_one (show Nat.Prime 5 by norm_num)]; norm_num
  have v13_1 : w11phi 13 1 = (183/169 : ℚ) := by rw [w11phi_one (show Nat.Prime 13 by norm_num)]; norm_num
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB5 : w11phi 5 a5 ≤ (5/4 : ℚ) := by
      have h := w11phi_lt_sup (p := 5) (a := a5) (show Nat.Prime 5 by norm_num)
      norm_num at h
      exact h.le
    have hB13 : w11phi 13 a13 ≤ (13/12 : ℚ) := by
      have h := w11phi_lt_sup (p := 13) (a := a13) (show Nat.Prime 13 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (13/9 : ℚ) * ((5/4 : ℚ) * ((13/12 : ℚ))) := by
      rw [hIprod]
      exact w11le3 pp5 pp13 (by norm_num) (by norm_num) (by norm_num) hB3 hB5 hB13
    have hnum : (13/9 : ℚ) * ((5/4 : ℚ) * ((13/12 : ℚ))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le1 : a3 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a3 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge2
      rwa [v3_2] at h
    have hB5 : (31/25 : ℚ) ≤ w11phi 5 a5 := by
      have h := w11phi_mono (p := 5) (show Nat.Prime 5 by norm_num) ha51
      rwa [v5_1] at h
    have hB13 : (183/169 : ℚ) ≤ w11phi 13 a13 := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha131
      rwa [v13_1] at h
    have hge : (121/81 : ℚ) * ((31/25 : ℚ) * ((183/169 : ℚ))) ≤ I D := by
      rw [hIprod]
      exact w11le3 (by norm_num) (by norm_num) pp3 pp5 pp13 hB3 hB5 hB13
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((31/25 : ℚ) * ((183/169 : ℚ))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  omega

theorem w11_S3_5_17_23 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 5, 17, 23})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a5, ha5⟩ := (hexp 5 (by rw [hPF]; decide)).1
  obtain ⟨a17, ha17⟩ := (hexp 17 (by rw [hPF]; decide)).1
  obtain ⟨a23, ha23⟩ := (hexp 23 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha51 : 1 ≤ a5 := by have h := (hexp 5 (by rw [hPF]; decide)).2; rw [ha5] at h; omega
  have ha171 : 1 ≤ a17 := by have h := (hexp 17 (by rw [hPF]; decide)).2; rw [ha17] at h; omega
  have ha231 : 1 ≤ a23 := by have h := (hexp 23 (by rw [hPF]; decide)).2; rw [ha23] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 5 a5 * (w11phi 17 a17 * (w11phi 23 a23))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha5, ha17, ha23]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp5 : (0 : ℚ) ≤ w11phi 5 a5 := (w11phi_pos (show Nat.Prime 5 by norm_num)).le
  have pp17 : (0 : ℚ) ≤ w11phi 17 a17 := (w11phi_pos (show Nat.Prime 17 by norm_num)).le
  have pp23 : (0 : ℚ) ≤ w11phi 23 a23 := (w11phi_pos (show Nat.Prime 23 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v5_1 : w11phi 5 1 = (31/25 : ℚ) := by rw [w11phi_one (show Nat.Prime 5 by norm_num)]; norm_num
  have v5_2 : w11phi 5 2 = (781/625 : ℚ) := by rw [w11phi_two (show Nat.Prime 5 by norm_num)]; norm_num
  have v17_1 : w11phi 17 1 = (307/289 : ℚ) := by rw [w11phi_one (show Nat.Prime 17 by norm_num)]; norm_num
  have v23_1 : w11phi 23 1 = (553/529 : ℚ) := by rw [w11phi_one (show Nat.Prime 23 by norm_num)]; norm_num
  have ha5le1 : a5 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a5 := by omega
    have hB3 : (13/9 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha31
      rwa [v3_1] at h
    have hB5 : (781/625 : ℚ) ≤ w11phi 5 a5 := by
      have h := w11phi_mono (p := 5) (show Nat.Prime 5 by norm_num) hge2
      rwa [v5_2] at h
    have hB17 : (307/289 : ℚ) ≤ w11phi 17 a17 := by
      have h := w11phi_mono (p := 17) (show Nat.Prime 17 by norm_num) ha171
      rwa [v17_1] at h
    have hB23 : (553/529 : ℚ) ≤ w11phi 23 a23 := by
      have h := w11phi_mono (p := 23) (show Nat.Prime 23 by norm_num) ha231
      rwa [v23_1] at h
    have hge : (13/9 : ℚ) * ((781/625 : ℚ) * ((307/289 : ℚ) * ((553/529 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp5 pp17 pp23 hB3 hB5 hB17 hB23
    have hnum : (2 : ℚ) ≤ (13/9 : ℚ) * ((781/625 : ℚ) * ((307/289 : ℚ) * ((553/529 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB5 : w11phi 5 a5 ≤ (31/25 : ℚ) := by
      have h := w11phi_mono (p := 5) (show Nat.Prime 5 by norm_num) ha5le1
      rwa [v5_1] at h
    have hB17 : w11phi 17 a17 ≤ (17/16 : ℚ) := by
      have h := w11phi_lt_sup (p := 17) (a := a17) (show Nat.Prime 17 by norm_num)
      norm_num at h
      exact h.le
    have hB23 : w11phi 23 a23 ≤ (23/22 : ℚ) := by
      have h := w11phi_lt_sup (p := 23) (a := a23) (show Nat.Prime 23 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (13/9 : ℚ) * ((31/25 : ℚ) * ((17/16 : ℚ) * ((23/22 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp5 pp17 pp23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB5 hB17 hB23
    have hnum : (13/9 : ℚ) * ((31/25 : ℚ) * ((17/16 : ℚ) * ((23/22 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le1 : a3 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a3 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge2
      rwa [v3_2] at h
    have hB5 : (31/25 : ℚ) ≤ w11phi 5 a5 := by
      have h := w11phi_mono (p := 5) (show Nat.Prime 5 by norm_num) ha51
      rwa [v5_1] at h
    have hB17 : (307/289 : ℚ) ≤ w11phi 17 a17 := by
      have h := w11phi_mono (p := 17) (show Nat.Prime 17 by norm_num) ha171
      rwa [v17_1] at h
    have hB23 : (553/529 : ℚ) ≤ w11phi 23 a23 := by
      have h := w11phi_mono (p := 23) (show Nat.Prime 23 by norm_num) ha231
      rwa [v23_1] at h
    have hge : (121/81 : ℚ) * ((31/25 : ℚ) * ((307/289 : ℚ) * ((553/529 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp5 pp17 pp23 hB3 hB5 hB17 hB23
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((31/25 : ℚ) * ((307/289 : ℚ) * ((553/529 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  omega

theorem w11_S3_5_19_23 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 5, 19, 23})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a5, ha5⟩ := (hexp 5 (by rw [hPF]; decide)).1
  obtain ⟨a19, ha19⟩ := (hexp 19 (by rw [hPF]; decide)).1
  obtain ⟨a23, ha23⟩ := (hexp 23 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha51 : 1 ≤ a5 := by have h := (hexp 5 (by rw [hPF]; decide)).2; rw [ha5] at h; omega
  have ha191 : 1 ≤ a19 := by have h := (hexp 19 (by rw [hPF]; decide)).2; rw [ha19] at h; omega
  have ha231 : 1 ≤ a23 := by have h := (hexp 23 (by rw [hPF]; decide)).2; rw [ha23] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 5 a5 * (w11phi 19 a19 * (w11phi 23 a23))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha5, ha19, ha23]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp5 : (0 : ℚ) ≤ w11phi 5 a5 := (w11phi_pos (show Nat.Prime 5 by norm_num)).le
  have pp19 : (0 : ℚ) ≤ w11phi 19 a19 := (w11phi_pos (show Nat.Prime 19 by norm_num)).le
  have pp23 : (0 : ℚ) ≤ w11phi 23 a23 := (w11phi_pos (show Nat.Prime 23 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v5_1 : w11phi 5 1 = (31/25 : ℚ) := by rw [w11phi_one (show Nat.Prime 5 by norm_num)]; norm_num
  have v19_1 : w11phi 19 1 = (381/361 : ℚ) := by rw [w11phi_one (show Nat.Prime 19 by norm_num)]; norm_num
  have v23_1 : w11phi 23 1 = (553/529 : ℚ) := by rw [w11phi_one (show Nat.Prime 23 by norm_num)]; norm_num
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB5 : w11phi 5 a5 ≤ (5/4 : ℚ) := by
      have h := w11phi_lt_sup (p := 5) (a := a5) (show Nat.Prime 5 by norm_num)
      norm_num at h
      exact h.le
    have hB19 : w11phi 19 a19 ≤ (19/18 : ℚ) := by
      have h := w11phi_lt_sup (p := 19) (a := a19) (show Nat.Prime 19 by norm_num)
      norm_num at h
      exact h.le
    have hB23 : w11phi 23 a23 ≤ (23/22 : ℚ) := by
      have h := w11phi_lt_sup (p := 23) (a := a23) (show Nat.Prime 23 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (13/9 : ℚ) * ((5/4 : ℚ) * ((19/18 : ℚ) * ((23/22 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp5 pp19 pp23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB5 hB19 hB23
    have hnum : (13/9 : ℚ) * ((5/4 : ℚ) * ((19/18 : ℚ) * ((23/22 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le1 : a3 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a3 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge2
      rwa [v3_2] at h
    have hB5 : (31/25 : ℚ) ≤ w11phi 5 a5 := by
      have h := w11phi_mono (p := 5) (show Nat.Prime 5 by norm_num) ha51
      rwa [v5_1] at h
    have hB19 : (381/361 : ℚ) ≤ w11phi 19 a19 := by
      have h := w11phi_mono (p := 19) (show Nat.Prime 19 by norm_num) ha191
      rwa [v19_1] at h
    have hB23 : (553/529 : ℚ) ≤ w11phi 23 a23 := by
      have h := w11phi_mono (p := 23) (show Nat.Prime 23 by norm_num) ha231
      rwa [v23_1] at h
    have hge : (121/81 : ℚ) * ((31/25 : ℚ) * ((381/361 : ℚ) * ((553/529 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp5 pp19 pp23 hB3 hB5 hB19 hB23
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((31/25 : ℚ) * ((381/361 : ℚ) * ((553/529 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  omega

theorem w11_S3_7_11_13 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 7, 11, 13})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a7, ha7⟩ := (hexp 7 (by rw [hPF]; decide)).1
  obtain ⟨a11, ha11⟩ := (hexp 11 (by rw [hPF]; decide)).1
  obtain ⟨a13, ha13⟩ := (hexp 13 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha71 : 1 ≤ a7 := by have h := (hexp 7 (by rw [hPF]; decide)).2; rw [ha7] at h; omega
  have ha111 : 1 ≤ a11 := by have h := (hexp 11 (by rw [hPF]; decide)).2; rw [ha11] at h; omega
  have ha131 : 1 ≤ a13 := by have h := (hexp 13 (by rw [hPF]; decide)).2; rw [ha13] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 7 a7 * (w11phi 11 a11 * (w11phi 13 a13))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha7, ha11, ha13]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp7 : (0 : ℚ) ≤ w11phi 7 a7 := (w11phi_pos (show Nat.Prime 7 by norm_num)).le
  have pp11 : (0 : ℚ) ≤ w11phi 11 a11 := (w11phi_pos (show Nat.Prime 11 by norm_num)).le
  have pp13 : (0 : ℚ) ≤ w11phi 13 a13 := (w11phi_pos (show Nat.Prime 13 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v7_1 : w11phi 7 1 = (57/49 : ℚ) := by rw [w11phi_one (show Nat.Prime 7 by norm_num)]; norm_num
  have v7_2 : w11phi 7 2 = (2801/2401 : ℚ) := by rw [w11phi_two (show Nat.Prime 7 by norm_num)]; norm_num
  have v11_1 : w11phi 11 1 = (133/121 : ℚ) := by rw [w11phi_one (show Nat.Prime 11 by norm_num)]; norm_num
  have v11_2 : w11phi 11 2 = (16105/14641 : ℚ) := by rw [w11phi_two (show Nat.Prime 11 by norm_num)]; norm_num
  have v13_1 : w11phi 13 1 = (183/169 : ℚ) := by rw [w11phi_one (show Nat.Prime 13 by norm_num)]; norm_num
  have v13_2 : w11phi 13 2 = (30941/28561 : ℚ) := by rw [w11phi_two (show Nat.Prime 13 by norm_num)]; norm_num
  have ha3le1 : a3 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a3 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge2
      rwa [v3_2] at h
    have hB7 : (57/49 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha71
      rwa [v7_1] at h
    have hB11 : (133/121 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha111
      rwa [v11_1] at h
    have hB13 : (183/169 : ℚ) ≤ w11phi 13 a13 := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha131
      rwa [v13_1] at h
    have hge : (121/81 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((183/169 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp11 pp13 hB3 hB7 hB11 hB13
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((183/169 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  have ha7le1 : a7 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a7 := by omega
    have hB3 : (13/9 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha31
      rwa [v3_1] at h
    have hB7 : (2801/2401 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) hge2
      rwa [v7_2] at h
    have hB11 : (133/121 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha111
      rwa [v11_1] at h
    have hB13 : (183/169 : ℚ) ≤ w11phi 13 a13 := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha131
      rwa [v13_1] at h
    have hge : (13/9 : ℚ) * ((2801/2401 : ℚ) * ((133/121 : ℚ) * ((183/169 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp11 pp13 hB3 hB7 hB11 hB13
    have hnum : (2 : ℚ) ≤ (13/9 : ℚ) * ((2801/2401 : ℚ) * ((133/121 : ℚ) * ((183/169 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  have ha11le1 : a11 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a11 := by omega
    have hB3 : (13/9 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha31
      rwa [v3_1] at h
    have hB7 : (57/49 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha71
      rwa [v7_1] at h
    have hB11 : (16105/14641 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) hge2
      rwa [v11_2] at h
    have hB13 : (183/169 : ℚ) ≤ w11phi 13 a13 := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha131
      rwa [v13_1] at h
    have hge : (13/9 : ℚ) * ((57/49 : ℚ) * ((16105/14641 : ℚ) * ((183/169 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp11 pp13 hB3 hB7 hB11 hB13
    have hnum : (2 : ℚ) ≤ (13/9 : ℚ) * ((57/49 : ℚ) * ((16105/14641 : ℚ) * ((183/169 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  have ha13le1 : a13 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a13 := by omega
    have hB3 : (13/9 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha31
      rwa [v3_1] at h
    have hB7 : (57/49 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha71
      rwa [v7_1] at h
    have hB11 : (133/121 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha111
      rwa [v11_1] at h
    have hB13 : (30941/28561 : ℚ) ≤ w11phi 13 a13 := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) hge2
      rwa [v13_2] at h
    have hge : (13/9 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((30941/28561 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp11 pp13 hB3 hB7 hB11 hB13
    have hnum : (2 : ℚ) ≤ (13/9 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((30941/28561 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB7 : w11phi 7 a7 ≤ (57/49 : ℚ) := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha7le1
      rwa [v7_1] at h
    have hB11 : w11phi 11 a11 ≤ (133/121 : ℚ) := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha11le1
      rwa [v11_1] at h
    have hB13 : w11phi 13 a13 ≤ (183/169 : ℚ) := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha13le1
      rwa [v13_1] at h
    have hle : I D ≤ (13/9 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((183/169 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp11 pp13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB11 hB13
    have hnum : (13/9 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((183/169 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  omega

theorem w11_S3_7_11_17 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 7, 11, 17})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a7, ha7⟩ := (hexp 7 (by rw [hPF]; decide)).1
  obtain ⟨a11, ha11⟩ := (hexp 11 (by rw [hPF]; decide)).1
  obtain ⟨a17, ha17⟩ := (hexp 17 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha71 : 1 ≤ a7 := by have h := (hexp 7 (by rw [hPF]; decide)).2; rw [ha7] at h; omega
  have ha111 : 1 ≤ a11 := by have h := (hexp 11 (by rw [hPF]; decide)).2; rw [ha11] at h; omega
  have ha171 : 1 ≤ a17 := by have h := (hexp 17 (by rw [hPF]; decide)).2; rw [ha17] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 7 a7 * (w11phi 11 a11 * (w11phi 17 a17))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha7, ha11, ha17]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp7 : (0 : ℚ) ≤ w11phi 7 a7 := (w11phi_pos (show Nat.Prime 7 by norm_num)).le
  have pp11 : (0 : ℚ) ≤ w11phi 11 a11 := (w11phi_pos (show Nat.Prime 11 by norm_num)).le
  have pp17 : (0 : ℚ) ≤ w11phi 17 a17 := (w11phi_pos (show Nat.Prime 17 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v7_1 : w11phi 7 1 = (57/49 : ℚ) := by rw [w11phi_one (show Nat.Prime 7 by norm_num)]; norm_num
  have v11_1 : w11phi 11 1 = (133/121 : ℚ) := by rw [w11phi_one (show Nat.Prime 11 by norm_num)]; norm_num
  have v17_1 : w11phi 17 1 = (307/289 : ℚ) := by rw [w11phi_one (show Nat.Prime 17 by norm_num)]; norm_num
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB7 : w11phi 7 a7 ≤ (7/6 : ℚ) := by
      have h := w11phi_lt_sup (p := 7) (a := a7) (show Nat.Prime 7 by norm_num)
      norm_num at h
      exact h.le
    have hB11 : w11phi 11 a11 ≤ (11/10 : ℚ) := by
      have h := w11phi_lt_sup (p := 11) (a := a11) (show Nat.Prime 11 by norm_num)
      norm_num at h
      exact h.le
    have hB17 : w11phi 17 a17 ≤ (17/16 : ℚ) := by
      have h := w11phi_lt_sup (p := 17) (a := a17) (show Nat.Prime 17 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (13/9 : ℚ) * ((7/6 : ℚ) * ((11/10 : ℚ) * ((17/16 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp11 pp17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB11 hB17
    have hnum : (13/9 : ℚ) * ((7/6 : ℚ) * ((11/10 : ℚ) * ((17/16 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le1 : a3 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a3 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge2
      rwa [v3_2] at h
    have hB7 : (57/49 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha71
      rwa [v7_1] at h
    have hB11 : (133/121 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha111
      rwa [v11_1] at h
    have hB17 : (307/289 : ℚ) ≤ w11phi 17 a17 := by
      have h := w11phi_mono (p := 17) (show Nat.Prime 17 by norm_num) ha171
      rwa [v17_1] at h
    have hge : (121/81 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((307/289 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp11 pp17 hB3 hB7 hB11 hB17
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((307/289 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  omega

theorem w11_S3_7_11_19 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 7, 11, 19})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a7, ha7⟩ := (hexp 7 (by rw [hPF]; decide)).1
  obtain ⟨a11, ha11⟩ := (hexp 11 (by rw [hPF]; decide)).1
  obtain ⟨a19, ha19⟩ := (hexp 19 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha71 : 1 ≤ a7 := by have h := (hexp 7 (by rw [hPF]; decide)).2; rw [ha7] at h; omega
  have ha111 : 1 ≤ a11 := by have h := (hexp 11 (by rw [hPF]; decide)).2; rw [ha11] at h; omega
  have ha191 : 1 ≤ a19 := by have h := (hexp 19 (by rw [hPF]; decide)).2; rw [ha19] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 7 a7 * (w11phi 11 a11 * (w11phi 19 a19))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha7, ha11, ha19]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp7 : (0 : ℚ) ≤ w11phi 7 a7 := (w11phi_pos (show Nat.Prime 7 by norm_num)).le
  have pp11 : (0 : ℚ) ≤ w11phi 11 a11 := (w11phi_pos (show Nat.Prime 11 by norm_num)).le
  have pp19 : (0 : ℚ) ≤ w11phi 19 a19 := (w11phi_pos (show Nat.Prime 19 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v7_1 : w11phi 7 1 = (57/49 : ℚ) := by rw [w11phi_one (show Nat.Prime 7 by norm_num)]; norm_num
  have v11_1 : w11phi 11 1 = (133/121 : ℚ) := by rw [w11phi_one (show Nat.Prime 11 by norm_num)]; norm_num
  have v19_1 : w11phi 19 1 = (381/361 : ℚ) := by rw [w11phi_one (show Nat.Prime 19 by norm_num)]; norm_num
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB7 : w11phi 7 a7 ≤ (7/6 : ℚ) := by
      have h := w11phi_lt_sup (p := 7) (a := a7) (show Nat.Prime 7 by norm_num)
      norm_num at h
      exact h.le
    have hB11 : w11phi 11 a11 ≤ (11/10 : ℚ) := by
      have h := w11phi_lt_sup (p := 11) (a := a11) (show Nat.Prime 11 by norm_num)
      norm_num at h
      exact h.le
    have hB19 : w11phi 19 a19 ≤ (19/18 : ℚ) := by
      have h := w11phi_lt_sup (p := 19) (a := a19) (show Nat.Prime 19 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (13/9 : ℚ) * ((7/6 : ℚ) * ((11/10 : ℚ) * ((19/18 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp11 pp19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB11 hB19
    have hnum : (13/9 : ℚ) * ((7/6 : ℚ) * ((11/10 : ℚ) * ((19/18 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le1 : a3 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a3 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge2
      rwa [v3_2] at h
    have hB7 : (57/49 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha71
      rwa [v7_1] at h
    have hB11 : (133/121 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha111
      rwa [v11_1] at h
    have hB19 : (381/361 : ℚ) ≤ w11phi 19 a19 := by
      have h := w11phi_mono (p := 19) (show Nat.Prime 19 by norm_num) ha191
      rwa [v19_1] at h
    have hge : (121/81 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((381/361 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp11 pp19 hB3 hB7 hB11 hB19
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((381/361 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  omega

theorem w11_S3_7_11_23 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 7, 11, 23})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a7, ha7⟩ := (hexp 7 (by rw [hPF]; decide)).1
  obtain ⟨a11, ha11⟩ := (hexp 11 (by rw [hPF]; decide)).1
  obtain ⟨a23, ha23⟩ := (hexp 23 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha71 : 1 ≤ a7 := by have h := (hexp 7 (by rw [hPF]; decide)).2; rw [ha7] at h; omega
  have ha111 : 1 ≤ a11 := by have h := (hexp 11 (by rw [hPF]; decide)).2; rw [ha11] at h; omega
  have ha231 : 1 ≤ a23 := by have h := (hexp 23 (by rw [hPF]; decide)).2; rw [ha23] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 7 a7 * (w11phi 11 a11 * (w11phi 23 a23))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha7, ha11, ha23]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp7 : (0 : ℚ) ≤ w11phi 7 a7 := (w11phi_pos (show Nat.Prime 7 by norm_num)).le
  have pp11 : (0 : ℚ) ≤ w11phi 11 a11 := (w11phi_pos (show Nat.Prime 11 by norm_num)).le
  have pp23 : (0 : ℚ) ≤ w11phi 23 a23 := (w11phi_pos (show Nat.Prime 23 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_3 : w11phi 3 3 = (1093/729 : ℚ) := by rw [w11phi_three (show Nat.Prime 3 by norm_num)]; norm_num
  have v7_1 : w11phi 7 1 = (57/49 : ℚ) := by rw [w11phi_one (show Nat.Prime 7 by norm_num)]; norm_num
  have v7_2 : w11phi 7 2 = (2801/2401 : ℚ) := by rw [w11phi_two (show Nat.Prime 7 by norm_num)]; norm_num
  have v11_1 : w11phi 11 1 = (133/121 : ℚ) := by rw [w11phi_one (show Nat.Prime 11 by norm_num)]; norm_num
  have v23_1 : w11phi 23 1 = (553/529 : ℚ) := by rw [w11phi_one (show Nat.Prime 23 by norm_num)]; norm_num
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB7 : w11phi 7 a7 ≤ (7/6 : ℚ) := by
      have h := w11phi_lt_sup (p := 7) (a := a7) (show Nat.Prime 7 by norm_num)
      norm_num at h
      exact h.le
    have hB11 : w11phi 11 a11 ≤ (11/10 : ℚ) := by
      have h := w11phi_lt_sup (p := 11) (a := a11) (show Nat.Prime 11 by norm_num)
      norm_num at h
      exact h.le
    have hB23 : w11phi 23 a23 ≤ (23/22 : ℚ) := by
      have h := w11phi_lt_sup (p := 23) (a := a23) (show Nat.Prime 23 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (13/9 : ℚ) * ((7/6 : ℚ) * ((11/10 : ℚ) * ((23/22 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp11 pp23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB11 hB23
    have hnum : (13/9 : ℚ) * ((7/6 : ℚ) * ((11/10 : ℚ) * ((23/22 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le2 : a3 ≤ 2 := by
    by_contra hcon
    push_neg at hcon
    have hge3 : 3 ≤ a3 := by omega
    have hB3 : (1093/729 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge3
      rwa [v3_3] at h
    have hB7 : (57/49 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha71
      rwa [v7_1] at h
    have hB11 : (133/121 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha111
      rwa [v11_1] at h
    have hB23 : (553/529 : ℚ) ≤ w11phi 23 a23 := by
      have h := w11phi_mono (p := 23) (show Nat.Prime 23 by norm_num) ha231
      rwa [v23_1] at h
    have hge : (1093/729 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((553/529 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp11 pp23 hB3 hB7 hB11 hB23
    have hnum : (2 : ℚ) ≤ (1093/729 : ℚ) * ((57/49 : ℚ) * ((133/121 : ℚ) * ((553/529 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  have ha7le1 : a7 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a7 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha3ge2
      rwa [v3_2] at h
    have hB7 : (2801/2401 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) hge2
      rwa [v7_2] at h
    have hB11 : (133/121 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha111
      rwa [v11_1] at h
    have hB23 : (553/529 : ℚ) ≤ w11phi 23 a23 := by
      have h := w11phi_mono (p := 23) (show Nat.Prime 23 by norm_num) ha231
      rwa [v23_1] at h
    have hge : (121/81 : ℚ) * ((2801/2401 : ℚ) * ((133/121 : ℚ) * ((553/529 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp11 pp23 hB3 hB7 hB11 hB23
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((2801/2401 : ℚ) * ((133/121 : ℚ) * ((553/529 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  have ha7ge2 : 2 ≤ a7 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a7 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (121/81 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha3le2
      rwa [v3_2] at h
    have hB7 : w11phi 7 a7 ≤ (57/49 : ℚ) := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) hle1
      rwa [v7_1] at h
    have hB11 : w11phi 11 a11 ≤ (11/10 : ℚ) := by
      have h := w11phi_lt_sup (p := 11) (a := a11) (show Nat.Prime 11 by norm_num)
      norm_num at h
      exact h.le
    have hB23 : w11phi 23 a23 ≤ (23/22 : ℚ) := by
      have h := w11phi_lt_sup (p := 23) (a := a23) (show Nat.Prime 23 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (121/81 : ℚ) * ((57/49 : ℚ) * ((11/10 : ℚ) * ((23/22 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp11 pp23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB11 hB23
    have hnum : (121/81 : ℚ) * ((57/49 : ℚ) * ((11/10 : ℚ) * ((23/22 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  omega

theorem w11_S3_7_13_17 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 7, 13, 17})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a7, ha7⟩ := (hexp 7 (by rw [hPF]; decide)).1
  obtain ⟨a13, ha13⟩ := (hexp 13 (by rw [hPF]; decide)).1
  obtain ⟨a17, ha17⟩ := (hexp 17 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha71 : 1 ≤ a7 := by have h := (hexp 7 (by rw [hPF]; decide)).2; rw [ha7] at h; omega
  have ha131 : 1 ≤ a13 := by have h := (hexp 13 (by rw [hPF]; decide)).2; rw [ha13] at h; omega
  have ha171 : 1 ≤ a17 := by have h := (hexp 17 (by rw [hPF]; decide)).2; rw [ha17] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 7 a7 * (w11phi 13 a13 * (w11phi 17 a17))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha7, ha13, ha17]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp7 : (0 : ℚ) ≤ w11phi 7 a7 := (w11phi_pos (show Nat.Prime 7 by norm_num)).le
  have pp13 : (0 : ℚ) ≤ w11phi 13 a13 := (w11phi_pos (show Nat.Prime 13 by norm_num)).le
  have pp17 : (0 : ℚ) ≤ w11phi 17 a17 := (w11phi_pos (show Nat.Prime 17 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_3 : w11phi 3 3 = (1093/729 : ℚ) := by rw [w11phi_three (show Nat.Prime 3 by norm_num)]; norm_num
  have v7_1 : w11phi 7 1 = (57/49 : ℚ) := by rw [w11phi_one (show Nat.Prime 7 by norm_num)]; norm_num
  have v7_2 : w11phi 7 2 = (2801/2401 : ℚ) := by rw [w11phi_two (show Nat.Prime 7 by norm_num)]; norm_num
  have v13_1 : w11phi 13 1 = (183/169 : ℚ) := by rw [w11phi_one (show Nat.Prime 13 by norm_num)]; norm_num
  have v13_2 : w11phi 13 2 = (30941/28561 : ℚ) := by rw [w11phi_two (show Nat.Prime 13 by norm_num)]; norm_num
  have v17_1 : w11phi 17 1 = (307/289 : ℚ) := by rw [w11phi_one (show Nat.Prime 17 by norm_num)]; norm_num
  have v17_2 : w11phi 17 2 = (88741/83521 : ℚ) := by rw [w11phi_two (show Nat.Prime 17 by norm_num)]; norm_num
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB7 : w11phi 7 a7 ≤ (7/6 : ℚ) := by
      have h := w11phi_lt_sup (p := 7) (a := a7) (show Nat.Prime 7 by norm_num)
      norm_num at h
      exact h.le
    have hB13 : w11phi 13 a13 ≤ (13/12 : ℚ) := by
      have h := w11phi_lt_sup (p := 13) (a := a13) (show Nat.Prime 13 by norm_num)
      norm_num at h
      exact h.le
    have hB17 : w11phi 17 a17 ≤ (17/16 : ℚ) := by
      have h := w11phi_lt_sup (p := 17) (a := a17) (show Nat.Prime 17 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (13/9 : ℚ) * ((7/6 : ℚ) * ((13/12 : ℚ) * ((17/16 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp13 pp17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB13 hB17
    have hnum : (13/9 : ℚ) * ((7/6 : ℚ) * ((13/12 : ℚ) * ((17/16 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le2 : a3 ≤ 2 := by
    by_contra hcon
    push_neg at hcon
    have hge3 : 3 ≤ a3 := by omega
    have hB3 : (1093/729 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge3
      rwa [v3_3] at h
    have hB7 : (57/49 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha71
      rwa [v7_1] at h
    have hB13 : (183/169 : ℚ) ≤ w11phi 13 a13 := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha131
      rwa [v13_1] at h
    have hB17 : (307/289 : ℚ) ≤ w11phi 17 a17 := by
      have h := w11phi_mono (p := 17) (show Nat.Prime 17 by norm_num) ha171
      rwa [v17_1] at h
    have hge : (1093/729 : ℚ) * ((57/49 : ℚ) * ((183/169 : ℚ) * ((307/289 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp13 pp17 hB3 hB7 hB13 hB17
    have hnum : (2 : ℚ) ≤ (1093/729 : ℚ) * ((57/49 : ℚ) * ((183/169 : ℚ) * ((307/289 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  have ha7le1 : a7 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a7 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha3ge2
      rwa [v3_2] at h
    have hB7 : (2801/2401 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) hge2
      rwa [v7_2] at h
    have hB13 : (183/169 : ℚ) ≤ w11phi 13 a13 := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha131
      rwa [v13_1] at h
    have hB17 : (307/289 : ℚ) ≤ w11phi 17 a17 := by
      have h := w11phi_mono (p := 17) (show Nat.Prime 17 by norm_num) ha171
      rwa [v17_1] at h
    have hge : (121/81 : ℚ) * ((2801/2401 : ℚ) * ((183/169 : ℚ) * ((307/289 : ℚ)))) ≤ I D := by
      rw [hIprod]
      exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp13 pp17 hB3 hB7 hB13 hB17
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((2801/2401 : ℚ) * ((183/169 : ℚ) * ((307/289 : ℚ)))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  have ha13ge2 : 2 ≤ a13 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a13 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (121/81 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha3le2
      rwa [v3_2] at h
    have hB7 : w11phi 7 a7 ≤ (57/49 : ℚ) := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha7le1
      rwa [v7_1] at h
    have hB13 : w11phi 13 a13 ≤ (183/169 : ℚ) := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) hle1
      rwa [v13_1] at h
    have hB17 : w11phi 17 a17 ≤ (17/16 : ℚ) := by
      have h := w11phi_lt_sup (p := 17) (a := a17) (show Nat.Prime 17 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (121/81 : ℚ) * ((57/49 : ℚ) * ((183/169 : ℚ) * ((17/16 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp13 pp17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB13 hB17
    have hnum : (121/81 : ℚ) * ((57/49 : ℚ) * ((183/169 : ℚ) * ((17/16 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha17ge2 : 2 ≤ a17 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a17 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (121/81 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha3le2
      rwa [v3_2] at h
    have hB7 : w11phi 7 a7 ≤ (57/49 : ℚ) := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha7le1
      rwa [v7_1] at h
    have hB13 : w11phi 13 a13 ≤ (13/12 : ℚ) := by
      have h := w11phi_lt_sup (p := 13) (a := a13) (show Nat.Prime 13 by norm_num)
      norm_num at h
      exact h.le
    have hB17 : w11phi 17 a17 ≤ (307/289 : ℚ) := by
      have h := w11phi_mono (p := 17) (show Nat.Prime 17 by norm_num) hle1
      rwa [v17_1] at h
    have hle : I D ≤ (121/81 : ℚ) * ((57/49 : ℚ) * ((13/12 : ℚ) * ((307/289 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp13 pp17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB13 hB17
    have hnum : (121/81 : ℚ) * ((57/49 : ℚ) * ((13/12 : ℚ) * ((307/289 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
    have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha3ge2
    rwa [v3_2] at h
  have hB7 : (57/49 : ℚ) ≤ w11phi 7 a7 := by
    have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha71
    rwa [v7_1] at h
  have hB13 : (30941/28561 : ℚ) ≤ w11phi 13 a13 := by
    have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha13ge2
    rwa [v13_2] at h
  have hB17 : (88741/83521 : ℚ) ≤ w11phi 17 a17 := by
    have h := w11phi_mono (p := 17) (show Nat.Prime 17 by norm_num) ha17ge2
    rwa [v17_2] at h
  have hge : (121/81 : ℚ) * ((57/49 : ℚ) * ((30941/28561 : ℚ) * ((88741/83521 : ℚ)))) ≤ I D := by
    rw [hIprod]
    exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp13 pp17 hB3 hB7 hB13 hB17
  have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((57/49 : ℚ) * ((30941/28561 : ℚ) * ((88741/83521 : ℚ)))) := by norm_num
  exact absurd (le_trans hnum hge) (not_le.mpr hIlt)

theorem w11_S3_7_13_19 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 7, 13, 19})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a7, ha7⟩ := (hexp 7 (by rw [hPF]; decide)).1
  obtain ⟨a13, ha13⟩ := (hexp 13 (by rw [hPF]; decide)).1
  obtain ⟨a19, ha19⟩ := (hexp 19 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha71 : 1 ≤ a7 := by have h := (hexp 7 (by rw [hPF]; decide)).2; rw [ha7] at h; omega
  have ha131 : 1 ≤ a13 := by have h := (hexp 13 (by rw [hPF]; decide)).2; rw [ha13] at h; omega
  have ha191 : 1 ≤ a19 := by have h := (hexp 19 (by rw [hPF]; decide)).2; rw [ha19] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 7 a7 * (w11phi 13 a13 * (w11phi 19 a19))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha7, ha13, ha19]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp7 : (0 : ℚ) ≤ w11phi 7 a7 := (w11phi_pos (show Nat.Prime 7 by norm_num)).le
  have pp13 : (0 : ℚ) ≤ w11phi 13 a13 := (w11phi_pos (show Nat.Prime 13 by norm_num)).le
  have pp19 : (0 : ℚ) ≤ w11phi 19 a19 := (w11phi_pos (show Nat.Prime 19 by norm_num)).le
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_3 : w11phi 3 3 = (1093/729 : ℚ) := by rw [w11phi_three (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_4 : w11phi 3 4 = (9841/6561 : ℚ) := by rw [w11phi_four (show Nat.Prime 3 by norm_num)]; norm_num
  have v7_1 : w11phi 7 1 = (57/49 : ℚ) := by rw [w11phi_one (show Nat.Prime 7 by norm_num)]; norm_num
  have v7_2 : w11phi 7 2 = (2801/2401 : ℚ) := by rw [w11phi_two (show Nat.Prime 7 by norm_num)]; norm_num
  have v13_1 : w11phi 13 1 = (183/169 : ℚ) := by rw [w11phi_one (show Nat.Prime 13 by norm_num)]; norm_num
  have v13_2 : w11phi 13 2 = (30941/28561 : ℚ) := by rw [w11phi_two (show Nat.Prime 13 by norm_num)]; norm_num
  have v19_1 : w11phi 19 1 = (381/361 : ℚ) := by rw [w11phi_one (show Nat.Prime 19 by norm_num)]; norm_num
  have v19_2 : w11phi 19 2 = (137561/130321 : ℚ) := by rw [w11phi_two (show Nat.Prime 19 by norm_num)]; norm_num
  have ha3ge3 : 3 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle2 : a3 ≤ 2 := by omega
    have hB3 : w11phi 3 a3 ≤ (121/81 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle2
      rwa [v3_2] at h
    have hB7 : w11phi 7 a7 ≤ (7/6 : ℚ) := by
      have h := w11phi_lt_sup (p := 7) (a := a7) (show Nat.Prime 7 by norm_num)
      norm_num at h
      exact h.le
    have hB13 : w11phi 13 a13 ≤ (13/12 : ℚ) := by
      have h := w11phi_lt_sup (p := 13) (a := a13) (show Nat.Prime 13 by norm_num)
      norm_num at h
      exact h.le
    have hB19 : w11phi 19 a19 ≤ (19/18 : ℚ) := by
      have h := w11phi_lt_sup (p := 19) (a := a19) (show Nat.Prime 19 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (121/81 : ℚ) * ((7/6 : ℚ) * ((13/12 : ℚ) * ((19/18 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp13 pp19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB13 hB19
    have hnum : (121/81 : ℚ) * ((7/6 : ℚ) * ((13/12 : ℚ) * ((19/18 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha7ge2 : 2 ≤ a7 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a7 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (3/2 : ℚ) := by
      have h := w11phi_lt_sup (p := 3) (a := a3) (show Nat.Prime 3 by norm_num)
      norm_num at h
      exact h.le
    have hB7 : w11phi 7 a7 ≤ (57/49 : ℚ) := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) hle1
      rwa [v7_1] at h
    have hB13 : w11phi 13 a13 ≤ (13/12 : ℚ) := by
      have h := w11phi_lt_sup (p := 13) (a := a13) (show Nat.Prime 13 by norm_num)
      norm_num at h
      exact h.le
    have hB19 : w11phi 19 a19 ≤ (19/18 : ℚ) := by
      have h := w11phi_lt_sup (p := 19) (a := a19) (show Nat.Prime 19 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (3/2 : ℚ) * ((57/49 : ℚ) * ((13/12 : ℚ) * ((19/18 : ℚ)))) := by
      rw [hIprod]
      exact w11le4 pp7 pp13 pp19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB13 hB19
    have hnum : (3/2 : ℚ) * ((57/49 : ℚ) * ((13/12 : ℚ) * ((19/18 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  by_cases h19 : a19 = 1
  · by_cases h13 : a13 = 1
    · -- a19=1, a13=1: I ≤ sup3*sup7*f13(1)*f19(1) < THR
      have hB3 : w11phi 3 a3 ≤ (3/2 : ℚ) := by
        have h := w11phi_lt_sup (p := 3) (a := a3) (show Nat.Prime 3 by norm_num)
        norm_num at h
        exact h.le
      have hB7 : w11phi 7 a7 ≤ (7/6 : ℚ) := by
        have h := w11phi_lt_sup (p := 7) (a := a7) (show Nat.Prime 7 by norm_num)
        norm_num at h
        exact h.le
      have hle131 : a13 ≤ 1 := by omega
      have hB13 : w11phi 13 a13 ≤ (183/169 : ℚ) := by
        have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) hle131
        rwa [v13_1] at h
      have hle191 : a19 ≤ 1 := by omega
      have hB19 : w11phi 19 a19 ≤ (381/361 : ℚ) := by
        have h := w11phi_mono (p := 19) (show Nat.Prime 19 by norm_num) hle191
        rwa [v19_1] at h
      have hle : I D ≤ (3/2 : ℚ) * ((7/6 : ℚ) * ((183/169 : ℚ) * ((381/361 : ℚ)))) := by
        rw [hIprod]
        exact w11le4 pp7 pp13 pp19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB13 hB19
      have hnum : (3/2 : ℚ) * ((7/6 : ℚ) * ((183/169 : ℚ) * ((381/361 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
      exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
    · have h13ge : 2 ≤ a13 := by omega
      by_cases h3 : a3 = 3
      · -- a19=1,a13≥2,a3=3: I ≤ f3(3)*sup7*sup13*f19(1) < THR
        have hle33 : a3 ≤ 3 := by omega
        have hB3 : w11phi 3 a3 ≤ (1093/729 : ℚ) := by
          have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle33
          rwa [v3_3] at h
        have hB7 : w11phi 7 a7 ≤ (7/6 : ℚ) := by
          have h := w11phi_lt_sup (p := 7) (a := a7) (show Nat.Prime 7 by norm_num)
          norm_num at h
          exact h.le
        have hB13 : w11phi 13 a13 ≤ (13/12 : ℚ) := by
          have h := w11phi_lt_sup (p := 13) (a := a13) (show Nat.Prime 13 by norm_num)
          norm_num at h
          exact h.le
        have hle191 : a19 ≤ 1 := by omega
        have hB19 : w11phi 19 a19 ≤ (381/361 : ℚ) := by
          have h := w11phi_mono (p := 19) (show Nat.Prime 19 by norm_num) hle191
          rwa [v19_1] at h
        have hle : I D ≤ (1093/729 : ℚ) * ((7/6 : ℚ) * ((13/12 : ℚ) * ((381/361 : ℚ)))) := by
          rw [hIprod]
          exact w11le4 pp7 pp13 pp19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB13 hB19
        have hnum : (1093/729 : ℚ) * ((7/6 : ℚ) * ((13/12 : ℚ) * ((381/361 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
        exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
      · have h3ge4 : 4 ≤ a3 := by omega
        -- a19=1,a13≥2,a3≥4: I ≥ f3(4)*f7(2)*f13(2)*f19(1) ≥ 2
        have hge34 : 4 ≤ a3 := by omega
        have hB3 : (9841/6561 : ℚ) ≤ w11phi 3 a3 := by
          have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge34
          rwa [v3_4] at h
        have hB7 : (2801/2401 : ℚ) ≤ w11phi 7 a7 := by
          have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha7ge2
          rwa [v7_2] at h
        have hge132 : 2 ≤ a13 := by omega
        have hB13 : (30941/28561 : ℚ) ≤ w11phi 13 a13 := by
          have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) hge132
          rwa [v13_2] at h
        have hB19 : (381/361 : ℚ) ≤ w11phi 19 a19 := by
          have h := w11phi_mono (p := 19) (show Nat.Prime 19 by norm_num) ha191
          rwa [v19_1] at h
        have hge : (9841/6561 : ℚ) * ((2801/2401 : ℚ) * ((30941/28561 : ℚ) * ((381/361 : ℚ)))) ≤ I D := by
          rw [hIprod]
          exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp13 pp19 hB3 hB7 hB13 hB19
        have hnum : (2 : ℚ) ≤ (9841/6561 : ℚ) * ((2801/2401 : ℚ) * ((30941/28561 : ℚ) * ((381/361 : ℚ)))) := by norm_num
        exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  · have h19ge : 2 ≤ a19 := by omega
    by_cases h13 : a13 = 1
    · by_cases h3 : a3 = 3
      · -- a19≥2,a13=1,a3=3: I ≤ f3(3)*sup7*f13(1)*sup19 < THR
        have hle33 : a3 ≤ 3 := by omega
        have hB3 : w11phi 3 a3 ≤ (1093/729 : ℚ) := by
          have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle33
          rwa [v3_3] at h
        have hB7 : w11phi 7 a7 ≤ (7/6 : ℚ) := by
          have h := w11phi_lt_sup (p := 7) (a := a7) (show Nat.Prime 7 by norm_num)
          norm_num at h
          exact h.le
        have hle131 : a13 ≤ 1 := by omega
        have hB13 : w11phi 13 a13 ≤ (183/169 : ℚ) := by
          have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) hle131
          rwa [v13_1] at h
        have hB19 : w11phi 19 a19 ≤ (19/18 : ℚ) := by
          have h := w11phi_lt_sup (p := 19) (a := a19) (show Nat.Prime 19 by norm_num)
          norm_num at h
          exact h.le
        have hle : I D ≤ (1093/729 : ℚ) * ((7/6 : ℚ) * ((183/169 : ℚ) * ((19/18 : ℚ)))) := by
          rw [hIprod]
          exact w11le4 pp7 pp13 pp19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB13 hB19
        have hnum : (1093/729 : ℚ) * ((7/6 : ℚ) * ((183/169 : ℚ) * ((19/18 : ℚ)))) < 2 - 1 / 100000000 := by norm_num
        exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
      · have h3ge4 : 4 ≤ a3 := by omega
        -- a19≥2,a13=1,a3≥4: I ≥ f3(4)*f7(2)*f13(1)*f19(2) ≥ 2
        have hge34 : 4 ≤ a3 := by omega
        have hB3 : (9841/6561 : ℚ) ≤ w11phi 3 a3 := by
          have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge34
          rwa [v3_4] at h
        have hB7 : (2801/2401 : ℚ) ≤ w11phi 7 a7 := by
          have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha7ge2
          rwa [v7_2] at h
        have hB13 : (183/169 : ℚ) ≤ w11phi 13 a13 := by
          have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha131
          rwa [v13_1] at h
        have hge192 : 2 ≤ a19 := by omega
        have hB19 : (137561/130321 : ℚ) ≤ w11phi 19 a19 := by
          have h := w11phi_mono (p := 19) (show Nat.Prime 19 by norm_num) hge192
          rwa [v19_2] at h
        have hge : (9841/6561 : ℚ) * ((2801/2401 : ℚ) * ((183/169 : ℚ) * ((137561/130321 : ℚ)))) ≤ I D := by
          rw [hIprod]
          exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp13 pp19 hB3 hB7 hB13 hB19
        have hnum : (2 : ℚ) ≤ (9841/6561 : ℚ) * ((2801/2401 : ℚ) * ((183/169 : ℚ) * ((137561/130321 : ℚ)))) := by norm_num
        exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
    · have h13ge : 2 ≤ a13 := by omega
      -- a19≥2,a13≥2: I ≥ f3(3)*f7(2)*f13(2)*f19(2) ≥ 2
      have hB3 : (1093/729 : ℚ) ≤ w11phi 3 a3 := by
        have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) ha3ge3
        rwa [v3_3] at h
      have hB7 : (2801/2401 : ℚ) ≤ w11phi 7 a7 := by
        have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha7ge2
        rwa [v7_2] at h
      have hge132 : 2 ≤ a13 := by omega
      have hB13 : (30941/28561 : ℚ) ≤ w11phi 13 a13 := by
        have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) hge132
        rwa [v13_2] at h
      have hge192 : 2 ≤ a19 := by omega
      have hB19 : (137561/130321 : ℚ) ≤ w11phi 19 a19 := by
        have h := w11phi_mono (p := 19) (show Nat.Prime 19 by norm_num) hge192
        rwa [v19_2] at h
      have hge : (1093/729 : ℚ) * ((2801/2401 : ℚ) * ((30941/28561 : ℚ) * ((137561/130321 : ℚ)))) ≤ I D := by
        rw [hIprod]
        exact w11le4 (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp13 pp19 hB3 hB7 hB13 hB19
      have hnum : (2 : ℚ) ≤ (1093/729 : ℚ) * ((2801/2401 : ℚ) * ((30941/28561 : ℚ) * ((137561/130321 : ℚ)))) := by norm_num
      exact absurd (le_trans hnum hge) (not_le.mpr hIlt)

theorem w11_S3_7_17_19_23 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 7, 17, 19, 23})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a7, ha7⟩ := (hexp 7 (by rw [hPF]; decide)).1
  obtain ⟨a17, ha17⟩ := (hexp 17 (by rw [hPF]; decide)).1
  obtain ⟨a19, ha19⟩ := (hexp 19 (by rw [hPF]; decide)).1
  obtain ⟨a23, ha23⟩ := (hexp 23 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha71 : 1 ≤ a7 := by have h := (hexp 7 (by rw [hPF]; decide)).2; rw [ha7] at h; omega
  have ha171 : 1 ≤ a17 := by have h := (hexp 17 (by rw [hPF]; decide)).2; rw [ha17] at h; omega
  have ha191 : 1 ≤ a19 := by have h := (hexp 19 (by rw [hPF]; decide)).2; rw [ha19] at h; omega
  have ha231 : 1 ≤ a23 := by have h := (hexp 23 (by rw [hPF]; decide)).2; rw [ha23] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 7 a7 * (w11phi 17 a17 * (w11phi 19 a19 * (w11phi 23 a23)))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha7, ha17, ha19, ha23]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp7 : (0 : ℚ) ≤ w11phi 7 a7 := (w11phi_pos (show Nat.Prime 7 by norm_num)).le
  have pp17 : (0 : ℚ) ≤ w11phi 17 a17 := (w11phi_pos (show Nat.Prime 17 by norm_num)).le
  have pp19 : (0 : ℚ) ≤ w11phi 19 a19 := (w11phi_pos (show Nat.Prime 19 by norm_num)).le
  have pp23 : (0 : ℚ) ≤ w11phi 23 a23 := (w11phi_pos (show Nat.Prime 23 by norm_num)).le
  have v3_1 : w11phi 3 1 = (13/9 : ℚ) := by rw [w11phi_one (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v7_1 : w11phi 7 1 = (57/49 : ℚ) := by rw [w11phi_one (show Nat.Prime 7 by norm_num)]; norm_num
  have v17_1 : w11phi 17 1 = (307/289 : ℚ) := by rw [w11phi_one (show Nat.Prime 17 by norm_num)]; norm_num
  have v19_1 : w11phi 19 1 = (381/361 : ℚ) := by rw [w11phi_one (show Nat.Prime 19 by norm_num)]; norm_num
  have v23_1 : w11phi 23 1 = (553/529 : ℚ) := by rw [w11phi_one (show Nat.Prime 23 by norm_num)]; norm_num
  have ha3ge2 : 2 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle1 : a3 ≤ 1 := by omega
    have hB3 : w11phi 3 a3 ≤ (13/9 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle1
      rwa [v3_1] at h
    have hB7 : w11phi 7 a7 ≤ (7/6 : ℚ) := by
      have h := w11phi_lt_sup (p := 7) (a := a7) (show Nat.Prime 7 by norm_num)
      norm_num at h
      exact h.le
    have hB17 : w11phi 17 a17 ≤ (17/16 : ℚ) := by
      have h := w11phi_lt_sup (p := 17) (a := a17) (show Nat.Prime 17 by norm_num)
      norm_num at h
      exact h.le
    have hB19 : w11phi 19 a19 ≤ (19/18 : ℚ) := by
      have h := w11phi_lt_sup (p := 19) (a := a19) (show Nat.Prime 19 by norm_num)
      norm_num at h
      exact h.le
    have hB23 : w11phi 23 a23 ≤ (23/22 : ℚ) := by
      have h := w11phi_lt_sup (p := 23) (a := a23) (show Nat.Prime 23 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (13/9 : ℚ) * ((7/6 : ℚ) * ((17/16 : ℚ) * ((19/18 : ℚ) * ((23/22 : ℚ))))) := by
      rw [hIprod]
      exact w11le5 pp7 pp17 pp19 pp23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB7 hB17 hB19 hB23
    have hnum : (13/9 : ℚ) * ((7/6 : ℚ) * ((17/16 : ℚ) * ((19/18 : ℚ) * ((23/22 : ℚ))))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le1 : a3 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : 2 ≤ a3 := by omega
    have hB3 : (121/81 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge2
      rwa [v3_2] at h
    have hB7 : (57/49 : ℚ) ≤ w11phi 7 a7 := by
      have h := w11phi_mono (p := 7) (show Nat.Prime 7 by norm_num) ha71
      rwa [v7_1] at h
    have hB17 : (307/289 : ℚ) ≤ w11phi 17 a17 := by
      have h := w11phi_mono (p := 17) (show Nat.Prime 17 by norm_num) ha171
      rwa [v17_1] at h
    have hB19 : (381/361 : ℚ) ≤ w11phi 19 a19 := by
      have h := w11phi_mono (p := 19) (show Nat.Prime 19 by norm_num) ha191
      rwa [v19_1] at h
    have hB23 : (553/529 : ℚ) ≤ w11phi 23 a23 := by
      have h := w11phi_mono (p := 23) (show Nat.Prime 23 by norm_num) ha231
      rwa [v23_1] at h
    have hge : (121/81 : ℚ) * ((57/49 : ℚ) * ((307/289 : ℚ) * ((381/361 : ℚ) * ((553/529 : ℚ))))) ≤ I D := by
      rw [hIprod]
      exact w11le5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) pp3 pp7 pp17 pp19 pp23 hB3 hB7 hB17 hB19 hB23
    have hnum : (2 : ℚ) ≤ (121/81 : ℚ) * ((57/49 : ℚ) * ((307/289 : ℚ) * ((381/361 : ℚ) * ((553/529 : ℚ))))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  omega

theorem w11_S3_11_13_17_19 {D : ℕ} (hD : D ≠ 0) (hPF : D.primeFactors = {3, 11, 13, 17, 19})
    (hexp : ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p)
    (hIlt : I D < 2) (hIgt : 2 - 1 / 100000000 < I D) : False := by
  obtain ⟨a3, ha3⟩ := (hexp 3 (by rw [hPF]; decide)).1
  obtain ⟨a11, ha11⟩ := (hexp 11 (by rw [hPF]; decide)).1
  obtain ⟨a13, ha13⟩ := (hexp 13 (by rw [hPF]; decide)).1
  obtain ⟨a17, ha17⟩ := (hexp 17 (by rw [hPF]; decide)).1
  obtain ⟨a19, ha19⟩ := (hexp 19 (by rw [hPF]; decide)).1
  have ha31 : 1 ≤ a3 := by have h := (hexp 3 (by rw [hPF]; decide)).2; rw [ha3] at h; omega
  have ha111 : 1 ≤ a11 := by have h := (hexp 11 (by rw [hPF]; decide)).2; rw [ha11] at h; omega
  have ha131 : 1 ≤ a13 := by have h := (hexp 13 (by rw [hPF]; decide)).2; rw [ha13] at h; omega
  have ha171 : 1 ≤ a17 := by have h := (hexp 17 (by rw [hPF]; decide)).2; rw [ha17] at h; omega
  have ha191 : 1 ≤ a19 := by have h := (hexp 19 (by rw [hPF]; decide)).2; rw [ha19] at h; omega
  have hIprod : I D = w11phi 3 a3 * (w11phi 11 a11 * (w11phi 13 a13 * (w11phi 17 a17 * (w11phi 19 a19)))) := by
    rw [w508_I_eq_prod hD, hPF, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ha3, ha11, ha13, ha17, ha19]
    unfold w11phi
    simp only [two_mul]
  have pp3 : (0 : ℚ) ≤ w11phi 3 a3 := (w11phi_pos (show Nat.Prime 3 by norm_num)).le
  have pp11 : (0 : ℚ) ≤ w11phi 11 a11 := (w11phi_pos (show Nat.Prime 11 by norm_num)).le
  have pp13 : (0 : ℚ) ≤ w11phi 13 a13 := (w11phi_pos (show Nat.Prime 13 by norm_num)).le
  have pp17 : (0 : ℚ) ≤ w11phi 17 a17 := (w11phi_pos (show Nat.Prime 17 by norm_num)).le
  have pp19 : (0 : ℚ) ≤ w11phi 19 a19 := (w11phi_pos (show Nat.Prime 19 by norm_num)).le
  have v3_2 : w11phi 3 2 = (121/81 : ℚ) := by rw [w11phi_two (show Nat.Prime 3 by norm_num)]; norm_num
  have v3_3 : w11phi 3 3 = (1093/729 : ℚ) := by rw [w11phi_three (show Nat.Prime 3 by norm_num)]; norm_num
  have v11_1 : w11phi 11 1 = (133/121 : ℚ) := by rw [w11phi_one (show Nat.Prime 11 by norm_num)]; norm_num
  have v13_1 : w11phi 13 1 = (183/169 : ℚ) := by rw [w11phi_one (show Nat.Prime 13 by norm_num)]; norm_num
  have v17_1 : w11phi 17 1 = (307/289 : ℚ) := by rw [w11phi_one (show Nat.Prime 17 by norm_num)]; norm_num
  have v19_1 : w11phi 19 1 = (381/361 : ℚ) := by rw [w11phi_one (show Nat.Prime 19 by norm_num)]; norm_num
  have ha3ge3 : 3 ≤ a3 := by
    by_contra hcon
    push_neg at hcon
    have hle2 : a3 ≤ 2 := by omega
    have hB3 : w11phi 3 a3 ≤ (121/81 : ℚ) := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hle2
      rwa [v3_2] at h
    have hB11 : w11phi 11 a11 ≤ (11/10 : ℚ) := by
      have h := w11phi_lt_sup (p := 11) (a := a11) (show Nat.Prime 11 by norm_num)
      norm_num at h
      exact h.le
    have hB13 : w11phi 13 a13 ≤ (13/12 : ℚ) := by
      have h := w11phi_lt_sup (p := 13) (a := a13) (show Nat.Prime 13 by norm_num)
      norm_num at h
      exact h.le
    have hB17 : w11phi 17 a17 ≤ (17/16 : ℚ) := by
      have h := w11phi_lt_sup (p := 17) (a := a17) (show Nat.Prime 17 by norm_num)
      norm_num at h
      exact h.le
    have hB19 : w11phi 19 a19 ≤ (19/18 : ℚ) := by
      have h := w11phi_lt_sup (p := 19) (a := a19) (show Nat.Prime 19 by norm_num)
      norm_num at h
      exact h.le
    have hle : I D ≤ (121/81 : ℚ) * ((11/10 : ℚ) * ((13/12 : ℚ) * ((17/16 : ℚ) * ((19/18 : ℚ))))) := by
      rw [hIprod]
      exact w11le5 pp11 pp13 pp17 pp19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB3 hB11 hB13 hB17 hB19
    have hnum : (121/81 : ℚ) * ((11/10 : ℚ) * ((13/12 : ℚ) * ((17/16 : ℚ) * ((19/18 : ℚ))))) < 2 - 1 / 100000000 := by norm_num
    exact absurd hIgt (not_lt.mpr (le_trans hle hnum.le))
  have ha3le2 : a3 ≤ 2 := by
    by_contra hcon
    push_neg at hcon
    have hge3 : 3 ≤ a3 := by omega
    have hB3 : (1093/729 : ℚ) ≤ w11phi 3 a3 := by
      have h := w11phi_mono (p := 3) (show Nat.Prime 3 by norm_num) hge3
      rwa [v3_3] at h
    have hB11 : (133/121 : ℚ) ≤ w11phi 11 a11 := by
      have h := w11phi_mono (p := 11) (show Nat.Prime 11 by norm_num) ha111
      rwa [v11_1] at h
    have hB13 : (183/169 : ℚ) ≤ w11phi 13 a13 := by
      have h := w11phi_mono (p := 13) (show Nat.Prime 13 by norm_num) ha131
      rwa [v13_1] at h
    have hB17 : (307/289 : ℚ) ≤ w11phi 17 a17 := by
      have h := w11phi_mono (p := 17) (show Nat.Prime 17 by norm_num) ha171
      rwa [v17_1] at h
    have hB19 : (381/361 : ℚ) ≤ w11phi 19 a19 := by
      have h := w11phi_mono (p := 19) (show Nat.Prime 19 by norm_num) ha191
      rwa [v19_1] at h
    have hge : (1093/729 : ℚ) * ((133/121 : ℚ) * ((183/169 : ℚ) * ((307/289 : ℚ) * ((381/361 : ℚ))))) ≤ I D := by
      rw [hIprod]
      exact w11le5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) pp3 pp11 pp13 pp17 pp19 hB3 hB11 hB13 hB17 hB19
    have hnum : (2 : ℚ) ≤ (1093/729 : ℚ) * ((133/121 : ℚ) * ((183/169 : ℚ) * ((307/289 : ℚ) * ((381/361 : ℚ))))) := by norm_num
    exact absurd (le_trans hnum hge) (not_le.mpr hIlt)
  omega

/-- **F2 recursion (wave-11)**: no odd 23-smooth `D > 10^8` with `sigma D + 1 = 2D`.
Cites `w9_support_mem_twelve`; the 12 supports are discharged by the bootstrap bounds. -/
theorem w11_f2_recursion {D : ℕ} (hbig : 100000000 < D) (hodd : Odd D)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 23) (hσD : sigma D + 1 = 2 * D) : False := by
  obtain ⟨hsupp, hexp⟩ := w9_support_mem_twelve hbig hodd hpmax hσD
  have hD0 : D ≠ 0 := by omega
  have hIQ : I D = 2 - 1 / (D : ℚ) := by
    have hσQ : (sigma D : ℚ) + 1 = 2 * (D : ℚ) := by exact_mod_cast hσD
    unfold I
    field_simp
    linarith
  have hIlt : I D < 2 := by
    rw [hIQ]
    have hpos : (0 : ℚ) < 1 / (D : ℚ) := by
      apply one_div_pos.mpr
      exact_mod_cast (by omega : 0 < D)
    linarith
  have hIgt : 2 - 1 / 100000000 < I D := by
    rw [hIQ]
    have h1 : (1 : ℚ) / (D : ℚ) < 1 / 100000000 :=
      one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hbig)
    linarith
  simp only [w9Supp12f, Finset.mem_insert, Finset.mem_singleton] at hsupp
  rcases hsupp with h | h | h | h | h | h | h | h | h | h | h | h
  · exact w11_S3_5_11 hD0 h hexp hIlt hIgt
  · exact w11_S3_5_13 hD0 h hexp hIlt hIgt
  · exact w11_S3_5_17_23 hD0 h hexp hIlt hIgt
  · exact w11_S3_5_19_23 hD0 h hexp hIlt hIgt
  · exact w11_S3_7_11_13 hD0 h hexp hIlt hIgt
  · exact w11_S3_7_11_17 hD0 h hexp hIlt hIgt
  · exact w11_S3_7_11_19 hD0 h hexp hIlt hIgt
  · exact w11_S3_7_11_23 hD0 h hexp hIlt hIgt
  · exact w11_S3_7_13_17 hD0 h hexp hIlt hIgt
  · exact w11_S3_7_13_19 hD0 h hexp hIlt hIgt
  · exact w11_S3_7_17_19_23 hD0 h hexp hIlt hIgt
  · exact w11_S3_11_13_17_19 hD0 h hexp hIlt hIgt

/-- Statement form `sigma D = 2D - 1`. -/
theorem w11_f2_of_sigma_eq_sub_one {D : ℕ} (hbig : 100000000 < D) (hodd : Odd D)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 23) (hσD : sigma D = 2 * D - 1) : False :=
  w11_f2_recursion hbig hodd hpmax (by omega)

end Erdos470
