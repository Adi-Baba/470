import Erdos470.StepCost53d
import Erdos470.StepCost53g
import Mathlib.Tactic

namespace Erdos470


/-!
# Wave-19 generic lemmas for the sharp StepGap proof (Phase 7, analytic)

Replaces the false `w19PairingNumeric` (pairing bound over divisors of `D`
alone) by exact divisor-family lower bounds for `Ψ'_M` over `D` together
with the complement radical `R0 ∣ M/D`:

* `w20_pairing_eq`: `Σ_{u∣D, m·u≤D} u = D·Σ_{e∣D, e≥m} 1/e` (divisor pairing).
* `w20_sum_inv_eq_I`: `Σ_{e∣D} 1/e = I(D)`.
* `w20_sum_inv_le`: `Σ_{e∣D, e<c} 1/e ≤ Fprod_κ(S,c) − Cross2(S,c)` where
  `Fprod_κ = ∏_{p∈S} Σ_{k≤κ_p} p^{-k}` (product bound over exponent tuples)
  minus the squarefree cross terms `1/(ab)` (`ab ≥ c`, `a<b` in `S`, `a,b<c`),
  which are disjoint from the `{e<c}` tuples inside the product expansion.
* `w20_Psi_ge_family`: `Ψ'_N(X+1) ≥ Σ_{s∣R0} s·Σ_{u∣D, s·u≤X} u` for `R0 ∣ N/D`
  coprime to `D` (disjoint divisor family `s·u`).
* `w20_Psi_ge_excess`: excess-exponent family for the `S′=PV, q∣D` case:
  `Ψ'_N(D+1) ≥ σ(D) + p·D·Σ_{e∣E, e≥p} 1/e` for the cofactor `E = D/p^{v_p(D)}`
  when `p^{v_p+1}·E ∣ N`.
* `w20_I_eq_prod` / `w20_prod_f_le_I`: `I(D) = ∏_{p∈supp} Σ_{k≤v_p} p^{-k}` and
  the monotone lower bound used for the thresholds `t0(S)`.
-/


open Finset

/-- Exponent cap function: `log_p(c-1)`, capped at `1` on the finset `C`. -/
def w20Kappa (c : ℕ) (C : Finset ℕ) (p : ℕ) : ℕ :=
  if p ∈ C then min 1 (Nat.log p (c - 1)) else Nat.log p (c - 1)

/-- Product bound `∏_{p∈S} Σ_{k≤κ_p} (1/p)^k`. -/
def w20Fprod (S : Finset ℕ) (κ : ℕ → ℕ) : ℚ :=
  ∏ p ∈ S, ∑ k ∈ Finset.range (κ p + 1), (1 / (p : ℚ)) ^ k

/-- Squarefree cross terms: `Σ_{a<b in S, ab≥c, a,b<c} 1/(ab)`. -/
def w20Cross2 (S : Finset ℕ) (c : ℕ) : ℚ :=
  ∑ x ∈ (S ×ˢ S).filter (fun x => x.1 < x.2 ∧ c ≤ x.1 * x.2 ∧ x.1 < c ∧ x.2 < c),
    (1 / ((x.1 * x.2 : ℕ) : ℚ))

theorem w20Cross2_nonneg {S : Finset ℕ} {c : ℕ} : 0 ≤ w20Cross2 S c := by
  unfold w20Cross2
  apply Finset.sum_nonneg
  intro x _
  positivity

/-- Injection form of subset-sum comparison over `ℚ`. -/
theorem w20_sum_le_of_injOn {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℚ} {g : β → ℚ} {φ : α → β}
    (hmaps : ∀ a ∈ s, φ a ∈ t) (hval : ∀ a ∈ s, f a ≤ g (φ a))
    (hinj : ∀ a ∈ s, ∀ b ∈ s, φ a = φ b → a = b) (hgnn : ∀ b ∈ t, 0 ≤ g b) :
    (∑ a ∈ s, f a) ≤ ∑ b ∈ t, g b := by
  calc (∑ a ∈ s, f a) ≤ ∑ a ∈ s, g (φ a) := Finset.sum_le_sum hval
    _ = ∑ b ∈ s.image φ, g b :=
        (Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)).symm
    _ ≤ ∑ b ∈ t, g b :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps) (fun b hb _ => hgnn b hb)

theorem w20_exp_eq_zero_of_not_mem {n p : ℕ} (h : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  by_contra hne
  exact h (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)

theorem w20_exp_eq_zero_of_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) :
    n.factorization p = 0 := by
  by_contra hne
  have hmem : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
  exact h (Nat.mem_primeFactors.mp hmem).2.1

theorem w20_exp_eq_zero_of_not_prime {p n : ℕ} (h : ¬ p.Prime) :
    n.factorization p = 0 := by
  by_contra hne
  have hmem : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
  exact h (Nat.prime_of_mem_primeFactors hmem)

theorem w20_prime_dvd_of_exp_ne {a r : ℕ} (h : a.factorization r ≠ 0) :
    r.Prime ∧ r ∣ a := by
  have hmem : r ∈ a.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h
  exact ⟨Nat.prime_of_mem_primeFactors hmem, (Nat.mem_primeFactors.mp hmem).2.1⟩

theorem w20_exp_le_log {p e c : ℕ} (hp : p.Prime) (he : 0 < e) (hec : e < c) :
    e.factorization p ≤ Nat.log p (c - 1) := by
  apply Nat.le_log_of_pow_le hp.one_lt
  have hdvd : p ^ e.factorization p ∣ e := Nat.ordProj_dvd e p
  have hle : p ^ e.factorization p ≤ e := Nat.le_of_dvd he hdvd
  omega

/-- Product over a subtype finset equals product over the finset. -/
theorem w20_prod_subtype {S : Finset ℕ} {M : Type*} [CommMonoid M] (G : ℕ → M) :
    (∏ p : ↥S, G ↑p) = ∏ p ∈ S, G p := by
  rw [Finset.univ_eq_attach, Finset.prod_attach]

/-- Divisor pairing identity (ℚ): `Σ_{u∣D, m·u≤D} u = D·Σ_{e∣D, e≥m} 1/e`. -/
theorem w20_pairing_eq {D m : ℕ} (hD0 : 0 < D) :
    (∑ u ∈ D.divisors.filter (fun u => m * u ≤ D), (u : ℚ)) =
      (D : ℚ) * (∑ e ∈ D.divisors.filter (fun e => m ≤ e), (1 : ℚ) / (e : ℚ)) := by
  have hDne : D ≠ 0 := by omega
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun d _ => D / d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd ⊢
    rw [Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdvd, hd0⟩, hdle⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hD0
    refine ⟨⟨⟨d, (Nat.div_mul_cancel hdvd).symm⟩, hd0⟩, ?_⟩
    rw [Nat.le_div_iff_mul_le hdpos]
    exact hdle
  · intro d1 hd1 d2 hd2 h
    rw [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
    have e1 : d1 = D / (D / d1) := (Nat.div_div_self hd1.1.1 hDne).symm
    have e2 : d2 = D / (D / d2) := (Nat.div_div_self hd2.1.1 hDne).symm
    rw [e1, e2, h]
  · intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    obtain ⟨⟨hedvd, hed0⟩, heq⟩ := he
    refine ⟨D / e, ?_, Nat.div_div_self hedvd hDne⟩
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨e, (Nat.div_mul_cancel hedvd).symm⟩, hed0⟩, ?_⟩
    calc m * (D / e) ≤ e * (D / e) := Nat.mul_le_mul_right _ heq
      _ = (D / e) * e := mul_comm _ _
      _ ≤ D := Nat.div_mul_le_self D e
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hdvd := hd.1.1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hD0
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [Nat.cast_div hdvd hdq]
    field_simp

/-- `Σ_{e∣D} 1/e = I(D)`. -/
theorem w20_sum_inv_eq_I {D : ℕ} (hD0 : 0 < D) :
    (∑ e ∈ D.divisors, (1 : ℚ) / (e : ℚ)) = I D := by
  have hDne : D ≠ 0 := by omega
  have hDneQ : (D : ℚ) ≠ 0 := by exact_mod_cast hDne
  have hG1 := w20_pairing_eq (D := D) (m := 1) hD0
  have hf1 : D.divisors.filter (fun u => 1 * u ≤ D) = D.divisors := by
    apply Finset.filter_true_of_mem
    intro u hu
    rw [Nat.mem_divisors] at hu
    rw [one_mul]
    exact Nat.le_of_dvd hD0 hu.1
  have hf2 : D.divisors.filter (fun e => 1 ≤ e) = D.divisors := by
    apply Finset.filter_true_of_mem
    intro e he
    exact Nat.pos_of_mem_divisors he
  rw [hf1, hf2] at hG1
  have hσ : (sigma D : ℚ) = (D : ℚ) * I D := by
    unfold I
    exact (mul_div_cancel₀ _ hDneQ).symm
  have hsumσ : (∑ u ∈ D.divisors, (u : ℚ)) = (sigma D : ℚ) := by
    unfold sigma
    push_cast
    ring
  have hDeq : (D : ℚ) * (∑ e ∈ D.divisors, (1 : ℚ) / (e : ℚ)) = (D : ℚ) * I D := by
    linarith [hG1, hσ, hsumσ]
  exact mul_left_cancel₀ hDneQ hDeq

/-- The `p`-factor of `I`: geo sum identity. -/
theorem w20_f_eq {p : ℕ} (hp : p.Prime) (b : ℕ) :
    (∑ k ∈ Finset.range (b + 1), (1 / (p : ℚ)) ^ k) =
      ((p : ℚ) / ((p : ℚ) - 1)) * (1 - 1 / (p : ℚ) ^ (b + 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1 : (p : ℚ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
  have hx : (1 / (p : ℚ)) ≠ 1 := by simp [inv_eq_one, hp.one_lt.ne']
  have hgeo : (∑ k ∈ Finset.range (b + 1), (1 / (p : ℚ)) ^ k) * (1 - 1 / (p : ℚ)) =
      1 - (1 / (p : ℚ)) ^ (b + 1) := by
    have h := geom_sum_mul (1 / (p : ℚ)) (b + 1)
    linear_combination -h
  have hne : (1 - 1 / (p : ℚ)) ≠ 0 := sub_ne_zero.mpr (fun h => hx h.symm)
  have hsum : (∑ k ∈ Finset.range (b + 1), (1 / (p : ℚ)) ^ k) =
      (1 - (1 / (p : ℚ)) ^ (b + 1)) / (1 - 1 / (p : ℚ)) := by
    rw [eq_div_iff hne]
    exact hgeo
  rw [hsum]
  have hpow : (1 / (p : ℚ)) ^ (b + 1) = 1 / (p : ℚ) ^ (b + 1) := by
    rw [one_div, inv_pow, one_div]
  rw [hpow]
  have hpm1 : ((p : ℚ) - 1) ≠ 0 := sub_ne_zero.mpr hp1
  field_simp [hp0, hpm1]

theorem w20_f_le {p : ℕ} (hp : p.Prime) (b : ℕ) :
    (∑ k ∈ Finset.range (b + 1), (1 / (p : ℚ)) ^ k) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hpm1 : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  have hnn : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := div_nonneg hp0.le hpm1
  rw [w20_f_eq hp b]
  have hle : (1 - 1 / (p : ℚ) ^ (b + 1)) ≤ 1 := by
    have h1 : (0 : ℚ) ≤ 1 / (p : ℚ) ^ (b + 1) := by positivity
    linarith
  calc ((p : ℚ) / ((p : ℚ) - 1)) * (1 - 1 / (p : ℚ) ^ (b + 1))
      ≤ ((p : ℚ) / ((p : ℚ) - 1)) * 1 := mul_le_mul_of_nonneg_left hle hnn
    _ = (p : ℚ) / ((p : ℚ) - 1) := mul_one _

/-- `I(D)` as a product of geo sums over its support. -/
theorem w20_I_eq_prod {D : ℕ} (hD : D ≠ 0) :
    I D = ∏ p ∈ D.primeFactors,
      ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k := by
  rw [w18_I_formula hD]
  unfold w15Pi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  exact (w20_f_eq (Nat.prime_of_mem_primeFactors hp) _).symm

/-- Monotone lower bound: `∏_{p∈supp} f_p(L_p) ≤ I(D)` if `L_p ≤ v_p(D)`. -/
theorem w20_prod_f_le_I {D : ℕ} (hD : D ≠ 0) {L : ℕ → ℕ}
    (hL : ∀ p ∈ D.primeFactors, L p ≤ D.factorization p) :
    (∏ p ∈ D.primeFactors, ∑ k ∈ Finset.range (L p + 1), (1 / (p : ℚ)) ^ k) ≤ I D := by
  rw [w20_I_eq_prod hD]
  apply Finset.prod_le_prod
  · intro p _
    apply Finset.sum_nonneg
    intro k _
    positivity
  · intro p hp
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      have hpk := hL p hp
      omega
    · intro k _ _
      positivity

theorem w20_I_lt_two_of_sigma2 {D : ℕ} (hσ2 : sigma D + 2 ≤ 2 * D) (hD0 : 0 < D) :
    I D < 2 := by
  have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD0
  unfold I
  rw [div_lt_iff₀ hDpos]
  have hlt : sigma D < 2 * D := by omega
  have hltQ : (sigma D : ℚ) < ((2 * D : ℕ) : ℚ) := by exact_mod_cast hlt
  push_cast at hltQ
  linarith [hltQ]

theorem w20_sigma_eq {D : ℕ} (hD0 : 0 < D) : (sigma D : ℚ) = (D : ℚ) * I D := by
  have hDneQ : (D : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  unfold I
  exact (mul_div_cancel₀ _ hDneQ).symm

/-- Amax bound: `Σ_{e∣D, e<c} 1/e ≤ Fprod_κ(S,c) − Cross2(S,c)`. -/
theorem w20_sum_inv_le {D c : ℕ} {C : Finset ℕ} (hD0 : D ≠ 0) (hc : 1 < c)
    (hκb : ∀ p ∈ D.primeFactors, ∀ e ∈ D.divisors, e < c →
      e.factorization p ≤ w20Kappa c C p) :
    (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) ≤
      w20Fprod D.primeFactors (w20Kappa c C) - w20Cross2 D.primeFactors c := by
  classical
  set S := D.primeFactors with hSdef
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
  have hκlog : ∀ p, w20Kappa c C p ≤ Nat.log p (c - 1) := by
    intro p
    unfold w20Kappa
    split_ifs with h
    · exact min_le_right _ _
    · exact le_rfl
  have hκ1 : ∀ p ∈ S, p < c → 1 ≤ w20Kappa c C p := by
    intro p hpS hpc
    have hpprime := Nat.prime_of_mem_primeFactors hpS
    have hlog1 : 1 ≤ Nat.log p (c - 1) :=
      (Nat.le_log_iff_pow_le hpprime.one_lt (show c - 1 ≠ 0 by omega)).mpr
        (by rw [pow_one]; omega)
    unfold w20Kappa
    split_ifs with h
    · exact le_min le_rfl hlog1
    · exact hlog1
  -- key facts about divisors `e` of `D` below `c`
  have key : ∀ e ∈ D.divisors.filter (fun e => e < c),
      e ∣ D ∧ e < c ∧ (∏ p ∈ S, p ^ (e.factorization p)) = e ∧
        (1 / (e : ℚ)) = ∏ p ∈ S, (1 / (p : ℚ)) ^ (e.factorization p) := by
    intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    obtain ⟨⟨hedvd, -⟩, hec⟩ := he
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos hedvd hDpos
    have heS : e.primeFactors ⊆ S := Nat.primeFactors_mono hedvd hD0
    have hprod_e : (∏ p ∈ S, p ^ (e.factorization p)) = e := by
      calc (∏ p ∈ S, p ^ (e.factorization p))
          = ∏ p ∈ e.primeFactors, p ^ (e.factorization p) :=
            (Finset.prod_subset heS (fun p _ hpnot => by
            have hexp0 : e.factorization p = 0 := by
              by_cases hpp : p.Prime
              · apply w20_exp_eq_zero_of_not_dvd hpp
                intro hpdvde
                exact hpnot (Nat.mem_primeFactors.mpr ⟨hpp, hpdvde, by omega⟩)
              · exact w20_exp_eq_zero_of_not_prime hpp
            rw [hexp0, pow_zero])).symm
        _ = e := (Nat.prod_primeFactors_pow_factorization (n := e) (by omega)).symm
    have hcast : (e : ℚ) = ∏ p ∈ S, (p : ℚ) ^ (e.factorization p) := by
      exact_mod_cast hprod_e.symm
    refine ⟨hedvd, hec, hprod_e, ?_⟩
    calc (1 / (e : ℚ)) = ((∏ p ∈ S, (p : ℚ) ^ (e.factorization p))⁻¹) := by
          rw [hcast, one_div]
      _ = ∏ p ∈ S, ((p : ℚ) ^ (e.factorization p))⁻¹ := by rw [Finset.prod_inv_distrib]
      _ = ∏ p ∈ S, (1 / (p : ℚ)) ^ (e.factorization p) :=
          Finset.prod_congr rfl (fun p _ => by rw [one_div, inv_pow])
  -- product expansion of Fprod
  have hFprod : w20Fprod S (w20Kappa c C) =
      ∑ f ∈ Fintype.piFinset (fun p : ↥S => Finset.range (w20Kappa c C ↑p + 1)),
        ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (f p) := by
    unfold w20Fprod
    rw [← w20_prod_subtype (fun p => ∑ k ∈ Finset.range (w20Kappa c C p + 1), (1 / (p : ℚ)) ^ k)]
    exact Finset.prod_univ_sum _ _
  have hpart : (∑ f ∈ Fintype.piFinset (fun p : ↥S => Finset.range (w20Kappa c C ↑p + 1)),
        ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (f p)) =
      (∑ f ∈ (Fintype.piFinset (fun p : ↥S => Finset.range (w20Kappa c C ↑p + 1))).filter
          (fun f => ∏ p : ↥S, (↑p : ℕ) ^ (f p) < c), ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (f p)) +
        (∑ f ∈ (Fintype.piFinset (fun p : ↥S => Finset.range (w20Kappa c C ↑p + 1))).filter
          (fun f => ¬ ∏ p : ↥S, (↑p : ℕ) ^ (f p) < c), ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (f p)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hgnn : ∀ f ∈ Fintype.piFinset (fun p : ↥S => Finset.range (w20Kappa c C ↑p + 1)),
      (0 : ℚ) ≤ ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (f p) := by
    intro f _
    apply Finset.prod_nonneg
    intro p _
    positivity
  -- A-part dominates the divisor sum
  have hAle : (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) ≤
      ∑ f ∈ (Fintype.piFinset (fun p : ↥S => Finset.range (w20Kappa c C ↑p + 1))).filter
          (fun f => ∏ p : ↥S, (↑p : ℕ) ^ (f p) < c), ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (f p) := by
    apply w20_sum_le_of_injOn (φ := fun e => fun p : ↥S => e.factorization ↑p)
    · intro e he
      obtain ⟨hedvd, hec, hprod_e, -⟩ := key e he
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro p
        refine Finset.mem_range.mpr (Nat.lt_succ.mpr ?_)
        exact hκb ↑p p.property e (Nat.mem_divisors.mpr ⟨hedvd, hD0⟩) hec
      · show (∏ p : ↥S, (↑p : ℕ) ^ (e.factorization ↑p)) < c
        have hpp : (∏ p : ↥S, (↑p : ℕ) ^ (e.factorization ↑p)) =
            ∏ p ∈ S, p ^ (e.factorization p) := by
          rw [Finset.univ_eq_attach]
          exact Finset.prod_attach S (fun n : ℕ => n ^ (e.factorization n))
        rw [hpp, hprod_e]
        exact hec
    · intro e he
      obtain ⟨-, -, -, hval⟩ := key e he
      refine le_of_eq ?_
      rw [hval]
      show (∏ p ∈ S, (1 / (p : ℚ)) ^ (e.factorization p)) =
        ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (e.factorization ↑p)
      rw [Finset.univ_eq_attach]
      exact (Finset.prod_attach S (fun n : ℕ => (1 / (n : ℚ)) ^ (e.factorization n))).symm
    · intro e he e' he' hφ
      obtain ⟨hedvd, -, -, -⟩ := key e he
      obtain ⟨he'dvd, -, -, -⟩ := key e' he'
      have hepos : 0 < e := Nat.pos_of_dvd_of_pos hedvd hDpos
      have he'pos : 0 < e' := Nat.pos_of_dvd_of_pos he'dvd hDpos
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro p
      by_cases hpS : p ∈ S
      · have h := congrFun hφ ⟨p, hpS⟩
        exact h
      · have h1 : e.factorization p = 0 := by
          by_cases hpp : p.Prime
          · apply w20_exp_eq_zero_of_not_dvd hpp
            intro hpdvde
            exact hpS (Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpdvde hedvd, hD0⟩)
          · exact w20_exp_eq_zero_of_not_prime hpp
        have h2 : e'.factorization p = 0 := by
          by_cases hpp : p.Prime
          · apply w20_exp_eq_zero_of_not_dvd hpp
            intro hpdvde
            exact hpS (Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpdvde he'dvd, hD0⟩)
          · exact w20_exp_eq_zero_of_not_prime hpp
        rw [h1, h2]
    · intro f hf
      exact hgnn f (Finset.mem_filter.mp hf).1
  -- B-part dominates Cross2
  have hBle : w20Cross2 S c ≤
      ∑ f ∈ (Fintype.piFinset (fun p : ↥S => Finset.range (w20Kappa c C ↑p + 1))).filter
          (fun f => ¬ ∏ p : ↥S, (↑p : ℕ) ^ (f p) < c), ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (f p) := by
    unfold w20Cross2
    apply w20_sum_le_of_injOn
      (φ := fun x => fun p : ↥S => if (↑p = x.1 ∨ ↑p = x.2) then 1 else 0)
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_product] at hx
      obtain ⟨⟨hx1S, hx2S⟩, hxlt, hxc, hx1c, hx2c⟩ := hx
      have hxne : x.1 ≠ x.2 := ne_of_lt hxlt
      have hsub : ({x.1, x.2} : Finset ℕ) ⊆ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hx1S
        · exact hx2S
      have hprod : (∏ p ∈ S, p ^ (if p = x.1 ∨ p = x.2 then 1 else 0)) = x.1 * x.2 := by
        rw [← Finset.prod_subset hsub (fun p _ hpnot => by
          have hcond : ¬ (p = x.1 ∨ p = x.2) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpnot
            exact hpnot
          rw [if_neg hcond, pow_zero])]
        rw [Finset.prod_pair hxne]
        simp [hxne]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro p
        refine Finset.mem_range.mpr (Nat.lt_succ.mpr ?_)
        by_cases hcond : (↑p = x.1 ∨ ↑p = x.2)
        · rw [if_pos hcond]
          rcases hcond with h | h
          · exact hκ1 ↑p p.property (by omega)
          · exact hκ1 ↑p p.property (by omega)
        · rw [if_neg hcond]
          exact Nat.zero_le _
      · show ¬ (∏ p : ↥S, (↑p : ℕ) ^ ((fun n : ℕ => if n = x.1 ∨ n = x.2 then 1 else 0) ↑p)) < c
        have hpp : (∏ p : ↥S, (↑p : ℕ) ^ ((fun n : ℕ => if n = x.1 ∨ n = x.2 then 1 else 0) ↑p)) =
            ∏ p ∈ S, p ^ (if p = x.1 ∨ p = x.2 then 1 else 0) := by
          rw [Finset.univ_eq_attach]
          exact Finset.prod_attach S (fun n : ℕ => n ^ (if n = x.1 ∨ n = x.2 then 1 else 0))
        rw [hpp, hprod]
        exact not_lt.mpr hxc
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_product] at hx
      obtain ⟨⟨hx1S, hx2S⟩, hxlt, -, -, -⟩ := hx
      have hxne : x.1 ≠ x.2 := ne_of_lt hxlt
      have hsub : ({x.1, x.2} : Finset ℕ) ⊆ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hx1S
        · exact hx2S
      refine le_of_eq ?_
      show (1 / ((x.1 * x.2 : ℕ) : ℚ)) =
        ∏ p : ↥S, (1 / (↑p : ℚ)) ^ ((fun n : ℕ => if n = x.1 ∨ n = x.2 then 1 else 0) ↑p)
      have hpp : (∏ p : ↥S, (1 / (↑p : ℚ)) ^
            ((fun n : ℕ => if n = x.1 ∨ n = x.2 then 1 else 0) ↑p)) =
          ∏ p ∈ S, (1 / (p : ℚ)) ^ (if p = x.1 ∨ p = x.2 then 1 else 0) := by
        rw [Finset.univ_eq_attach]
        exact Finset.prod_attach S
          (fun n : ℕ => (1 / (n : ℚ)) ^ (if n = x.1 ∨ n = x.2 then 1 else 0))
      rw [hpp]
      have hprodQ : (∏ p ∈ S, (1 / (p : ℚ)) ^ (if p = x.1 ∨ p = x.2 then 1 else 0)) =
          1 / ((x.1 * x.2 : ℕ) : ℚ) := by
        rw [← Finset.prod_subset hsub (fun p _ hpnot => by
          have hcond : ¬ (p = x.1 ∨ p = x.2) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpnot
            exact hpnot
          rw [if_neg hcond, pow_zero])]
        rw [Finset.prod_pair hxne]
        have h1 : x.1 ≠ 0 := (Nat.prime_of_mem_primeFactors hx1S).pos.ne'
        have h2 : x.2 ≠ 0 := (Nat.prime_of_mem_primeFactors hx2S).pos.ne'
        rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), pow_one, pow_one,
          one_div, one_div, one_div, Nat.cast_mul, mul_inv]
      rw [hprodQ]
    · intro x hx y hy hφ
      rw [Finset.mem_filter, Finset.mem_product] at hx hy
      obtain ⟨⟨hx1S, hx2S⟩, hxlt, -, -, -⟩ := hx
      obtain ⟨⟨hy1S, hy2S⟩, hylt, -, -, -⟩ := hy
      have h1 : x.1 = y.1 ∨ x.1 = y.2 := by
        have h := congrFun hφ ⟨x.1, hx1S⟩
        dsimp only at h
        rw [if_pos (Or.inl rfl)] at h
        by_cases hc : (x.1 = y.1 ∨ x.1 = y.2)
        · exact hc
        · rw [if_neg hc] at h
          norm_num at h
      have h2 : x.2 = y.1 ∨ x.2 = y.2 := by
        have h := congrFun hφ ⟨x.2, hx2S⟩
        dsimp only at h
        rw [if_pos (Or.inr rfl)] at h
        by_cases hc : (x.2 = y.1 ∨ x.2 = y.2)
        · exact hc
        · rw [if_neg hc] at h
          norm_num at h
      apply Prod.ext <;> rcases h1 with h | h <;> rcases h2 with h' | h' <;> omega
    · intro f hf
      exact hgnn f (Finset.mem_filter.mp hf).1
  have hFeq : w20Fprod S (w20Kappa c C) =
      (∑ f ∈ (Fintype.piFinset (fun p : ↥S => Finset.range (w20Kappa c C ↑p + 1))).filter
          (fun f => ∏ p : ↥S, (↑p : ℕ) ^ (f p) < c), ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (f p)) +
        (∑ f ∈ (Fintype.piFinset (fun p : ↥S => Finset.range (w20Kappa c C ↑p + 1))).filter
          (fun f => ¬ ∏ p : ↥S, (↑p : ℕ) ^ (f p) < c), ∏ p : ↥S, (1 / (↑p : ℚ)) ^ (f p)) := by
    rw [hFprod, hpart]
  linarith [hAle, hBle, hFeq]

/-- Slack split over `ℚ`: `Ψ'_{Mq}(D+1) = Ψ'_M(D+1) + q·Ψ'_M(D/q+1)`. -/
theorem w20_Psi_mul_prime {M q D : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M) (hM : M ≠ 0) :
    (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) := by
  have hΨ : ((Psi (M * q) (D + 1) : ℕ) : ℤ) =
      (Psi M (D + 1) : ℤ) + (q : ℤ) * (Psi M (D / q + 1) : ℤ) := by
    have h := slack_mul_prime hq hqn hM D
    unfold slack at h
    linarith [h]
  exact_mod_cast hΨ

theorem w20_sqrt_small {D : ℕ} (hgt : 100000000 < D) :
    Real.sqrt (41 * (D : ℝ) / 30) ≤ (D : ℝ) / 1000 := by
  have hD8 : (100000000 : ℝ) < (D : ℝ) := by exact_mod_cast hgt
  have hDnn : (0 : ℝ) ≤ (D : ℝ) := by positivity
  have h41 : (41 : ℝ) / 30 ≤ (D : ℝ) / 1000000 := by linarith [hD8]
  have h1 : 41 * (D : ℝ) / 30 ≤ ((D : ℝ) / 1000) ^ 2 := by
    calc 41 * (D : ℝ) / 30 = (D : ℝ) * (41 / 30) := by ring
      _ ≤ (D : ℝ) * ((D : ℝ) / 1000000) := mul_le_mul_of_nonneg_left h41 hDnn
      _ = ((D : ℝ) / 1000) ^ 2 := by ring
  calc Real.sqrt (41 * (D : ℝ) / 30) ≤ Real.sqrt (((D : ℝ) / 1000) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = (D : ℝ) / 1000 := Real.sqrt_sq (by positivity)

/-- Family bound: `Ψ'_N(X+1) ≥ Σ_{s∣R0} s·Σ_{u∣D, s·u≤X} u` for `R0 ∣ N/D`
coprime to `D`. -/
theorem w20_Psi_ge_family {N D R0 X : ℕ} (hN : N ≠ 0) (hD0 : D ≠ 0)
    (hDN : D ∣ N) (hR0 : R0 ∣ N / D) (hR0pos : 0 < R0)
    (hdisj : ∀ p : ℕ, p.Prime → p ∣ R0 → ¬ p ∣ D) :
    (∑ s ∈ R0.divisors, (s : ℚ) *
      ∑ u ∈ D.divisors.filter (fun u => s * u ≤ X), (u : ℚ)) ≤ (Psi N (X + 1) : ℚ) := by
  classical
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hNDpos : 0 < N / D := Nat.div_pos (Nat.le_of_dvd hNpos hDN) hDpos
  have hND0 : N / D ≠ 0 := by omega
  have hdvd_of_exp_ne : ∀ {a r : ℕ}, a.factorization r ≠ 0 → r.Prime ∧ r ∣ a :=
    fun h => w20_prime_dvd_of_exp_ne h
  have hzgen : ∀ {a b : ℕ}, a ∣ R0 → b ∣ D → ∀ r : ℕ,
      a.factorization r * b.factorization r = 0 := by
    intro a b ha hb r
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨hpr, hda⟩ := hdvd_of_exp_ne h1
    obtain ⟨-, hdb⟩ := hdvd_of_exp_ne h2
    exact hdisj r hpr (dvd_trans hda ha) (dvd_trans hdb hb)
  have hPsi : (Psi N (X + 1) : ℚ) =
      ∑ d ∈ N.divisors.filter (fun d => d ≤ X), (d : ℚ) := by
    rw [Psi_eq_sum_filter]
    push_cast
    rfl
  have hsumF : (∑ x ∈ (R0.divisors ×ˢ D.divisors).filter (fun x => x.1 * x.2 ≤ X),
        ((x.1 * x.2 : ℕ) : ℚ)) =
      ∑ s ∈ R0.divisors, (s : ℚ) *
        ∑ u ∈ D.divisors.filter (fun u => s * u ≤ X), (u : ℚ) := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    push_cast
    ring
  rw [hPsi, ← hsumF]
  apply w20_sum_le_of_injOn (φ := fun x => x.1 * x.2)
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hsR, huD⟩, hxle⟩ := hx
    rw [Nat.mem_divisors] at hsR huD
    have hspos : 0 < x.1 := Nat.pos_of_dvd_of_pos hsR.1 hR0pos
    have hupos : 0 < x.2 := Nat.pos_of_dvd_of_pos huD.1 hDpos
    refine Finset.mem_filter.mpr ⟨?_, hxle⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, hN⟩
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hspos.ne' hupos.ne') hN, Finsupp.le_iff]
    intro r _
    have hfactN : N.factorization r = (N / D).factorization r + D.factorization r := by
      conv_lhs => rw [← Nat.div_mul_cancel hDN]
      rw [Nat.factorization_mul hND0 hD0, Finsupp.add_apply]
    have hle1 : (x.1 * x.2).factorization r =
        x.1.factorization r + x.2.factorization r := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hz := hzgen (a := x.1) (b := x.2) hsR.1 huD.1 r
    by_cases hu0 : x.2.factorization r = 0
    · rw [hle1, hu0, add_zero]
      have hle_s : x.1.factorization r ≤ (N / D).factorization r :=
        (Nat.factorization_le_iff_dvd (by omega) hND0).mpr (dvd_trans hsR.1 hR0) r
      omega
    · have hs0r : x.1.factorization r = 0 := by
        rcases Nat.mul_eq_zero.mp hz with h | h
        · exact h
        · exact absurd h hu0
      rw [hle1, hs0r, zero_add]
      have hle_u : x.2.factorization r ≤ D.factorization r :=
        (Nat.factorization_le_iff_dvd (by omega) hD0).mpr huD.1 r
      have hle_D : D.factorization r ≤ N.factorization r :=
        (Nat.factorization_le_iff_dvd hD0 hN).mpr hDN r
      omega
  · intro x _
    exact le_rfl
  · intro x hx y hy hxy
    rw [Finset.mem_filter, Finset.mem_product] at hx hy
    obtain ⟨⟨hsR, huD⟩, -⟩ := hx
    obtain ⟨⟨hs'R, hu'D⟩, -⟩ := hy
    rw [Nat.mem_divisors] at hsR huD hs'R hu'D
    have hspos : 0 < x.1 := Nat.pos_of_dvd_of_pos hsR.1 hR0pos
    have hupos : 0 < x.2 := Nat.pos_of_dvd_of_pos huD.1 hDpos
    have hs'pos : 0 < y.1 := Nat.pos_of_dvd_of_pos hs'R.1 hR0pos
    have hu'pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hu'D.1 hDpos
    have himp1 : ∀ r : ℕ, x.1.factorization r ≠ 0 → y.2.factorization r = 0 := by
      intro r h1
      by_contra h2
      obtain ⟨hpr, hds⟩ := hdvd_of_exp_ne h1
      obtain ⟨-, hdu'⟩ := hdvd_of_exp_ne h2
      exact hdisj r hpr (dvd_trans hds hsR.1) (dvd_trans hdu' hu'D.1)
    have himp3 : ∀ r : ℕ, y.1.factorization r ≠ 0 → x.2.factorization r = 0 := by
      intro r h1
      by_contra h2
      obtain ⟨hpr, hds'⟩ := hdvd_of_exp_ne h1
      obtain ⟨-, hdu⟩ := hdvd_of_exp_ne h2
      exact hdisj r hpr (dvd_trans hds' hs'R.1) (dvd_trans hdu huD.1)
    have hboth : ∀ r : ℕ, x.1.factorization r = y.1.factorization r ∧
        x.2.factorization r = y.2.factorization r := by
      intro r
      have hsum : (x.1 * x.2).factorization r = (y.1 * y.2).factorization r := by rw [hxy]
      rw [Nat.factorization_mul (by omega) (by omega),
        Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Finsupp.add_apply] at hsum
      have hz1 := hzgen (a := x.1) (b := x.2) hsR.1 huD.1 r
      have hz2 := hzgen (a := y.1) (b := y.2) hs'R.1 hu'D.1 r
      by_cases hs : x.1.factorization r = 0 <;> by_cases hs' : y.1.factorization r = 0
      · exact ⟨by rw [hs, hs'], by omega⟩
      · have hb := himp3 r hs'
        exact ⟨by omega, by omega⟩
      · have hb := himp1 r hs
        exact ⟨by omega, by omega⟩
      · have hb : x.2.factorization r = 0 := by
          rcases Nat.mul_eq_zero.mp hz1 with h | h
          · exact absurd h hs
          · exact h
        have hb' : y.2.factorization r = 0 := by
          rcases Nat.mul_eq_zero.mp hz2 with h | h
          · exact absurd h hs'
          · exact h
        exact ⟨by omega, by omega⟩
    refine Prod.ext ?_ ?_
    · exact Nat.eq_of_factorization_eq (by omega) (by omega) (fun r => (hboth r).1)
    · exact Nat.eq_of_factorization_eq (by omega) (by omega) (fun r => (hboth r).2)
  · intro b _
    positivity

/-- `(p^k).factorization r = if p = r then k else 0` for prime `p`. -/
theorem w20_exp_prime_pow {p : ℕ} (hp : p.Prime) (k r : ℕ) :
    (p ^ k).factorization r = if p = r then k else 0 := by
  rw [Nat.factorization_pow, hp.factorization, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs with h
  · simp [h]
  · simp

theorem w20_exp_cofactor_ne {D p : ℕ} (hp : p.Prime) (hD : D ≠ 0) {r : ℕ} (hpr : r ≠ p) :
    (w8Cofactor D p).factorization r = D.factorization r := by
  have hED : w8Cofactor D p * p ^ D.factorization p = D := by
    unfold w8Cofactor
    exact Nat.div_mul_cancel (Nat.ordProj_dvd D p)
  have h1 : D.factorization r =
      (w8Cofactor D p).factorization r + (p ^ D.factorization p).factorization r := by
    conv_lhs => rw [← hED]
    rw [Nat.factorization_mul (by
      intro h0
      rw [h0] at hED
      simp at hED
      exact hD hED.symm) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply]
  rw [w20_exp_prime_pow hp _ r, if_neg (fun h => hpr h.symm), add_zero] at h1
  exact h1.symm

theorem w20_exp_cofactor_self {D p : ℕ} (hp : p.Prime) (hD : D ≠ 0) :
    (w8Cofactor D p).factorization p = 0 := by
  have hED : w8Cofactor D p * p ^ D.factorization p = D := by
    unfold w8Cofactor
    exact Nat.div_mul_cancel (Nat.ordProj_dvd D p)
  have h1 : D.factorization p =
      (w8Cofactor D p).factorization p + (p ^ D.factorization p).factorization p := by
    conv_lhs => rw [← hED]
    rw [Nat.factorization_mul (by
      intro h0
      rw [h0] at hED
      simp at hED
      exact hD hED.symm) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply]
  rw [w20_exp_prime_pow hp _ p, if_pos rfl] at h1
  omega

theorem w20_supp_cofactor {D p : ℕ} (hp : p.Prime) (hD : D ≠ 0) :
    (w8Cofactor D p).primeFactors = D.primeFactors.erase p := by
  ext r
  constructor
  · intro hr
    rw [Nat.mem_primeFactors] at hr
    obtain ⟨hrprime, hrdvd, hEne⟩ := hr
    rw [Finset.mem_erase]
    refine ⟨?_, Nat.mem_primeFactors.mpr ⟨hrprime, ?_, hD⟩⟩
    · intro hrp
      subst hrp
      exact absurd (w20_exp_cofactor_self hp hD) (by
        have := hrprime.factorization_pos_of_dvd hEne hrdvd
        omega)
    · have hEdef : w8Cofactor D p * p ^ D.factorization p = D := by
        unfold w8Cofactor
        exact Nat.div_mul_cancel (Nat.ordProj_dvd D p)
      exact dvd_trans hrdvd ⟨p ^ D.factorization p, hEdef.symm⟩
  · intro hr
    rw [Finset.mem_erase] at hr
    obtain ⟨hrp, hrD⟩ := hr
    rw [Nat.mem_primeFactors] at hrD
    obtain ⟨hrprime, hrdvdD, -⟩ := hrD
    have hEne : w8Cofactor D p ≠ 0 := by
      intro h0
      have hED : w8Cofactor D p * p ^ D.factorization p = D := by
        unfold w8Cofactor
        exact Nat.div_mul_cancel (Nat.ordProj_dvd D p)
      rw [h0] at hED
      simp at hED
      exact hD hED.symm
    rw [Nat.mem_primeFactors]
    refine ⟨hrprime, ?_, hEne⟩
    have hexp : (w8Cofactor D p).factorization r = D.factorization r :=
      w20_exp_cofactor_ne hp hD hrp
    have hpos : 0 < D.factorization r := hrprime.factorization_pos_of_dvd hD hrdvdD
    rw [← hexp] at hpos
    simpa using (hrprime.pow_dvd_iff_le_factorization hEne).mpr hpos

/-- Excess-exponent family bound (for the `S′ = PV, q ∣ D` case). -/
theorem w20_Psi_ge_excess {N D E p : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hD : D ≠ 0)
    (hE : E ≠ 0) (hDN : D ∣ N) (hDE : D = p ^ D.factorization p * E) (hpE : ¬ p ∣ E)
    (hbound : ∀ r : ℕ, (p ^ (D.factorization p + 1) * E).factorization r ≤
      N.factorization r) :
    (sigma D : ℚ) + (p : ℚ) * (D : ℚ) *
        (∑ e ∈ E.divisors.filter (fun e => p ≤ e), (1 : ℚ) / (e : ℚ)) ≤
      (Psi N (D + 1) : ℚ) := by
  classical
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD
  have hEpos : 0 < E := Nat.pos_of_ne_zero hE
  have hppos : 0 < p := hp.pos
  have hPsi : (Psi N (D + 1) : ℚ) =
      ∑ d ∈ N.divisors.filter (fun d => d ≤ D), (d : ℚ) := by
    rw [Psi_eq_sum_filter]
    push_cast
    rfl
  have hdisj : Disjoint D.divisors
      ((E.divisors.filter (fun v => p * v ≤ E)).image
        (fun v => p ^ (D.factorization p + 1) * v)) := by
    rw [Finset.disjoint_left]
    intro d hdD hdIm
    rw [Nat.mem_divisors] at hdD
    obtain ⟨hdvdD, -⟩ := hdD
    rw [Finset.mem_image] at hdIm
    obtain ⟨v, hv, rfl⟩ := hdIm
    rw [Finset.mem_filter, Nat.mem_divisors] at hv
    obtain ⟨⟨hvdvdE, -⟩, -⟩ := hv
    have hvpos : 0 < v := Nat.pos_of_dvd_of_pos hvdvdE hEpos
    have hexp1 : (p ^ (D.factorization p + 1) * v).factorization p =
        D.factorization p + 1 := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega), Finsupp.add_apply,
        w20_exp_prime_pow hp _ p, if_pos rfl,
        w20_exp_eq_zero_of_not_dvd hp (fun hv2 => hpE (dvd_trans hv2 hvdvdE)), add_zero]
    have hexp2 : (p ^ (D.factorization p + 1) * v).factorization p ≤
        D.factorization p :=
      (Nat.factorization_le_iff_dvd (by positivity) hD).mpr hdvdD p
    omega
  have hsumF : (∑ d ∈ D.divisors ∪ (E.divisors.filter (fun v => p * v ≤ E)).image
        (fun v => p ^ (D.factorization p + 1) * v), (d : ℚ)) =
      (sigma D : ℚ) + (p : ℚ) * (D : ℚ) *
        (∑ e ∈ E.divisors.filter (fun e => p ≤ e), (1 : ℚ) / (e : ℚ)) := by
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have h1 : (∑ d ∈ D.divisors, (d : ℚ)) = (sigma D : ℚ) := by
        unfold sigma
        push_cast
        ring
      have h2 : (∑ v ∈ E.divisors.filter (fun v => p * v ≤ E),
            ((p ^ (D.factorization p + 1) * v : ℕ) : ℚ)) =
          (p : ℚ) * (D : ℚ) *
            (∑ e ∈ E.divisors.filter (fun e => p ≤ e), (1 : ℚ) / (e : ℚ)) := by
        have hG1 := w20_pairing_eq (D := E) (m := p) hEpos
        have hterm : ∀ v ∈ E.divisors.filter (fun v => p * v ≤ E),
            ((p ^ (D.factorization p + 1) * v : ℕ) : ℚ) =
              (p : ℚ) ^ (D.factorization p + 1) * (v : ℚ) := by
          intro v _
          push_cast
          ring
        have hDcast : (D : ℚ) = (p : ℚ) ^ (D.factorization p) * (E : ℚ) := by
          conv_lhs => rw [hDE]
          push_cast
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hG1, hDcast, pow_succ]
        ring
      rw [h1, h2]
    · intro v _ w _ h
      exact Nat.mul_left_cancel (pow_pos hppos _) h
  rw [hPsi, ← hsumF]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    rw [Finset.mem_union] at hd
    rw [Finset.mem_filter, Nat.mem_divisors]
    rcases hd with hdD | hdIm
    · rw [Nat.mem_divisors] at hdD
      exact ⟨⟨dvd_trans hdD.1 hDN, hN⟩, Nat.le_of_dvd hDpos hdD.1⟩
    · rw [Finset.mem_image] at hdIm
      obtain ⟨v, hv, rfl⟩ := hdIm
      rw [Finset.mem_filter, Nat.mem_divisors] at hv
      obtain ⟨⟨hvdvdE, -⟩, hvle⟩ := hv
      have hdvdN : p ^ (D.factorization p + 1) * v ∣ N := by
        have h1 : p ^ (D.factorization p + 1) * v ∣ p ^ (D.factorization p + 1) * E :=
          Nat.mul_dvd_mul_left _ hvdvdE
        have h2 : p ^ (D.factorization p + 1) * E ∣ N := by
          rw [← Nat.factorization_le_iff_dvd (by positivity) hN, Finsupp.le_iff]
          intro r _
          exact hbound r
        exact dvd_trans h1 h2
      have hle : p ^ (D.factorization p + 1) * v ≤ D := by
        calc p ^ (D.factorization p + 1) * v = p ^ D.factorization p * (p * v) := by
              rw [pow_succ]; ring
          _ ≤ p ^ D.factorization p * E := Nat.mul_le_mul_left _ hvle
          _ = D := hDE.symm
      exact ⟨⟨hdvdN, hN⟩, hle⟩
  · intro d _ _
    positivity

/-- Exponent of `q * D'` at `p`. -/
theorem w20_exp_mul_prime_left {q D' p : ℕ} (hq : q.Prime) (hD'0 : D' ≠ 0) :
    (q * D').factorization p = (if q = p then 1 else 0) + D'.factorization p := by
  rw [Nat.factorization_mul hq.ne_zero hD'0, Finsupp.add_apply, hq.factorization,
    Finsupp.single_apply]

/-- Support of `D = q * D'`. -/
theorem w20_suppD_qd {D q D' : ℕ} (hq : q.Prime) (hD : D = q * D') (hD'0 : D' ≠ 0)
    (hD0 : D ≠ 0) : D.primeFactors = insert q D'.primeFactors := by
  ext p
  constructor
  · intro hpD
    rw [Nat.mem_primeFactors] at hpD
    obtain ⟨hpprime, hpdvd, -⟩ := hpD
    rw [hD] at hpdvd
    rcases (hpprime.dvd_mul).mp hpdvd with h | h
    · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hq).mp h
      simp [hpq]
    · rw [Finset.mem_insert]
      exact Or.inr (Nat.mem_primeFactors.mpr ⟨hpprime, h, hD'0⟩)
  · intro hpD
    rw [Finset.mem_insert] at hpD
    rw [Nat.mem_primeFactors]
    rcases hpD with rfl | hpD
    · exact ⟨hq, by rw [hD]; exact dvd_mul_right p D', hD0⟩
    · rw [Nat.mem_primeFactors] at hpD
      exact ⟨hpD.1, by rw [hD]; exact dvd_trans hpD.2.1 (dvd_mul_left D' q), hD0⟩

theorem w20_cofactor_pair {D a b : ℕ} (hD : D ≠ 0) (hS : D.primeFactors = {a, b})
    (hab : a ≠ b) (ha : 0 < a) : w8Cofactor D a = b ^ D.factorization b := by
  have hprod := Nat.prod_primeFactors_pow_factorization hD
  rw [hS, Finset.prod_pair hab] at hprod
  unfold w8Cofactor
  nth_rewrite 1 [hprod]
  exact Nat.mul_div_cancel_left _ (pow_pos ha _)

theorem w20_cofactor_singleton {D a : ℕ} (hD : D ≠ 0) (hS : D.primeFactors = {a})
    (ha : 0 < a) : w8Cofactor D a = 1 := by
  have hprod := Nat.prod_primeFactors_pow_factorization hD
  rw [hS, Finset.prod_singleton] at hprod
  unfold w8Cofactor
  nth_rewrite 1 [hprod]
  exact Nat.div_self (pow_pos ha _)

/-! ## Beta-min facts -/

theorem w20_betaA_min3 {M : ℕ} (hβ : w8BetaA M) : 1 ≤ M.factorization 3 := by
  have h := hβ.1; omega
theorem w20_betaA_min7 {M : ℕ} (hβ : w8BetaA M) : 1 ≤ M.factorization 7 := by
  have h := hβ.2.2.1; omega
theorem w20_betaA_min11 {M : ℕ} (hβ : w8BetaA M) : 1 ≤ M.factorization 11 := by
  have h := hβ.2.2.2.1; omega
theorem w20_betaA_min13 {M : ℕ} (hβ : w8BetaA M) : 1 ≤ M.factorization 13 := by
  have h := hβ.2.2.2.2.1; omega
theorem w20_betaA_min17 {M : ℕ} (hβ : w8BetaA M) : 1 ≤ M.factorization 17 := by
  have h := hβ.2.2.2.2.2.1; omega

theorem w20_betaB_min3 {M : ℕ} (hβ : w8BetaB M) : 3 ≤ M.factorization 3 := by
  have h := hβ.1; omega
theorem w20_betaB_min11 {M : ℕ} (hβ : w8BetaB M) : 1 ≤ M.factorization 11 := by
  have h := hβ.2.2.2.1; omega
theorem w20_betaB_min17 {M : ℕ} (hβ : w8BetaB M) : 1 ≤ M.factorization 17 := by
  have h := hβ.2.2.2.2.2.1; omega
theorem w20_betaB_min19 {M : ℕ} (hβ : w8BetaB M) : 1 ≤ M.factorization 19 := by
  have h := hβ.2.2.2.2.2.2.1; omega
theorem w20_betaB_min23 {M : ℕ} (hβ : w8BetaB M) : 1 ≤ M.factorization 23 := by
  have h := hβ.2.2.2.2.2.2.2; omega

theorem w20_betaA_supp {M : ℕ} (hβ : w8BetaA M) (hpmax : w606PmaxLE23 M)
    (hModd : Odd M) (hM0 : 0 < M) : M.primeFactors = {3, 7, 11, 13, 17} := by
  have hMne : M ≠ 0 := by omega
  have h2 : ¬ (2 ∣ M) := by
    obtain ⟨k, hk⟩ := hModd
    intro ⟨j, hj⟩
    omega
  have h5 : M.factorization 5 = 0 := by have h := hβ.2.1; omega
  have h19 : M.factorization 19 = 0 := by have h := hβ.2.2.2.2.2.2.1; omega
  have h23 : M.factorization 23 = 0 := by have h := hβ.2.2.2.2.2.2.2; omega
  ext p
  constructor
  · intro hpM
    rw [Nat.mem_primeFactors] at hpM
    obtain ⟨hpprime, hpdvd, -⟩ := hpM
    have hp23 : p ≤ 23 := hpmax p hpprime hpdvd
    have hp2le : 2 ≤ p := hpprime.two_le
    have hpos : 0 < M.factorization p := hpprime.factorization_pos_of_dvd hMne hpdvd
    have hplist : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
        p = 23 := by
      interval_cases p <;> norm_num at hpprime <;> norm_num
    have hne2 : p ≠ 2 := by intro h; subst h; exact h2 hpdvd
    have hne5 : p ≠ 5 := by intro h; subst h; omega
    have hne19 : p ≠ 19 := by intro h; subst h; omega
    have hne23 : p ≠ 23 := by intro h; subst h; omega
    rcases hplist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · intro hpPV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (3 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min3 hβ)
        simpa using h1, hMne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (7 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min7 hβ)
        simpa using h1, hMne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (11 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min11 hβ)
        simpa using h1, hMne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (13 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min13 hβ)
        simpa using h1, hMne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (17 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min17 hβ)
        simpa using h1, hMne⟩

theorem w20_betaB_supp {M : ℕ} (hβ : w8BetaB M) (hpmax : w606PmaxLE23 M)
    (hModd : Odd M) (hM0 : 0 < M) : M.primeFactors = {3, 11, 17, 19, 23} := by
  have hMne : M ≠ 0 := by omega
  have h2 : ¬ (2 ∣ M) := by
    obtain ⟨k, hk⟩ := hModd
    intro ⟨j, hj⟩
    omega
  have h5 : M.factorization 5 = 0 := by have h := hβ.2.1; omega
  have h7 : M.factorization 7 = 0 := by have h := hβ.2.2.1; omega
  have h13 : M.factorization 13 = 0 := by have h := hβ.2.2.2.2.1; omega
  ext p
  constructor
  · intro hpM
    rw [Nat.mem_primeFactors] at hpM
    obtain ⟨hpprime, hpdvd, -⟩ := hpM
    have hp23 : p ≤ 23 := hpmax p hpprime hpdvd
    have hp2le : 2 ≤ p := hpprime.two_le
    have hpos : 0 < M.factorization p := hpprime.factorization_pos_of_dvd hMne hpdvd
    have hplist : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
        p = 23 := by
      interval_cases p <;> norm_num at hpprime <;> norm_num
    have hne2 : p ≠ 2 := by intro h; subst h; exact h2 hpdvd
    have hne5 : p ≠ 5 := by intro h; subst h; omega
    have hne7 : p ≠ 7 := by intro h; subst h; omega
    have hne13 : p ≠ 13 := by intro h; subst h; omega
    rcases hplist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · intro hpPV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (3 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr
            (le_trans (by norm_num) (w20_betaB_min3 hβ))
        simpa using h1, hMne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (11 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaB_min11 hβ)
        simpa using h1, hMne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (17 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaB_min17 hβ)
        simpa using h1, hMne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (19 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaB_min19 hβ)
        simpa using h1, hMne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by
        have h1 : (23 : ℕ) ^ 1 ∣ M :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaB_min23 hβ)
        simpa using h1, hMne⟩

theorem w20_q_mem_betaA {M q : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) : q ∈ w12QsA := by
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, hIlow, -⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hIhi : I M ≤ 17017 / 8640 := w12_I_le_betaA hMne hModd hpmax hβ
  have hq64 : q ≤ 64 := by
    by_contra hcon
    push_neg at hcon
    have hq65 : (65 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 65 ≤ q)
    have h1 : (130 : ℚ) / 66 ≤ (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast
      linarith [hq65]
    have h2 : (17017 : ℚ) / 8640 < 130 / 66 := by norm_num
    linarith [hIlow, hIhi, h1, h2]
  have hdvd3 : 3 ∣ M := by
    have h1 : (3 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min3 hβ)
    simpa using h1
  have hdvd7 : 7 ∣ M := by
    have h1 : (7 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min7 hβ)
    simpa using h1
  have hdvd11 : 11 ∣ M := by
    have h1 : (11 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min11 hβ)
    simpa using h1
  have hdvd13 : 13 ∣ M := by
    have h1 : (13 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min13 hβ)
    simpa using h1
  have hdvd17 : 17 ∣ M := by
    have h1 : (17 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaA_min17 hβ)
    simpa using h1
  have hq2le : 2 ≤ q := hq.two_le
  interval_cases q <;> simp_all [w12QsA, Nat.odd_iff] <;> norm_num at hq <;> norm_num

theorem w20_q_mem_betaB {M q : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) : q ∈ w12QsB := by
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, hIlow, -⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hIhi : I M ≤ 7429 / 3840 := w12_I_le_betaB hMne hModd hpmax hβ
  have hq30 : q ≤ 30 := by
    by_contra hcon
    push_neg at hcon
    have hq31 : (31 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 31 ≤ q)
    have h1 : (62 : ℚ) / 32 ≤ (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast
      linarith [hq31]
    have h2 : (7429 : ℚ) / 3840 < 62 / 32 := by norm_num
    linarith [hIlow, hIhi, h1, h2]
  have hdvd3 : 3 ∣ M := by
    have h1 : (3 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr
        (le_trans (by norm_num) (w20_betaB_min3 hβ))
    simpa using h1
  have hdvd11 : 11 ∣ M := by
    have h1 : (11 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaB_min11 hβ)
    simpa using h1
  have hdvd17 : 17 ∣ M := by
    have h1 : (17 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaB_min17 hβ)
    simpa using h1
  have hdvd19 : 19 ∣ M := by
    have h1 : (19 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaB_min19 hβ)
    simpa using h1
  have hdvd23 : 23 ∣ M := by
    have h1 : (23 : ℕ) ^ 1 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hMne).mpr (w20_betaB_min23 hβ)
    simpa using h1
  have hq2le : 2 ≤ q := hq.two_le
  interval_cases q <;> simp_all [w12QsB, Nat.odd_iff] <;> norm_num at hq <;> norm_num


/-- Amax bound value: `Fprod_κ(S,c) − Cross2(S,c)`. -/
def w20Bval (S : Finset ℕ) (C : Finset ℕ) (c : ℕ) : ℚ :=
  w20Fprod S (w20Kappa c C) - w20Cross2 S c

/-- Split `Σ_{e∣D} 1/e = I(D)` at `c`. -/
theorem w20_sum_inv_split {D : ℕ} (hD0 : 0 < D) (c : ℕ) :
    (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
  have h := Finset.sum_filter_add_sum_filter_not D.divisors (fun e => e < c)
    (fun e => (1 : ℚ) / (e : ℚ))
  rw [Finset.filter_congr (fun e _ => not_lt)] at h
  rw [h]
  exact w20_sum_inv_eq_I hD0

end Erdos470
