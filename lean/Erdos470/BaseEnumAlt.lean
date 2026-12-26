import Erdos470.Final
import Erdos470.Base47
import Erdos470.Discharge
import Mathlib.Tactic

/-!
# Wave-12 W12-A: H1 (`w8BaseEnum`) reduction to one finite pattern check

Scratch only; no project files edited. Namespace `Erdos470`, names `w12*`.

## What is proved unconditionally here

* `w12_I_bounds`: for odd `M` with `pmax ≤ 23`, with capped pattern
  `b_p = min (v_p M) (cap_p)`, caps `(3,2,1,1,1,1,1,1)` over
  `(3,5,7,11,13,17,19,23)`: `Ilo(b) ≤ I(M) ≤ Ihi(b)`, where
  `Ilo = ∏ f_p(b_p)` and `Ihi = ∏ (sup factor if b_p = cap_p else f_p(b_p))`.
* `w12_Mq_gt47`: admissible `(M,q)` gives `47 < M*q` (finite small-`M` check
  inside, using `I(M) > 3/2` and the `M ≤ 15` odd values).
* `w12_B47_eq_pattern`: `w606B47 (M*q) = w606B47 (canon(b) * qr)`, where
  `canon(b) = ∏ p^(b_p)` and `qr` is `q` (if `q ≤ 47`) or `53` (if `q > 47`):
  divisors `≤ 47` are determined by the capped pattern and the `q`-case.
* `w12_w8BaseEnum_of_enum`: `w8BaseEnum` from the single finite hypothesis
  `w12Enum6138` below.

## The remaining finite hypothesis `w12Enum6138`

For every capped pattern `b` (8 bounded components), every `q`-representative
`qr ∈ {odd primes ≤ 47} ∪ {53}` (53 standing for all `q > 47`, using
`L_53 ≤ L_q`), with the `q ∤ M` constraint (`qr = p ≤ 23 → b_p = 0`) and the
necessary admissibility window `Ilo(b) < 2`, `2qr/(qr+1) < Ihi(b)`:
`47 < canon(b)*qr` and the `w8BaseEnum` disjunction holds for
`canon(b)*qr` (band_24, or `βa` with band_27, or `βb` with `qr = 29` and
band_26, with the `2K+46` sum bounds).

This is a finite check over patterns: 1126 necessary (pattern, qr) cases.
It was verified by the enumeration script
`wave12_01_enum_check.py` (persistent scratch, output
`wave12_01_enum_check.out.txt`): 0 failures; the only band_24-failing
necessary cases are exactly the 8 exceptional ones
(`βa` at qr ∈ {29,31,37,41,43,47,53} and `βb` at qr = 29), matching
wave7_02. The exceptional bands at qr ∈ {29,47,>47} for βa and qr = 29 for
βb are also the `decide` checks integrated in `Erdos470.Base47`
(`w702_a_band27_gt47`, `w702_a_band27_r29`, `w702_a_band27_r47`,
`w702_b_band26`); `w12Enum6138` packages the full finite classification
(including qr ∈ {31,37,41,43} for βa) as one named hypothesis.
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-! ## 0. Pattern data -/

/-- Cap exponent at `p` for the `≤47` batch: `p^(cap+1) > 47`. -/
def w12capOf (p : ℕ) : ℕ :=
  if p = 3 then 3 else if p = 5 then 2 else 1

/-- Canonical number of a capped pattern: `∏ p^(b_p)` over `(3,5,7,11,13,17,19,23)`. -/
def w12Canon (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : ℕ :=
  3 ^ b0 * 5 ^ b1 * 7 ^ b2 * 11 ^ b3 * 13 ^ b4 * 17 ^ b5 * 19 ^ b6 * 23 ^ b7

/-- Pattern value at `p`: the matching `b_i` if `p` is the `i`-th pattern prime, else `0`. -/
def w12Bval (b0 b1 b2 b3 b4 b5 b6 b7 p : ℕ) : ℕ :=
  (if 3 = p then b0 else 0) + (if 5 = p then b1 else 0) + (if 7 = p then b2 else 0) +
  (if 11 = p then b3 else 0) + (if 13 = p then b4 else 0) + (if 17 = p then b5 else 0) +
  (if 19 = p then b6 else 0) + (if 23 = p then b7 else 0)

/-- Lower abundancy bound of a pattern: `∏ f_p(b_p)` (`f` is `Erdos470.Base47.f`). -/
noncomputable def w12Ilo (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : ℚ :=
  f 3 b0 * f 5 b1 * f 7 b2 * f 11 b3 * f 13 b4 * f 17 b5 * f 19 b6 * f 23 b7

/-- One `Ihi` factor: the supremum `p/(p-1)` at the cap, else the exact factor. -/
noncomputable def w12IhiFactor (p b cap : ℕ) : ℚ :=
  if b = cap then (p : ℚ) / ((p : ℚ) - 1) else f p b

/-- Upper abundancy bound (supremum over completions) of a pattern. -/
noncomputable def w12Ihi (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : ℚ :=
  w12IhiFactor 3 b0 3 * w12IhiFactor 5 b1 2 * w12IhiFactor 7 b2 1 *
  w12IhiFactor 11 b3 1 * w12IhiFactor 13 b4 1 * w12IhiFactor 17 b5 1 *
  w12IhiFactor 19 b6 1 * w12IhiFactor 23 b7 1

/-- `q`-representatives: odd primes `≤ 47`, plus `53` for the case `q > 47`. -/
def w12QReps : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

/-- **(Finite residual)** The pattern classification for `w8BaseEnum`:
every necessary (pattern, `qr`) case has `47 < canon*qr` and the
band disjunction. Verified by `wave12_01_enum_check.py` (1126 cases, 0 failures). -/
def w12Enum6138 : Prop :=
  ∀ b0 b1 b2 b3 b4 b5 b6 b7 qr : ℕ,
    b0 ≤ 3 → b1 ≤ 2 → b2 ≤ 1 → b3 ≤ 1 → b4 ≤ 1 → b5 ≤ 1 → b6 ≤ 1 → b7 ≤ 1 →
    qr ∈ w12QReps →
    (qr = 3 → b0 = 0) → (qr = 5 → b1 = 0) → (qr = 7 → b2 = 0) →
    (qr = 11 → b3 = 0) → (qr = 13 → b4 = 0) → (qr = 17 → b5 = 0) →
    (qr = 19 → b6 = 0) → (qr = 23 → b7 = 0) →
    w12Ilo b0 b1 b2 b3 b4 b5 b6 b7 < 2 →
    (2 * (qr : ℚ)) / ((qr : ℚ) + 1) < w12Ihi b0 b1 b2 b3 b4 b5 b6 b7 →
    47 < w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr ∧
    ((w8BandK (w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr) 24 ∧
        2 * 24 + 46 ≤ ∑ d ∈ w606B47 (w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr), d ∧
        24 ≤ w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr) ∨
     ((b0 = 1 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 1 ∧ b6 = 0 ∧ b7 = 0) ∧
        w8BandK (w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr) 27 ∧
        2 * 27 + 46 ≤ ∑ d ∈ w606B47 (w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr), d) ∨
     ((b0 = 3 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 0 ∧ b5 = 1 ∧ b6 = 1 ∧ b7 = 1) ∧
        qr = 29 ∧
        w8BandK (w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr) 26 ∧
        2 * 26 + 46 ≤ ∑ d ∈ w606B47 (w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr), d))

/-! ## 1. The factor `f` -/

theorem w12F_eq {p a : ℕ} (hp : p.Prime) :
    f p a = (sigma (p ^ a) : ℚ) / ((p : ℚ) ^ a) := by
  have hp1 : ((p : ℚ) - 1) ≠ 0 := by
    have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hgeom : ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i)) * ((p : ℚ) - 1)
      = (p : ℚ) ^ (a + 1) - 1 := geom_sum_mul (p : ℚ) (a + 1)
  have hcast : ((∑ i ∈ Finset.range (a + 1), p ^ i : ℕ) : ℚ)
      = ∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i := by push_cast; rfl
  rw [sigma_prime_pow_sum hp, hcast]
  unfold f
  rw [← hgeom]
  push_cast
  exact mul_div_mul_right _ _ hp1

theorem w12F_zero {p : ℕ} (hp : p.Prime) : f p 0 = 1 := by
  rw [w12F_eq hp]
  simp [sigma_prime_pow_sum hp]

theorem w12F_ge_one {p a : ℕ} (hp : p.Prime) : 1 ≤ f p a := by
  rw [w12F_eq hp, le_div_iff₀ (by exact_mod_cast pow_pos hp.pos a)]
  have hle : p ^ a ≤ sigma (p ^ a) := by
    rw [sigma_prime_pow_sum hp]
    exact Finset.single_le_sum (f := fun i : ℕ => p ^ i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self a))
  have hcast : ((p ^ a : ℕ) : ℚ) ≤ (sigma (p ^ a) : ℚ) := by exact_mod_cast hle
  simpa using hcast

theorem w12F_nonneg {p a : ℕ} (hp : p.Prime) : 0 ≤ f p a :=
  le_trans zero_le_one (w12F_ge_one hp)

theorem w12F_mono {p a b : ℕ} (hp : p.Prime) (h : a ≤ b) : f p a ≤ f p b := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hpm1 : (0 : ℚ) ≤ (p : ℚ) - 1 := by linarith
  have hden1 : (0 : ℚ) < (p : ℚ) ^ a * ((p : ℚ) - 1) :=
    mul_pos (pow_pos (by linarith) a) (by linarith)
  have hden2 : (0 : ℚ) < (p : ℚ) ^ b * ((p : ℚ) - 1) :=
    mul_pos (pow_pos (by linarith) b) (by linarith)
  have hle : (p : ℚ) ^ a ≤ (p : ℚ) ^ b :=
    pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) h
  have hprod : (p : ℚ) ^ a * ((p : ℚ) - 1) ≤ (p : ℚ) ^ b * ((p : ℚ) - 1) :=
    mul_le_mul_of_nonneg_right hle hpm1
  have e1 : (p : ℚ) ^ (a + 1) * (p : ℚ) ^ b = (p : ℚ) ^ (b + 1) * (p : ℚ) ^ a := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have e2 : (p : ℚ) ^ (a + 1) * (p : ℚ) ^ b * ((p : ℚ) - 1)
      = (p : ℚ) ^ (b + 1) * (p : ℚ) ^ a * ((p : ℚ) - 1) := by rw [e1]
  unfold f
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith [hprod, e2]

/-! ## 2. Product over the eight pattern primes -/

theorem w12prodT8 (F : ℕ → ℚ) :
    ∏ p ∈ w7P8.toFinset, F p
      = F 3 * F 5 * F 7 * F 11 * F 13 * F 17 * F 19 * F 23 := by
  have h : w7P8.toFinset = {3, 5, 7, 11, 13, 17, 19, 23} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

/-! ## 3. Abundancy bounds for the capped pattern of `M` -/

theorem w12_I_bounds {M : ℕ} (hM0 : 0 < M) (hodd : Odd M) (hpmax : w606PmaxLE23 M) :
    w12Ilo (min (M.factorization 3) 3) (min (M.factorization 5) 2)
        (min (M.factorization 7) 1) (min (M.factorization 11) 1)
        (min (M.factorization 13) 1) (min (M.factorization 17) 1)
        (min (M.factorization 19) 1) (min (M.factorization 23) 1) ≤ I M ∧
    I M ≤ w12Ihi (min (M.factorization 3) 3) (min (M.factorization 5) 2)
        (min (M.factorization 7) 1) (min (M.factorization 11) 1)
        (min (M.factorization 13) 1) (min (M.factorization 17) 1)
        (min (M.factorization 19) 1) (min (M.factorization 23) 1) := by
  have hMne : M ≠ 0 := Nat.ne_of_gt hM0
  have hsub : M.primeFactors ⊆ w7P8.toFinset := by
    intro p hp
    obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact List.mem_toFinset.mpr (w7mem_P8 hodd hpmax hpprime hpdvd)
  have hIeq : I M = ∏ p ∈ w7P8.toFinset, f p (M.factorization p) := by
    calc I M = ∏ p ∈ M.primeFactors, f p (M.factorization p) := by
          rw [w508_I_eq_prod hMne]
          apply Finset.prod_congr rfl
          intro p hp
          exact (w12F_eq (Nat.prime_of_mem_primeFactors hp)).symm
      _ = ∏ p ∈ w7P8.toFinset, f p (M.factorization p) := by
          apply Finset.prod_subset hsub
          intro p hpT hpS
          have hpprime : p.Prime :=
            w7P8_prime p (List.mem_toFinset.mp hpT)
          have hndvd : ¬ p ∣ M := by
            intro hd
            exact hpS (Nat.mem_primeFactors.mpr ⟨hpprime, hd, hMne⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hndvd, w12F_zero hpprime]
  have hIloT : w12Ilo (min (M.factorization 3) 3) (min (M.factorization 5) 2)
        (min (M.factorization 7) 1) (min (M.factorization 11) 1)
        (min (M.factorization 13) 1) (min (M.factorization 17) 1)
        (min (M.factorization 19) 1) (min (M.factorization 23) 1)
      = ∏ p ∈ w7P8.toFinset, f p (min (M.factorization p) (w12capOf p)) := by
    rw [w12prodT8]
    norm_num [w12Ilo, w12capOf]
  have hIhiT : w12Ihi (min (M.factorization 3) 3) (min (M.factorization 5) 2)
        (min (M.factorization 7) 1) (min (M.factorization 11) 1)
        (min (M.factorization 13) 1) (min (M.factorization 17) 1)
        (min (M.factorization 19) 1) (min (M.factorization 23) 1)
      = ∏ p ∈ w7P8.toFinset,
          w12IhiFactor p (min (M.factorization p) (w12capOf p)) (w12capOf p) := by
    rw [w12prodT8]
    norm_num [w12Ihi, w12capOf]
  constructor
  · rw [hIloT, hIeq]
    apply Finset.prod_le_prod
    · intro p hpT
      exact w12F_nonneg (w7P8_prime p (List.mem_toFinset.mp hpT))
    · intro p hpT
      exact w12F_mono (w7P8_prime p (List.mem_toFinset.mp hpT)) (min_le_left _ _)
  · rw [hIeq, hIhiT]
    apply Finset.prod_le_prod
    · intro p hpT
      exact w12F_nonneg (w7P8_prime p (List.mem_toFinset.mp hpT))
    · intro p hpT
      have hpprime : p.Prime := w7P8_prime p (List.mem_toFinset.mp hpT)
      by_cases hb : min (M.factorization p) (w12capOf p) = w12capOf p
      · unfold w12IhiFactor
        rw [if_pos hb, w12F_eq hpprime]
        exact w508_sigma_prime_pow_div_le hpprime
      · unfold w12IhiFactor
        rw [if_neg hb]
        have hv : M.factorization p = min (M.factorization p) (w12capOf p) := by
          omega
        exact le_of_eq (congrArg _ hv)

/-! ## 4. Admissible pairs have `47 < M*q` -/

theorem w12_Mq_gt47 {M q : ℕ} (hadm : w606Adm M q) : 47 < M * q := by
  obtain ⟨hq, hqn, hqodd, hM0, hModd, _hdef, hIlo, _hIhi⟩ := hadm
  have hq3 : 3 ≤ q := w8_prime_ge_three hq hqodd
  by_contra hle
  push_neg at hle
  have hM15 : M ≤ 15 := by
    have h3M : M * 3 ≤ M * q := Nat.mul_le_mul_left M hq3
    omega
  have hq47' : q ≤ 47 := by
    have hle1 : q ≤ M * q := Nat.le_mul_of_pos_left q hM0
    omega
  have hL32 : (3 : ℚ) / 2 ≤ 2 * (q : ℚ) / ((q : ℚ) + 1) := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.succ_pos q)]
    have hq3q : (3 : ℚ) ≤ q := by exact_mod_cast hq3
    push_cast
    linarith
  obtain ⟨t, ht⟩ := hModd
  have ht7 : t ≤ 7 := by omega
  interval_cases t <;> rw [ht] at hIlo hqn hle <;>
    norm_num [I, sigma] at hIlo hqn hle
  all_goals
    first
      | linarith
      | (interval_cases q <;>
         first | (norm_num at hq; done) | (norm_num at hqn; done) |
           (have hle13 : (∑ x ∈ Nat.divisors 9, (x : ℚ)) ≤ 13 := by
              have hsub : Nat.divisors 9 ⊆ {1, 3, 9} := by
                intro x hx
                rw [Nat.mem_divisors] at hx
                obtain ⟨hdvd, -⟩ := hx
                have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
                have hxle : x ≤ 9 := Nat.le_of_dvd (by norm_num) hdvd
                interval_cases x <;>
                  first | (norm_num at hdvd; done) | norm_num
              calc (∑ x ∈ Nat.divisors 9, (x : ℚ))
                  ≤ ∑ x ∈ ({1, 3, 9} : Finset ℕ), (x : ℚ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub
                      (fun i _ _ => by positivity)
                _ = 13 := by norm_num
            linarith) |
           (norm_num at hIlo; done) | (norm_num at hle; done))

/-! ## 5. `B47` is determined by the capped pattern -/

theorem w12Canon_fact (b0 b1 b2 b3 b4 b5 b6 b7 p : ℕ) :
    (w12Canon b0 b1 b2 b3 b4 b5 b6 b7).factorization p
      = w12Bval b0 b1 b2 b3 b4 b5 b6 b7 p := by
  simp [w12Canon, w12Bval, Finsupp.add_apply, Finsupp.single_apply,
    Nat.Prime.factorization_pow (show Nat.Prime 3 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 5 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 7 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 11 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 13 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 17 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 19 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 23 by norm_num)]

theorem w12_fact_le_of_le47 {d p c : ℕ} (hd0 : d ≠ 0) (hd : d ≤ 47)
    (h : 47 < p ^ (c + 1)) : d.factorization p ≤ c := by
  by_contra hc
  push_neg at hc
  have hdvd : p ^ (c + 1) ∣ d :=
    dvd_trans (pow_dvd_pow p hc) (Nat.ordProj_dvd d p)
  have hle : p ^ (c + 1) ≤ d :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
  omega

theorem w12_B47_eq_pattern {M q qr b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (hq : q.Prime) (hqn : ¬ q ∣ M) (hM0 : 0 < M) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hqrprime : qr.Prime)
    (hqrcases : (qr = q ∧ q ≤ 47) ∨ (qr = 53 ∧ 47 < q))
    (hbval : ∀ p ∈ w7P8, w12Bval b0 b1 b2 b3 b4 b5 b6 b7 p
      = min (M.factorization p) (w12capOf p))
    (hMq : 47 < M * q) (hcanon : 47 < w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr) :
    w606B47 (M * q) = w606B47 (w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr) := by
  have hMne : M ≠ 0 := Nat.ne_of_gt hM0
  have hcanon0 : w12Canon b0 b1 b2 b3 b4 b5 b6 b7 ≠ 0 := by
    unfold w12Canon
    positivity
  have hMqne : M * q ≠ 0 := mul_ne_zero hMne hq.ne_zero
  have hCne : w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr ≠ 0 :=
    mul_ne_zero hcanon0 hqrprime.ne_zero
  have factM0 : ∀ p : ℕ, p ∉ w7P8 → M.factorization p = 0 := by
    intro p hp
    by_cases hpp : p.Prime
    · by_cases hpdvd : p ∣ M
      · exfalso
        have hp23 : p ≤ 23 := hpmax p hpp hpdvd
        have hp2 : 2 ≤ p := hpp.two_le
        interval_cases p <;>
          first | (obtain ⟨k, hk⟩ := hodd; obtain ⟨m, hm⟩ := hpdvd; omega) |
            exact hp (by decide) | norm_num at hpp
      · exact Nat.factorization_eq_zero_of_not_dvd hpdvd
    · exact Nat.factorization_eq_zero_of_not_prime M hpp
  have hple23 : ∀ p ∈ w7P8, p ≤ 23 := by
    intro p hp
    fin_cases hp <;> norm_num
  have hcap47 : ∀ p ∈ w7P8, 47 < p ^ (w12capOf p + 1) := by
    intro p hp
    fin_cases hp <;> norm_num [w12capOf]
  have eMq : ∀ p : ℕ, (M * q).factorization p
      = M.factorization p + (if q = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul hMne hq.ne_zero, hq.factorization]
    simp [Finsupp.add_apply, Finsupp.single_apply]
  have eC : ∀ p : ℕ, (w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr).factorization p
      = w12Bval b0 b1 b2 b3 b4 b5 b6 b7 p + (if qr = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul hcanon0 hqrprime.ne_zero, hqrprime.factorization,
      Finsupp.add_apply, Finsupp.single_apply, w12Canon_fact]
  ext d
  by_cases hd0 : d = 0
  · subst hd0
    simp [w606B47, hMqne, hCne]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have key : d ≤ 47 → ∀ p : ℕ, d.factorization p ≤ (M * q).factorization p ↔
        d.factorization p ≤ (w12Canon b0 b1 b2 b3 b4 b5 b6 b7 * qr).factorization p := by
      intro hd47 p
      rw [eMq p, eC p]
      by_cases hp8 : p ∈ w7P8
      · have hbv := hbval p hp8
        have hde : d.factorization p ≤ w12capOf p :=
          w12_fact_le_of_le47 hd0 hd47 (hcap47 p hp8)
        have hv0fn : q = p → M.factorization p = 0 := by
          intro h1
          rw [← h1]
          exact Nat.factorization_eq_zero_of_not_dvd hqn
        by_cases h1 : q = p <;> by_cases h2 : qr = p <;> simp [h1, h2]
        · have hv0 := hv0fn h1
          omega
        · exfalso
          rcases hqrcases with ⟨hqrq, -⟩ | ⟨-, h47q⟩
          · exact h2 (hqrq.trans h1)
          · have hp23 := hple23 p hp8
            omega
        · exfalso
          rcases hqrcases with ⟨hqrq, -⟩ | ⟨hqr53, -⟩
          · exact h1 (hqrq.symm.trans h2)
          · have hp23 := hple23 p hp8
            omega
        · omega
      · have hm0 := factM0 p hp8
        have hb0v : w12Bval b0 b1 b2 b3 b4 b5 b6 b7 p = 0 := by
          have hne3 : ¬(3 = p) := by rintro rfl; exact hp8 (by decide)
          have hne5 : ¬(5 = p) := by rintro rfl; exact hp8 (by decide)
          have hne7 : ¬(7 = p) := by rintro rfl; exact hp8 (by decide)
          have hne11 : ¬(11 = p) := by rintro rfl; exact hp8 (by decide)
          have hne13 : ¬(13 = p) := by rintro rfl; exact hp8 (by decide)
          have hne17 : ¬(17 = p) := by rintro rfl; exact hp8 (by decide)
          have hne19 : ¬(19 = p) := by rintro rfl; exact hp8 (by decide)
          have hne23 : ¬(23 = p) := by rintro rfl; exact hp8 (by decide)
          simp [w12Bval, hne3, hne5, hne7, hne11, hne13, hne17, hne19, hne23]
        by_cases h1 : q = p <;> by_cases h2 : qr = p <;> simp [h1, h2]
        · omega
        · have h47q : 47 < q := by
            rcases hqrcases with ⟨hqrq, -⟩ | ⟨-, hh⟩
            · exfalso; exact h2 (hqrq.trans h1)
            · exact hh
          have hde0 : d.factorization p = 0 :=
            Nat.factorization_eq_zero_of_lt (by omega)
          omega
        · have hp53 : p = 53 := by
            rcases hqrcases with ⟨hqrq, -⟩ | ⟨hqr53, -⟩
            · exfalso; exact h1 (hqrq.symm.trans h2)
            · exact h2.symm.trans hqr53
          have hde0 : d.factorization p = 0 :=
            Nat.factorization_eq_zero_of_lt (by omega)
          omega
        · omega
    simp only [w606B47, Finset.mem_filter, Nat.mem_properDivisors]
    constructor
    · rintro ⟨⟨hdvd, -⟩, hd47⟩
      refine ⟨⟨?_, by omega⟩, hd47⟩
      rw [← Nat.factorization_le_iff_dvd hd0 hCne, Finsupp.le_def]
      intro p
      exact (key hd47 p).mp ((Nat.factorization_le_iff_dvd hd0 hMqne).mpr hdvd p)
    · rintro ⟨⟨hdvd, -⟩, hd47⟩
      refine ⟨⟨?_, by omega⟩, hd47⟩
      rw [← Nat.factorization_le_iff_dvd hd0 hMqne, Finsupp.le_def]
      intro p
      exact (key hd47 p).mpr ((Nat.factorization_le_iff_dvd hd0 hCne).mpr hdvd p)

/-! ## 6. Main conditional theorem -/

theorem w12_w8BaseEnum_of_enum (hEnum : w12Enum6138) : w8BaseEnum := by
  intro M q hadm hpmax
  have hMq47 : 47 < M * q := w12_Mq_gt47 hadm
  obtain ⟨hq, hqn, hqodd, hM0, hModd, _hdef, hIlo, hIhi2⟩ := hadm
  push_cast at hIlo
  obtain ⟨hIlole, hIlehi⟩ := w12_I_bounds hM0 hModd hpmax
  have hbval : ∀ p ∈ w7P8,
      w12Bval (min (M.factorization 3) 3) (min (M.factorization 5) 2)
          (min (M.factorization 7) 1) (min (M.factorization 11) 1)
          (min (M.factorization 13) 1) (min (M.factorization 17) 1)
          (min (M.factorization 19) 1) (min (M.factorization 23) 1) p
        = min (M.factorization p) (w12capOf p) := by
    intro p hp
    fin_cases hp <;> simp [w12Bval, w12capOf]
  have hfact0 : ∀ p : ℕ, p = q → M.factorization p = 0 := by
    intro p hp
    rw [hp]
    exact Nat.factorization_eq_zero_of_not_dvd hqn
  have key : ∀ qr : ℕ, qr.Prime →
      ((qr = q ∧ q ≤ 47) ∨ (qr = 53 ∧ 47 < q)) →
      qr ∈ w12QReps →
      (2 * (qr : ℚ)) / ((qr : ℚ) + 1) <
        w12Ihi (min (M.factorization 3) 3) (min (M.factorization 5) 2)
          (min (M.factorization 7) 1) (min (M.factorization 11) 1)
          (min (M.factorization 13) 1) (min (M.factorization 17) 1)
          (min (M.factorization 19) 1) (min (M.factorization 23) 1) →
      (qr = 3 → min (M.factorization 3) 3 = 0) →
      (qr = 5 → min (M.factorization 5) 2 = 0) →
      (qr = 7 → min (M.factorization 7) 1 = 0) →
      (qr = 11 → min (M.factorization 11) 1 = 0) →
      (qr = 13 → min (M.factorization 13) 1 = 0) →
      (qr = 17 → min (M.factorization 17) 1 = 0) →
      (qr = 19 → min (M.factorization 19) 1 = 0) →
      (qr = 23 → min (M.factorization 23) 1 = 0) →
      (w8BandK (M * q) 24 ∧ 2 * 24 + 46 ≤ ∑ d ∈ w606B47 (M * q), d ∧ 24 ≤ M * q) ∨
      (w8BetaA M ∧ w8BandK (M * q) 27 ∧
        2 * 27 + 46 ≤ ∑ d ∈ w606B47 (M * q), d) ∨
      (w8BetaB M ∧ q = 29 ∧ w8BandK (M * q) 26 ∧
        2 * 26 + 46 ≤ ∑ d ∈ w606B47 (M * q), d) := by
    intro qr hqrprime hqrcases hqrmem hLqr hq3 hq5 hq7 hq11 hq13 hq17 hq19 hq23
    have hIlo2 : w12Ilo (min (M.factorization 3) 3) (min (M.factorization 5) 2)
        (min (M.factorization 7) 1) (min (M.factorization 11) 1)
        (min (M.factorization 13) 1) (min (M.factorization 17) 1)
        (min (M.factorization 19) 1) (min (M.factorization 23) 1) < 2 :=
      lt_of_le_of_lt hIlole hIhi2
    obtain ⟨hcanon47, hcases⟩ := hEnum _ _ _ _ _ _ _ _ qr
      (min_le_right _ _) (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
      (min_le_right _ _) (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
      hqrmem hq3 hq5 hq7 hq11 hq13 hq17 hq19 hq23 hIlo2 hLqr
    have hBeq := w12_B47_eq_pattern hq hqn hM0 hModd hpmax hqrprime hqrcases
      hbval hMq47 hcanon47
    have hbandEq : ∀ K : ℕ, w8BandK (M * q) K ↔
        w8BandK (w12Canon (min (M.factorization 3) 3) (min (M.factorization 5) 2)
          (min (M.factorization 7) 1) (min (M.factorization 11) 1)
          (min (M.factorization 13) 1) (min (M.factorization 17) 1)
          (min (M.factorization 19) 1) (min (M.factorization 23) 1) * qr) K := by
      intro K
      unfold w8BandK
      rw [hBeq]
    have hsumEq : (∑ d ∈ w606B47 (M * q), d)
        = ∑ d ∈ w606B47 (w12Canon (min (M.factorization 3) 3)
            (min (M.factorization 5) 2) (min (M.factorization 7) 1)
            (min (M.factorization 11) 1) (min (M.factorization 13) 1)
            (min (M.factorization 17) 1) (min (M.factorization 19) 1)
            (min (M.factorization 23) 1) * qr), d := by
      rw [hBeq]
    rcases hcases with h24 | ha | hb
    · left
      obtain ⟨hband, hsum, -⟩ := h24
      exact ⟨(hbandEq 24).mpr hband, by rw [hsumEq]; exact hsum, by omega⟩
    · right
      left
      obtain ⟨hpat, hband, hsum⟩ := ha
      refine ⟨⟨hpat.1, hpat.2.1, hpat.2.2.1, hpat.2.2.2.1, hpat.2.2.2.2.1,
        hpat.2.2.2.2.2.1, hpat.2.2.2.2.2.2.1, hpat.2.2.2.2.2.2.2⟩,
        (hbandEq 27).mpr hband, ?_⟩
      rw [hsumEq]
      exact hsum
    · right
      right
      obtain ⟨hpat, hqr29, hband, hsum⟩ := hb
      have hq29 : q = 29 := by
        rcases hqrcases with ⟨hqrq, -⟩ | ⟨hqr53, -⟩ <;> omega
      refine ⟨⟨hpat.1, hpat.2.1, hpat.2.2.1, hpat.2.2.2.1, hpat.2.2.2.2.1,
        hpat.2.2.2.2.2.1, hpat.2.2.2.2.2.2.1, hpat.2.2.2.2.2.2.2⟩,
        hq29, (hbandEq 26).mpr hband, ?_⟩
      rw [hsumEq]
      exact hsum
  by_cases hq47 : q ≤ 47
  · have hq3le : 3 ≤ q := w8_prime_ge_three hq hqodd
    refine key q hq (Or.inl ⟨rfl, hq47⟩) ?_ (lt_of_lt_of_le hIlo hIlehi)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show q ∈ w12QReps
      unfold w12QReps
      interval_cases q <;> first | decide | (norm_num at hq)
    · intro h; have hh := hfact0 3 h.symm; simp [hh]
    · intro h; have hh := hfact0 5 h.symm; simp [hh]
    · intro h; have hh := hfact0 7 h.symm; simp [hh]
    · intro h; have hh := hfact0 11 h.symm; simp [hh]
    · intro h; have hh := hfact0 13 h.symm; simp [hh]
    · intro h; have hh := hfact0 17 h.symm; simp [hh]
    · intro h; have hh := hfact0 19 h.symm; simp [hh]
    · intro h; have hh := hfact0 23 h.symm; simp [hh]
  · have h47q : 47 < q := by omega
    have h53le : 53 ≤ q := by
      by_contra hlt
      push_neg at hlt
      interval_cases q <;> norm_num at hq
    have hL53 : (2 * (53 : ℚ)) / ((53 : ℚ) + 1)
        ≤ 2 * (q : ℚ) / ((q : ℚ) + 1) := by
      rcases eq_or_lt_of_le h53le with h | h
      · subst h; exact le_refl _
      · exact le_of_lt (w508_two_div_mono (x := (53 : ℚ)) (y := (q : ℚ))
          (by norm_num) (by exact_mod_cast h))
    refine key 53 (by norm_num) (Or.inr ⟨rfl, h47q⟩) (by decide)
      (lt_of_le_of_lt hL53 (lt_of_lt_of_le hIlo hIlehi))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; norm_num at h
    · intro h; norm_num at h
    · intro h; norm_num at h
    · intro h; norm_num at h
    · intro h; norm_num at h
    · intro h; norm_num at h
    · intro h; norm_num at h
    · intro h; norm_num at h

end Erdos470
