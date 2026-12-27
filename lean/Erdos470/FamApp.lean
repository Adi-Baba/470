import Erdos470.StepCost53e
import Erdos470.StepCost53h0
import Erdos470.StepCost53
import Mathlib.Tactic

/-!
# Wave18-18 (H2 Phase-8, claim A): FAM-APP — family-excess application

Math companion: `wave18_18_famapp.md`. Proves, from integrated
`w20_Psi_ge_family` (`StepCost53h0.lean:508`), the unconditional
per-scale family application (`w18_fam_app_le`):
`σ(d·p^i) + excess ≤ exact sum` in ℚ, where `excess` is the `R0`-family
sum of `w18FamExcessCore` (`wave18_04_restated.lean:166`, def copied
verbatim below except the excess is folded as `w18Excess`, defeq).
Then the deficit monotonicity reduction (`w18_deficit_le_excess_of_base`):
a base bound `Δ_{i0} ≤ excess_{i0}` at some `i0≤i` implies the bound at
`i`, via `Δ_{k+1}=pΔ_k−(p−1)·53−σ(d)≤pΔ_k` and `excess_{k+1}≥p·excess_k`.
The base at `i0=i_min` is exactly certificate (★) of wave18_04 §3,
verified externally by `wave18_04_check.py` (PASS, see .md).
Finally `w18_R0sq_spec` constructs `R0=∏_{r∈S}r ∣ A/d` coprime to `d`
for any finset `S` of primes dividing `A` but not `d` (at call sites
`S=suppA∖suppd=SA∖suppd`, β-shape facts via `w20_supp_cofactor` +
`w20_beta*_supp`), and `w18_exactSum_of_supp_invariant` assembles:
supp-invariant shape facts + (★)-base ⟹ exact-sum conclusion.
This discharges the FAM-APP antecedent of `w18ExactSumCoreR`
(wave18_13 native form) from β-shape facts + the finite certificate.
-/

namespace Erdos470

open Finset

/-- Family excess (ℚ form): `Σ_{t≤i} p^{i−t} Σ_{s∣R0,s>1} s·Σ_{u∣d,su≤dp^t} u`. -/
def w18Excess (R0 d p i : ℕ) : ℚ :=
  ∑ t ∈ Finset.range (i + 1), ((p : ℚ) ^ (i - t)) *
    (∑ s ∈ R0.divisors.filter (fun s => 1 < s), (s : ℚ) *
      ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ))

/-- Deficit `Δ_i = (2dp^i+53) − σ(dp^i)` in ℚ. -/
def w18Deficit (d p i : ℕ) : ℚ :=
  ((2 * (d * p ^ i) + 53 : ℕ) : ℚ) - (sigma (d * p ^ i) : ℚ)

/-- `w18FamExcessCore` of `wave18_04_restated.lean:166` (verbatim,
excess folded via `w18Excess`, definitionally equal). -/
def w18FamExcessCore : Prop :=
  ∀ (A d p i R0 : ℕ), p.Prime → ¬ p ∣ A → d ∣ A → 0 < d → d < 12 * p →
    0 < R0 → R0 ∣ A / d → (∀ r : ℕ, r.Prime → r ∣ R0 → ¬ r ∣ d) →
    sigma (d * p ^ i) < 2 * (d * p ^ i) + 53 →
    ((2 * (d * p ^ i) + 53 : ℕ) : ℚ) ≤ (sigma (d * p ^ i) : ℚ) +
      w18Excess R0 d p i

/-- **FAM-APP (unconditional per-scale application).** For any `R0∣A/d`
coprime to `d`, `w20_Psi_ge_family` at every scale `dp^t` (split off the
`s=1` term `=σ(d)`) plus the σ-base scaling gives
`σ(dp^i) + excess ≤ exact sum` in ℚ. -/
theorem w18_fam_app_le {A d p i R0 : ℕ} (hp : p.Prime) (hpA : ¬ p ∣ A)
    (hdA : d ∣ A) (hdpos : 0 < d) (hR0pos : 0 < R0) (hR0 : R0 ∣ A / d)
    (hdisj : ∀ r : ℕ, r.Prime → r ∣ R0 → ¬ r ∣ d) :
    (sigma (d * p ^ i) : ℚ) + w18Excess R0 d p i ≤
      ((∑ t ∈ Finset.range (i + 1), p ^ (i - t) * Psi A (d * p ^ t + 1) : ℕ) : ℚ) := by
  have hApos : 0 < A := by
    by_contra hcon
    have hz : A = 0 := Nat.eq_zero_of_not_pos hcon
    exact hpA (hz ▸ dvd_zero p)
  have hpd : ¬ p ∣ d := fun h => hpA (dvd_trans h hdA)
  have hcop1 : Nat.Coprime d p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
  have hsigsum : sigma (d * p ^ i) =
      ∑ t ∈ Finset.range (i + 1), p ^ (i - t) * sigma d := by
    by_cases hi : i = 0
    · subst hi
      simp
    · have hposi : 0 < i := Nat.pos_of_ne_zero hi
      have hcopi : Nat.Coprime d (p ^ i) :=
        (Nat.coprime_pow_right_iff hposi _ _).mpr hcop1
      calc sigma (d * p ^ i) = sigma d * sigma (p ^ i) :=
            sigma_mul_of_coprime hcopi
        _ = ∑ t ∈ Finset.range (i + 1), p ^ (i - t) * sigma d := by
            rw [sigma_prime_pow_sum hp, Finset.mul_sum, ← Finset.sum_mul,
              show (∑ t ∈ Finset.range (i + 1), p ^ (i - t)) =
                ∑ t ∈ Finset.range (i + 1), p ^ t from
                Finset.sum_range_reflect (fun t => p ^ t) (i + 1),
              Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro t _
            ring
  have hsigcast : (sigma d : ℚ) = ∑ u ∈ d.divisors, (u : ℚ) := by
    simp [sigma]
  have hsplit : ∀ t : ℕ, (sigma d : ℚ) +
        (∑ s ∈ R0.divisors.filter (fun s => 1 < s), (s : ℚ) *
          ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ))
      ≤ (Psi A (d * p ^ t + 1) : ℚ) := by
    intro t
    have hfam := w20_Psi_ge_family (N := A) (D := d) (R0 := R0) (X := d * p ^ t)
      hApos.ne' hdpos.ne' hdA hR0 hR0pos hdisj
    have h1mem : (1 : ℕ) ∈ R0.divisors := Nat.one_mem_divisors.mpr hR0pos.ne'
    have herase : R0.divisors.erase 1 =
        R0.divisors.filter (fun s => 1 < s) := by
      ext s
      simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hne, hdvd, hne0⟩
        have hspos : 0 < s := Nat.pos_of_dvd_of_pos hdvd hR0pos
        exact ⟨⟨hdvd, hne0⟩, by omega⟩
      · rintro ⟨⟨hdvd, hne0⟩, hlt⟩
        exact ⟨by omega, hdvd, hne0⟩
    have hf1 : (∑ u ∈ d.divisors.filter (fun u => 1 * u ≤ d * p ^ t), (u : ℚ)) =
        (sigma d : ℚ) := by
      have hflt : ∀ u ∈ d.divisors, 1 * u ≤ d * p ^ t := by
        intro u hu
        rw [Nat.mem_divisors] at hu
        have hule : u ≤ d := Nat.le_of_dvd hdpos hu.1
        have hple : d ≤ d * p ^ t := by
          calc d = d * 1 := (mul_one d).symm
            _ ≤ d * p ^ t :=
                Nat.mul_le_mul_left _ (Nat.one_le_pow t p hp.pos)
        simpa using le_trans hule hple
      rw [Finset.filter_true_of_mem hflt, hsigcast]
    have hsum_split : (∑ s ∈ R0.divisors, (s : ℚ) *
          ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ)) =
        (sigma d : ℚ) +
          ∑ s ∈ R0.divisors.filter (fun s => 1 < s), (s : ℚ) *
            ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ) := by
      rw [← herase, ← Finset.add_sum_erase _ _ h1mem, hf1]
      simp
    rw [hsum_split] at hfam
    exact hfam
  have hcast : ((∑ t ∈ Finset.range (i + 1),
        p ^ (i - t) * Psi A (d * p ^ t + 1) : ℕ) : ℚ) =
      ∑ t ∈ Finset.range (i + 1), (p ^ (i - t) : ℚ) *
        (Psi A (d * p ^ t + 1) : ℚ) := by
    simp
  have hleft : (∑ t ∈ Finset.range (i + 1), (p ^ (i - t) : ℚ) *
        ((sigma d : ℚ) +
          ∑ s ∈ R0.divisors.filter (fun s => 1 < s), (s : ℚ) *
            ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ))) =
      (sigma (d * p ^ i) : ℚ) + w18Excess R0 d p i := by
    have hsig2 : (sigma (d * p ^ i) : ℚ) =
        ∑ t ∈ Finset.range (i + 1), (p ^ (i - t) : ℚ) * (sigma d : ℚ) := by
      rw [hsigsum]
      simp
    rw [hsig2]
    unfold w18Excess
    simp only [mul_add, Finset.sum_add_distrib]
  calc (sigma (d * p ^ i) : ℚ) + w18Excess R0 d p i
      = ∑ t ∈ Finset.range (i + 1), (p ^ (i - t) : ℚ) *
          ((sigma d : ℚ) +
            ∑ s ∈ R0.divisors.filter (fun s => 1 < s), (s : ℚ) *
              ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ)) :=
        hleft.symm
    _ ≤ ∑ t ∈ Finset.range (i + 1), (p ^ (i - t) : ℚ) *
          (Psi A (d * p ^ t + 1) : ℚ) := by
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_left (hsplit t) (by positivity)
    _ = ((∑ t ∈ Finset.range (i + 1),
          p ^ (i - t) * Psi A (d * p ^ t + 1) : ℕ) : ℚ) := hcast.symm

/-- Excess scaling: `excess_{k+1} ≥ p·excess_k` (extra top term `≥0`). -/
theorem w18_excess_succ_ge {R0 d p k : ℕ} :
    (p : ℚ) * w18Excess R0 d p k ≤ w18Excess R0 d p (k + 1) := by
  have hFt : ∀ t : ℕ, 0 ≤ ∑ s ∈ R0.divisors.filter (fun s => 1 < s), (s : ℚ) *
      ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ) := by
    intro t
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (Nat.cast_nonneg s)
      (Finset.sum_nonneg fun u _ => Nat.cast_nonneg u)
  have hterm : ∀ t ∈ Finset.range (k + 1),
      (p : ℚ) * (((p : ℚ) ^ (k - t)) *
        ∑ s ∈ R0.divisors.filter (fun s => 1 < s), (s : ℚ) *
          ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ)) =
      ((p : ℚ) ^ (k + 1 - t)) *
        ∑ s ∈ R0.divisors.filter (fun s => 1 < s), (s : ℚ) *
          ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hexp : k + 1 - t = (k - t) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hmul : (p : ℚ) * w18Excess R0 d p k =
      ∑ t ∈ Finset.range (k + 1), ((p : ℚ) ^ (k + 1 - t)) *
        ∑ s ∈ R0.divisors.filter (fun s => 1 < s), (s : ℚ) *
          ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), (u : ℚ) := by
    unfold w18Excess
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  rw [hmul]
  unfold w18Excess
  conv_rhs => rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hFt (k + 1)))

/-- Deficit scaling: `Δ_{k+1} ≤ p·Δ_k`, via
`Δ_{k+1} = pΔ_k − (p−1)·53 − σ(d)` (`σ(p^{k+1})=pσ(p^k)+1`). -/
theorem w18_deficit_succ_le {d p k : ℕ} (hp : p.Prime) (hdpos : 0 < d)
    (hpd : ¬ p ∣ d) :
    w18Deficit d p (k + 1) ≤ (p : ℚ) * w18Deficit d p k := by
  have hcop1 : Nat.Coprime d p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
  have hcopk : ∀ j : ℕ, Nat.Coprime d (p ^ j) := by
    intro j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp
    · exact (Nat.coprime_pow_right_iff hj _ _).mpr hcop1
  have hsigp : sigma (p ^ (k + 1)) = p * sigma (p ^ k) + 1 := by
    rw [sigma_prime_pow_sum hp, sigma_prime_pow_sum hp, Finset.sum_range_succ']
    simp only [pow_zero]
    rw [Finset.mul_sum]
    have hshift : (∑ j ∈ Finset.range (k + 1), p ^ (j + 1)) =
        ∑ j ∈ Finset.range (k + 1), p * p ^ j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ']
    omega
  have h1 : (sigma (d * p ^ (k + 1)) : ℚ) =
      (sigma d : ℚ) * ((p : ℚ) * (sigma (p ^ k) : ℚ) + 1) := by
    have h := sigma_mul_of_coprime (hcopk (k + 1))
    rw [hsigp] at h
    calc (sigma (d * p ^ (k + 1)) : ℚ) = ((sigma d * (p * sigma (p ^ k) + 1) : ℕ) : ℚ) := by
          rw [h]
      _ = (sigma d : ℚ) * ((p : ℚ) * (sigma (p ^ k) : ℚ) + 1) := by push_cast; ring
  have h2 : (sigma (d * p ^ k) : ℚ) = (sigma d : ℚ) * (sigma (p ^ k) : ℚ) := by
    have h := sigma_mul_of_coprime (hcopk k)
    rw [h]
    push_cast
    ring
  have hdiff : w18Deficit d p (k + 1) =
      (p : ℚ) * w18Deficit d p k - (((p : ℚ) - 1) * 53 + (sigma d : ℚ)) := by
    unfold w18Deficit
    rw [h1, h2]
    push_cast
    rw [pow_succ]
    ring
  rw [hdiff]
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hsd : (0 : ℚ) ≤ sigma d := Nat.cast_nonneg _
  linarith

/-- Monotonicity reduction: base bound at `i0≤i` propagates to `i`.
This is the analytic content reducing `w18FamExcessCore` to (★) at `i_min`. -/
theorem w18_deficit_le_excess_of_base {d p R0 i0 i : ℕ} (hp : p.Prime)
    (hdpos : 0 < d) (hpd : ¬ p ∣ d) (hi : i0 ≤ i)
    (hbase : w18Deficit d p i0 ≤ w18Excess R0 d p i0) :
    w18Deficit d p i ≤ w18Excess R0 d p i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    have e : i0 + (m + 1) = (i0 + m) + 1 := by ring
    rw [e]
    have h1 := w18_deficit_succ_le (d := d) (p := p) (k := i0 + m) hp hdpos hpd
    have h2 := w18_excess_succ_ge (R0 := R0) (d := d) (p := p) (k := i0 + m)
    have h3 : (p : ℚ) * w18Deficit d p (i0 + m) ≤ (p : ℚ) * w18Excess R0 d p (i0 + m) :=
      mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg p)
    linarith

/-- `w18FamExcessCore` instance from a (★)-base at some `i0≤i`. -/
theorem w18FamExcessCore_of_base {A d p i R0 : ℕ} (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hdA : d ∣ A) (hdpos : 0 < d) (hdlt : d < 12 * p)
    (hR0pos : 0 < R0) (hR0 : R0 ∣ A / d)
    (hdisj : ∀ r : ℕ, r.Prime → r ∣ R0 → ¬ r ∣ d)
    (hsigma : sigma (d * p ^ i) < 2 * (d * p ^ i) + 53)
    (hbase : ∃ i0 ≤ i, w18Deficit d p i0 ≤ w18Excess R0 d p i0) :
    ((2 * (d * p ^ i) + 53 : ℕ) : ℚ) ≤ (sigma (d * p ^ i) : ℚ) +
      w18Excess R0 d p i := by
  obtain ⟨i0, hi0le, hbasei0⟩ := hbase
  have hpd : ¬ p ∣ d := fun h => hpA (dvd_trans h hdA)
  have hdef := w18_deficit_le_excess_of_base hp hdpos hpd hi0le hbasei0
  unfold w18Deficit at hdef
  linarith

/-- `R0=∏_{r∈S}r` specification: positive, divides `A/d`, coprime to `d`,
for any finset `S` of primes dividing `A` but not `d`. -/
theorem w18_R0sq_spec {A d : ℕ} {S : Finset ℕ} (hdA : d ∣ A) (hdpos : 0 < d)
    (hA0 : A ≠ 0)
    (hS : ∀ r ∈ S, r.Prime ∧ r ∣ A ∧ ¬ r ∣ d) :
    0 < ∏ r ∈ S, r ∧ (∏ r ∈ S, r) ∣ A / d ∧
      (∀ r : ℕ, r.Prime → r ∣ ∏ r' ∈ S, r' → ¬ r ∣ d) := by
  have hApos : 0 < A := Nat.pos_of_ne_zero hA0
  have hAd0 : A / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hApos hdA) hdpos).ne'
  have hprodpos : 0 < ∏ r ∈ S, r :=
    Finset.prod_pos (fun r hr => (hS r hr).1.pos)
  have hfac : ∀ x : ℕ, (∏ r ∈ S, r).factorization x =
      if x ∈ S then 1 else 0 := by
    intro x
    rw [Nat.factorization_prod (fun r hr => (hS r hr).1.ne_zero),
      Finsupp.finsetSum_apply]
    have hterm : ∀ r ∈ S, r.factorization x = if r = x then 1 else 0 := by
      intro r hr
      rw [(hS r hr).1.factorization]
      by_cases hrx : r = x
      · subst hrx
        simp
      · simp [Finsupp.single_apply, hrx]
    rw [Finset.sum_congr rfl hterm]
    by_cases hx : x ∈ S
    · rw [if_pos hx]
      rw [Finset.sum_eq_single_of_mem (f := fun r => if r = x then (1 : ℕ) else 0)
        x hx (fun b _ hb => if_neg hb)]
      simp
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro r hr
      by_cases hxx : r = x
      · subst hxx
        exact absurd hr hx
      · exact if_neg hxx
  refine ⟨hprodpos, ?_, ?_⟩
  · rw [← Nat.factorization_le_iff_dvd hprodpos.ne' hAd0]
    intro x
    rw [hfac x, Nat.factorization_div hdA]
    change (if x ∈ S then 1 else 0) ≤ A.factorization x - d.factorization x
    by_cases hx : x ∈ S
    · rw [if_pos hx]
      obtain ⟨hxprime, hxdvdA, hxdvd⟩ := hS x hx
      have h1 : 1 ≤ A.factorization x := by
        have h := (hxprime.pow_dvd_iff_le_factorization hApos.ne').mp
          (show x ^ 1 ∣ A from by simpa using hxdvdA)
        simpa using h
      rw [Nat.factorization_eq_zero_of_not_dvd hxdvd]
      omega
    · rw [if_neg hx]
      exact Nat.zero_le _
  · intro r hrprime hrdvd
    by_contra hdvd
    have h1le : 1 ≤ (∏ r' ∈ S, r').factorization r := by
      have h := (hrprime.pow_dvd_iff_le_factorization hprodpos.ne').mp
        (show r ^ 1 ∣ ∏ r' ∈ S, r' from by simpa using hrdvd)
      simpa using h
    rw [hfac r] at h1le
    have hrS : r ∈ S := by
      by_contra h
      rw [if_neg h] at h1le
      omega
    exact (hS r hrS).2.2 hdvd

/-- Exact-sum conclusion from supp-shape facts + (★)-base:
β-shape facts packaged as `S` (at call sites `S=suppA∖suppd`). -/
theorem w18_exactSum_of_supp_shape {A d p i : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hpA : ¬ p ∣ A) (hdA : d ∣ A) (hdpos : 0 < d)
    (_hdlt : d < 12 * p)
    (hS : ∀ r ∈ S, r.Prime ∧ r ∣ A ∧ ¬ r ∣ d)
    (_hsigma : sigma (d * p ^ i) < 2 * (d * p ^ i) + 53)
    (hbase : ∃ i0 ≤ i, w18Deficit d p i0 ≤ w18Excess (∏ r ∈ S, r) d p i0) :
    2 * (d * p ^ i) + 53 ≤
      ∑ t ∈ Finset.range (i + 1), p ^ (i - t) * Psi A (d * p ^ t + 1) := by
  have hA0 : A ≠ 0 := by
    intro hz
    exact hpA (hz ▸ dvd_zero p)
  obtain ⟨hR0pos, hR0dvd, hR0disj⟩ := w18_R0sq_spec hdA hdpos hA0 hS
  obtain ⟨i0, hi0le, hbasei0⟩ := hbase
  have hpd : ¬ p ∣ d := fun h => hpA (dvd_trans h hdA)
  have hdef := w18_deficit_le_excess_of_base hp hdpos hpd hi0le hbasei0
  have hfam := w18_fam_app_le (i := i) (R0 := ∏ r ∈ S, r) hp hpA hdA hdpos hR0pos
    hR0dvd hR0disj
  have hgoal : ((2 * (d * p ^ i) + 53 : ℕ) : ℚ) ≤
      ((∑ t ∈ Finset.range (i + 1), p ^ (i - t) * Psi A (d * p ^ t + 1) : ℕ) : ℚ) := by
    unfold w18Deficit at hdef
    linarith
  exact_mod_cast hgoal

/-- β-shape corollary: take `S = suppA∖suppd` (nonempty at call sites by
the supp invariant, wave18_13 A-MSET). The (★)-base hypothesis is the
finite certificate, verified externally (`wave18_04_check.py` PASS). -/
theorem w18_exactSum_of_supp_invariant {A d p i : ℕ}
    (hp : p.Prime) (hpA : ¬ p ∣ A) (hdA : d ∣ A) (hdpos : 0 < d)
    (hdlt : d < 12 * p)
    (hsigma : sigma (d * p ^ i) < 2 * (d * p ^ i) + 53)
    (hbase : ∃ i0 ≤ i, w18Deficit d p i0 ≤
      w18Excess (∏ r ∈ A.primeFactors \ d.primeFactors, r) d p i0) :
    2 * (d * p ^ i) + 53 ≤
      ∑ t ∈ Finset.range (i + 1), p ^ (i - t) * Psi A (d * p ^ t + 1) := by
  apply w18_exactSum_of_supp_shape hp hpA hdA hdpos hdlt _ hsigma hbase
  intro r hr
  rw [Finset.mem_sdiff] at hr
  have hrA := Nat.mem_primeFactors.mp hr.1
  refine ⟨hrA.1, hrA.2.1, fun hrdvd => hr.2 ?_⟩
  exact Nat.mem_primeFactors.mpr ⟨hrA.1, hrdvd, hdpos.ne'⟩

end Erdos470
/- Axiom audit (agent wave18_13/18 axioms_out): standard-3 only. -/
