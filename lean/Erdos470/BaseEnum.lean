import Erdos470.Final
import Erdos470.Base47
import Erdos470.Discharge
import Erdos470.Base47Prime
import Mathlib.Tactic

set_option maxRecDepth 8192

/-! Wave-12 W12-A: H1 `w8BaseEnum` discharge attempt.

Results:
* subsums↔Sumset bridge (`w12_mem_sumset_of_mem_subsums`), connecting the
  `Base47.lean` decide checks (`w702_a_band27_*`, `w702_b_band26`) to `Sumset`.
* Generic batch lemma: for prime `q ∤ M`, `47 < M`,
  `w606B47 (M*q) = w606B47 M ∪ {q*d | d ∈ w606B47 M, q*d ≤ 47}`
  (`w12B47_mul_prime`). For `q > 47` the second part is empty.
* βa pattern determines `B47 M = {1,3,7,11,13,17,21,33,39}` (extra prime
  powers exceed 47); band-27 with `2*27+46 ≤ W0` is then proved for every
  odd prime `q ∤ M`: `q > 47` via `w702_a_band27_gt47`, and
  `q ∈ {5,19,23,29,31,37,41,43,47}` via per-q `decide` on subsums
  (`w12_betaA_band27`, unconditional).
* βb with `q = 29` discharged UNCONDITIONALLY (`w12_betaB29_band`):
  `B47 M = {1,3,9,11,17,19,23,27,33}`, `B47 (M*29)` adds only `29`,
  band-26 from `w702_b_band26`.
* Remaining generic case isolated in ONE named Prop `w12EnumProp`
  (pattern-code determination of `B47 (M*q)` + explicit-finset band check),
  giving `w12_w8BaseEnum_of_enumProp`. Python prototype (persistent
  `wave12_01_enum.py`): with the necessary Ilo/Ihi filter from the capped
  pattern, 1126 pattern-q cases survive admissibility; band-24 failures are
  exactly βa (7 q-cases) and βb q=29 — the two cases discharged above.
-/

namespace Erdos470

open Finset

/-! ## 1. subsums ↔ Sumset bridge -/

theorem w12_sum_toFinset {L : List ℕ} (hnd : L.Nodup) :
    (∑ d ∈ L.toFinset, d) = L.sum := by
  induction L with
  | nil => simp
  | cons d r ih =>
    obtain ⟨hd, hr⟩ := List.nodup_cons.mp hnd
    have hd' : d ∉ r.toFinset := by
      rw [List.mem_toFinset]; exact hd
    rw [List.toFinset_cons, Finset.sum_insert hd', ih hr, List.sum_cons]

theorem w12_mem_sumset_of_mem_subsums : ∀ {L : List ℕ} {x : ℕ}, L.Nodup →
    x ∈ subsums L → x ∈ Sumset L.toFinset := by
  intro L
  induction L with
  | nil =>
    intro x _ hx
    simp [subsums] at hx
    rw [hx]; exact Sumset.zero _
  | cons d r ih =>
    intro x hnd hx
    obtain ⟨hd, hr⟩ := List.nodup_cons.mp hnd
    have hdef : subsums (d :: r) = subsums r ++ (subsums r).map (· + d) := rfl
    rw [hdef] at hx
    rw [List.toFinset_cons]
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Sumset.mono (Finset.subset_insert d _) (ih hr hx)
    · obtain ⟨T, hTsub, hTsum⟩ := ih hr hy
      have hdT : d ∉ T := fun h => hd (List.mem_toFinset.mp (hTsub h))
      refine ⟨insert d T, ?_, ?_⟩
      · intro e he
        rw [Finset.mem_insert] at he ⊢
        rcases he with rfl | he
        · exact Or.inl rfl
        · exact Or.inr (hTsub he)
      · rw [Finset.sum_insert hdT, hTsum, add_comm]

theorem w12_mem_subsums_of_all {L : List ℕ} {K W : ℕ}
    (hall : (List.range (W + 1)).all
      (fun x => decide (K ≤ x ∧ x ≤ W - K) → x ∈ subsums L) = true)
    {x : ℕ} (hx1 : K ≤ x) (hx2 : x ≤ W - K) : x ∈ subsums L := by
  have hlt : x < W + 1 := by omega
  have h := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
  have h' := of_decide_eq_true h
  exact h' (by simp [hx1, hx2])

/-- Band-K + sum bound for `N` whose B47 batch is an explicit list. -/
theorem w12_bandK_of_B47_eq {N : ℕ} {L : List ℕ} {K W : ℕ} (hnd : L.Nodup)
    (hBeq : w606B47 N = L.toFinset) (hsumL : L.sum = W) (hWge : 2 * K + 46 ≤ W)
    (hall : (List.range (W + 1)).all
      (fun x => decide (K ≤ x ∧ x ≤ W - K) → x ∈ subsums L) = true) :
    w8BandK N K ∧ 2 * K + 46 ≤ ∑ d ∈ w606B47 N, d := by
  unfold w8BandK
  rw [hBeq]
  constructor
  · intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [w12_sum_toFinset hnd, hsumL] at hx2
    exact w12_mem_sumset_of_mem_subsums hnd
      (w12_mem_subsums_of_all hall hx1 hx2)
  · rw [w12_sum_toFinset hnd, hsumL]; exact hWge

/-! ## 2. Pattern code and explicit B47 lists -/

/-- Capped pattern code: `min(v_p,c_p)` for
`(p,c) = (3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)`, mixed radix. -/
def w12PatternCode (M : ℕ) : ℕ :=
  min (M.factorization 3) 3 + 4 * min (M.factorization 5) 2 +
    12 * min (M.factorization 7) 1 + 24 * min (M.factorization 11) 1 +
    48 * min (M.factorization 13) 1 + 96 * min (M.factorization 17) 1 +
    192 * min (M.factorization 19) 1 + 384 * min (M.factorization 23) 1

theorem w12PatternCode_lt (M : ℕ) : w12PatternCode M < 768 := by
  unfold w12PatternCode
  have a1 := Nat.min_le_right (M.factorization 3) 3
  have a2 := Nat.min_le_right (M.factorization 5) 2
  have a3 := Nat.min_le_right (M.factorization 7) 1
  have a4 := Nat.min_le_right (M.factorization 11) 1
  have a5 := Nat.min_le_right (M.factorization 13) 1
  have a6 := Nat.min_le_right (M.factorization 17) 1
  have a7 := Nat.min_le_right (M.factorization 19) 1
  have a8 := Nat.min_le_right (M.factorization 23) 1
  omega

def w12DivsAux : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: r => (w12DivsAux r).flatMap (fun d => (List.range (e + 1)).map (fun k => d * p ^ k))

/-- Divisors `≤ 47` of the canonical pattern number with code `code`. -/
def w12PatternDivisors (code : ℕ) : List ℕ :=
  (w12DivsAux [(3, code % 4), (5, (code / 4) % 3), (7, (code / 12) % 2),
    (11, (code / 24) % 2), (13, (code / 48) % 2), (17, (code / 96) % 2),
    (19, (code / 192) % 2), (23, (code / 384) % 2)]).filter (· ≤ 47)

/-- Explicit `B47 (M*q)` finset predicted by the capped pattern code of `M`. -/
def w12ExplicitB47 (code q : ℕ) : Finset ℕ :=
  (w12PatternDivisors code ++ ((w12PatternDivisors code).map (q * ·)).filter (· ≤ 47)).toFinset

theorem w12_betaA_code {M : ℕ} (hA : w8BetaA M) : w12PatternCode M = 181 := by
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hA
  unfold w12PatternCode
  rw [h3, h5, h7, h11, h13, h17, h19, h23]

theorem w12_betaB_code {M : ℕ} (hB : w8BetaB M) : w12PatternCode M = 699 := by
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hB
  unfold w12PatternCode
  rw [h3, h5, h7, h11, h13, h17, h19, h23]

theorem w12_explicit_betaA : w12ExplicitB47 181 53 = {1, 3, 7, 11, 13, 17, 21, 33, 39} := by
  decide

theorem w12_explicit_betaB29 :
    w12ExplicitB47 699 29 = {1, 3, 9, 11, 17, 19, 23, 27, 29, 33} := by
  decide

/-! ## 3. Generic batch lemma for `B47 (M*q)` -/

theorem w12B47_mul_prime {M q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M) (hM : 47 < M) :
    w606B47 (M * q) = w606B47 M ∪ ((w606B47 M).image (q * ·)).filter (· ≤ 47) := by
  have hMq : 47 < M * q := by
    have h1 : M ≤ M * q := Nat.le_mul_of_pos_right M hq.pos
    omega
  ext d
  simp only [w606B47, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
    Nat.mem_properDivisors]
  constructor
  · rintro ⟨⟨hdvd, _hdlt⟩, hd47⟩
    by_cases hqd : q ∣ d
    · obtain ⟨e, rfl⟩ := hqd
      right
      have heM : e ∣ M := by
        have h1 : q * e ∣ q * M := by
          rw [mul_comm M q] at hdvd; exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h1
      have hepos : 0 < e := by
        by_contra he0
        push_neg at he0
        have hez : e = 0 := by omega
        subst hez
        simp at hdvd
        omega
      have hele : e ≤ q * e := Nat.le_mul_of_pos_left e hq.pos
      exact ⟨⟨e, ⟨⟨heM, by omega⟩, by omega⟩, rfl⟩, by omega⟩
    · left
      have hcop : Nat.Coprime d q :=
        Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr hqd)
      have hdM : d ∣ M := hcop.dvd_of_dvd_mul_right hdvd
      exact ⟨⟨hdM, by omega⟩, hd47⟩
  · rintro (⟨⟨hdM, hdlt⟩, hd47⟩ | ⟨⟨e, ⟨⟨heM, _helt⟩, _he47⟩, rfl⟩, hle⟩)
    · refine ⟨⟨?_, ?_⟩, hd47⟩
      · exact dvd_trans hdM (Dvd.intro q rfl)
      · have h1 : M ≤ M * q := Nat.le_mul_of_pos_right M hq.pos
        omega
    · refine ⟨⟨?_, ?_⟩, hle⟩
      · rw [mul_comm M q]
        exact Nat.mul_dvd_mul_left q heM
      · omega

/-! ## 4. Factorization helpers -/

theorem w12_fac_eq_zero_of_not_prime {n p : ℕ} (hp : ¬ p.Prime) :
    n.factorization p = 0 := by
  by_contra h
  have hmem : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr h
  exact hp (Nat.mem_primeFactors.mp hmem).1

theorem w12_fac_eq_zero_of_not_dvd {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : ¬ p ∣ n) : n.factorization p = 0 := by
  by_contra h
  exact hd ((Nat.Prime.dvd_iff_one_le_factorization hp hn).mpr (Nat.pos_of_ne_zero h))

/-- Odd `M` with all prime factors `≤ 23`: factorization vanishes outside the
8 primes `(3,5,7,11,13,17,19,23)`. -/
theorem w12_fac_eq_zero_outside {M p : ℕ} (hpmax : w606PmaxLE23 M) (hodd : Odd M)
    (hp : p.Prime) (hnot : p ∉ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ)) :
    M.factorization p = 0 := by
  by_contra h
  have hdvd : p ∣ M := Nat.dvd_of_factorization_pos h
  have hle : p ≤ 23 := hpmax p hp hdvd
  have h2 : 2 ≤ p := hp.two_le
  have hne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨j, hj⟩ := hdvd
    omega
  interval_cases p <;>
    first
      | exact hne2 rfl
      | exact absurd hp (by decide)
      | simp at hnot

theorem w12_eq_of_prime_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q) : p = q := by
  rcases (Nat.dvd_prime hq).mp h with h1 | h1
  · exact absurd h1 hp.ne_one
  · exact h1

theorem w12_prime_dvd_51051 {p : ℕ} (hp : p.Prime) (hd : p ∣ 51051) :
    p ∈ ([3, 7, 11, 13, 17] : List ℕ) := by
  have h51051 : (51051 : ℕ) = 3 * 7 * 11 * 13 * 17 := by norm_num
  rw [h51051] at hd
  rcases (hp.dvd_mul.mp hd) with h | h
  · rcases (hp.dvd_mul.mp h) with h | h
    · rcases (hp.dvd_mul.mp h) with h | h
      · rcases (hp.dvd_mul.mp h) with h | h
        · have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h; simp [hpq]
        · have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h; simp [hpq]
      · have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h; simp [hpq]
    · have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h; simp [hpq]
  · have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h; simp [hpq]

theorem w12_fac51051_le_one {p : ℕ} (hp : p.Prime) :
    (51051 : ℕ).factorization p ≤ 1 := by
  by_contra h
  push_neg at h
  have hdvd2 : p ^ 2 ∣ 51051 :=
    (hp.pow_dvd_iff_le_factorization (by norm_num)).mpr h
  have hdvd1 : p ∣ 51051 := dvd_trans (dvd_pow_self p (by norm_num)) hdvd2
  have hmem := w12_prime_dvd_51051 hp hdvd1
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num at hdvd2

theorem w12_fac51051_ge_one {p : ℕ} (hp : p.Prime)
    (hmem : p ∈ ([3, 7, 11, 13, 17] : List ℕ)) :
    1 ≤ (51051 : ℕ).factorization p := by
  have hdvd : p ∣ 51051 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
  exact (Nat.Prime.dvd_iff_one_le_factorization hp (by norm_num)).mp hdvd

theorem w12_prime_dvd_canonB {p : ℕ} (hp : p.Prime) (hd : p ∣ 2206413) :
    p ∈ ([3, 11, 17, 19, 23] : List ℕ) := by
  have hc : (2206413 : ℕ) = 3 ^ 3 * 11 * 17 * 19 * 23 := by norm_num
  rw [hc] at hd
  rcases (hp.dvd_mul.mp hd) with h | h
  · rcases (hp.dvd_mul.mp h) with h | h
    · rcases (hp.dvd_mul.mp h) with h | h
      · rcases (hp.dvd_mul.mp h) with h | h
        · have h3 : p ∣ 3 := hp.dvd_of_dvd_pow h
          have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h3; simp [hpq]
        · have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h; simp [hpq]
      · have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h; simp [hpq]
    · have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h; simp [hpq]
  · have hpq := w12_eq_of_prime_dvd_prime hp (by norm_num) h; simp [hpq]

/-! ## 5. βa: `B47 M` explicit, then band-27 for every odd prime `q ∤ M` -/

theorem w12_betaA_51051_dvd {M : ℕ} (hA : w8BetaA M) (hM0 : 0 < M) : 51051 ∣ M := by
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hA
  have e3 : M.factorization 3 = 1 := by omega
  have g7 : 1 ≤ M.factorization 7 := by omega
  have g11 : 1 ≤ M.factorization 11 := by omega
  have g13 : 1 ≤ M.factorization 13 := by omega
  have g17 : 1 ≤ M.factorization 17 := by omega
  have hMne : M ≠ 0 := by omega
  apply (Nat.factorization_le_iff_dvd (by norm_num) hMne).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpm : p ∈ ([3, 7, 11, 13, 17] : List ℕ)
    · have hle := w12_fac51051_le_one hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · rw [e3]; exact hle
      · omega
      · omega
      · omega
      · omega
    · have hz : (51051 : ℕ).factorization p = 0 := by
        apply w12_fac_eq_zero_of_not_dvd hp (by norm_num)
        intro hd
        exact hpm (w12_prime_dvd_51051 hp hd)
      rw [hz]; exact Nat.zero_le _
  · rw [w12_fac_eq_zero_of_not_prime hp]; exact Nat.zero_le _

theorem w12_betaA_B47 {M : ℕ} (hA : w8BetaA M) (hpmax : w606PmaxLE23 M)
    (hodd : Odd M) (hM0 : 0 < M) :
    w606B47 M = {1, 3, 7, 11, 13, 17, 21, 33, 39} := by
  have hAc := hA
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hA
  have e3 : M.factorization 3 = 1 := by omega
  have e5 : M.factorization 5 = 0 := by omega
  have g7 : 1 ≤ M.factorization 7 := by omega
  have g11 : 1 ≤ M.factorization 11 := by omega
  have g13 : 1 ≤ M.factorization 13 := by omega
  have g17 : 1 ≤ M.factorization 17 := by omega
  have e19 : M.factorization 19 = 0 := by omega
  have e23 : M.factorization 23 = 0 := by omega
  have hMne : M ≠ 0 := by omega
  have hdvd51051 : 51051 ∣ M := w12_betaA_51051_dvd hAc hM0
  have hM47 : 47 < M := by
    have h1 : 51051 ≤ M := Nat.le_of_dvd hM0 hdvd51051
    omega
  have hd3 : (3 : ℕ) ∣ M := by
    have h1 : (3 : ℕ) ^ 1 ∣ M :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd7 : (7 : ℕ) ∣ M := by
    have h1 : (7 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (7 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd11 : (11 : ℕ) ∣ M := by
    have h1 : (11 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (11 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd13 : (13 : ℕ) ∣ M := by
    have h1 : (13 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (13 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd17 : (17 : ℕ) ∣ M := by
    have h1 : (17 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (17 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd21 : (21 : ℕ) ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd3 hd7
  have hd33 : (33 : ℕ) ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd3 hd11
  have hd39 : (39 : ℕ) ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd3 hd13
  ext d
  simp only [w606B47, Nat.mem_properDivisors, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hdvd, _hdlt⟩, hd47⟩
    have hdpos : 0 < d := by
      by_contra hc
      push_neg at hc
      have hz : d = 0 := by omega
      subst hz
      simp only [zero_dvd_iff] at hdvd
      omega
    have hdne : d ≠ 0 := by omega
    have hd51 : d ∣ 51051 := by
      apply (Nat.factorization_le_iff_dvd hdne (by norm_num)).mp
      intro p
      by_cases hp : p.Prime
      · have hdp : d.factorization p ≤ M.factorization p :=
          (Nat.factorization_le_iff_dvd hdne hMne).mpr hdvd p
        by_cases hpm : p ∈ ([3, 7, 11, 13, 17] : List ℕ)
        · have hge := w12_fac51051_ge_one hp hpm
          by_cases hp3 : p = 3
          · subst hp3; rw [e3] at hdp; omega
          · have hle1 : d.factorization p ≤ 1 := by
              by_contra hc
              push_neg at hc
              have hd2 : p ^ 2 ∣ d := (hp.pow_dvd_iff_le_factorization hdne).mpr hc
              have hpd : p ^ 2 ≤ d := Nat.le_of_dvd hdpos hd2
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpm
              rcases hpm with rfl | rfl | rfl | rfl | rfl
              · exact absurd rfl hp3
              · norm_num at hpd; omega
              · norm_num at hpd; omega
              · norm_num at hpd; omega
              · norm_num at hpd; omega
            omega
        · by_cases hpm2 : p ∈ ([5, 19, 23] : List ℕ)
          · have h0 : d.factorization p = 0 := by
              apply w12_fac_eq_zero_of_not_dvd hp hdne
              intro hpd
              have hMd : p ∣ M := dvd_trans hpd hdvd
              have h1le : 1 ≤ M.factorization p :=
                (Nat.Prime.dvd_iff_one_le_factorization hp hMne).mp hMd
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpm2
              rcases hpm2 with rfl | rfl | rfl
              · omega
              · omega
              · omega
            rw [h0]; exact Nat.zero_le _
          · have hnot8 : p ∉ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by
              simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
              exact ⟨fun h => hpm (by simp [h]), fun h => hpm2 (by simp [h]),
                fun h => hpm (by simp [h]), fun h => hpm (by simp [h]),
                fun h => hpm (by simp [h]), fun h => hpm (by simp [h]),
                fun h => hpm2 (by simp [h]), fun h => hpm2 (by simp [h])⟩
            have hzM : M.factorization p = 0 :=
              w12_fac_eq_zero_outside hpmax hodd hp hnot8
            have h0 : d.factorization p = 0 := by omega
            rw [h0]; exact Nat.zero_le _
      · rw [w12_fac_eq_zero_of_not_prime hp]; exact Nat.zero_le _
    interval_cases d <;> first
      | exact absurd hd51 (by decide)
      | norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨one_dvd M, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd3, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd7, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd11, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd13, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd17, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd21, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd33, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd39, by omega⟩, by norm_num⟩

/-- βa band-27, all odd prime `q`. -/
theorem w12_betaA_band27 {M q : ℕ} (hA : w8BetaA M) (hpmax : w606PmaxLE23 M)
    (hodd : Odd M) (hM0 : 0 < M) (hq : q.Prime) (hqn : ¬ q ∣ M) (hqodd : Odd q) :
    w8BandK (M * q) 27 ∧ 2 * 27 + 46 ≤ ∑ d ∈ w606B47 (M * q), d := by
  have hAc := hA
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hA
  have e3 : M.factorization 3 = 1 := by omega
  have g7 : 1 ≤ M.factorization 7 := by omega
  have g11 : 1 ≤ M.factorization 11 := by omega
  have g13 : 1 ≤ M.factorization 13 := by omega
  have g17 : 1 ≤ M.factorization 17 := by omega
  have hMne : M ≠ 0 := by omega
  have hdvd51051 : 51051 ∣ M := w12_betaA_51051_dvd hAc hM0
  have hM47 : 47 < M := by
    have h1 : 51051 ≤ M := Nat.le_of_dvd hM0 hdvd51051
    omega
  have hd3 : (3 : ℕ) ∣ M := by
    have h1 : (3 : ℕ) ^ 1 ∣ M :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd7 : (7 : ℕ) ∣ M := by
    have h1 : (7 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (7 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd11 : (11 : ℕ) ∣ M := by
    have h1 : (11 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (11 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd13 : (13 : ℕ) ∣ M := by
    have h1 : (13 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (13 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd17 : (17 : ℕ) ∣ M := by
    have h1 : (17 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (17 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hB47 : w606B47 M = {1, 3, 7, 11, 13, 17, 21, 33, 39} :=
    w12_betaA_B47 hAc hpmax hodd hM0
  by_cases hq47 : 47 < q
  · have hBeq : w606B47 (M * q) = [1, 3, 7, 11, 13, 17, 21, 33, 39].toFinset := by
      rw [w12B47_mul_prime hq hqn hM47, hB47]
      have hempty : (({1, 3, 7, 11, 13, 17, 21, 33, 39} : Finset ℕ).image
          (q * ·)).filter (· ≤ 47) = ∅ := by
        apply Finset.filter_false_of_mem
        intro d hd
        rw [Finset.mem_image] at hd
        obtain ⟨e, he, rfl⟩ := hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rw [hempty, Finset.union_empty]
      decide
    exact w12_bandK_of_B47_eq (by decide) hBeq (by norm_num) (by norm_num)
      w702_a_band27_gt47
  · have hqLE : q ≤ 47 := by omega
    have hqmem : q ∈ ([5, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by
      have h2 : 2 ≤ q := hq.two_le
      interval_cases q <;> first
        | exact absurd hq (by decide)
        | exact absurd hqodd (by decide)
        | exact absurd hd3 hqn
        | exact absurd hd7 hqn
        | exact absurd hd11 hqn
        | exact absurd hd13 hqn
        | exact absurd hd17 hqn
        | decide
    have hgen : ∀ qq : ℕ, qq.Prime → ¬ qq ∣ M →
        w606B47 (M * qq) = w606B47 M ∪ ((w606B47 M).image (qq * ·)).filter (· ≤ 47) :=
      fun qq hqq hqqn => w12B47_mul_prime hqq hqqn hM47
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBeq : w606B47 (M * 5) =
          [1, 3, 5, 7, 11, 13, 15, 17, 21, 33, 35, 39].toFinset := by
        rw [hgen 5 (by norm_num) (by intro h; exact hqn h), hB47]; decide
      exact w12_bandK_of_B47_eq (W := 200) (by decide) hBeq (by norm_num) (by norm_num) (by decide)
    · have hBeq : w606B47 (M * 19) =
          [1, 3, 7, 11, 13, 17, 19, 21, 33, 39].toFinset := by
        rw [hgen 19 (by norm_num) (by intro h; exact hqn h), hB47]; decide
      exact w12_bandK_of_B47_eq (W := 164) (by decide) hBeq (by norm_num) (by norm_num) (by decide)
    · have hBeq : w606B47 (M * 23) =
          [1, 3, 7, 11, 13, 17, 21, 23, 33, 39].toFinset := by
        rw [hgen 23 (by norm_num) (by intro h; exact hqn h), hB47]; decide
      exact w12_bandK_of_B47_eq (W := 168) (by decide) hBeq (by norm_num) (by norm_num) (by decide)
    · have hBeq : w606B47 (M * 29) =
          [1, 3, 7, 11, 13, 17, 21, 29, 33, 39].toFinset := by
        rw [hgen 29 (by norm_num) (by intro h; exact hqn h), hB47]; decide
      exact w12_bandK_of_B47_eq (W := 174) (by decide) hBeq (by norm_num) (by norm_num) (by decide)
    · have hBeq : w606B47 (M * 31) =
          [1, 3, 7, 11, 13, 17, 21, 31, 33, 39].toFinset := by
        rw [hgen 31 (by norm_num) (by intro h; exact hqn h), hB47]; decide
      exact w12_bandK_of_B47_eq (W := 176) (by decide) hBeq (by norm_num) (by norm_num) (by decide)
    · have hBeq : w606B47 (M * 37) =
          [1, 3, 7, 11, 13, 17, 21, 33, 37, 39].toFinset := by
        rw [hgen 37 (by norm_num) (by intro h; exact hqn h), hB47]; decide
      exact w12_bandK_of_B47_eq (W := 182) (by decide) hBeq (by norm_num) (by norm_num) (by decide)
    · have hBeq : w606B47 (M * 41) =
          [1, 3, 7, 11, 13, 17, 21, 33, 39, 41].toFinset := by
        rw [hgen 41 (by norm_num) (by intro h; exact hqn h), hB47]; decide
      exact w12_bandK_of_B47_eq (W := 186) (by decide) hBeq (by norm_num) (by norm_num) (by decide)
    · have hBeq : w606B47 (M * 43) =
          [1, 3, 7, 11, 13, 17, 21, 33, 39, 43].toFinset := by
        rw [hgen 43 (by norm_num) (by intro h; exact hqn h), hB47]; decide
      exact w12_bandK_of_B47_eq (W := 188) (by decide) hBeq (by norm_num) (by norm_num) (by decide)
    · have hBeq : w606B47 (M * 47) =
          [1, 3, 7, 11, 13, 17, 21, 33, 39, 47].toFinset := by
        rw [hgen 47 (by norm_num) (by intro h; exact hqn h), hB47]; decide
      exact w12_bandK_of_B47_eq (W := 192) (by decide) hBeq (by norm_num) (by norm_num) (by decide)

/-! ## 6. βb: `B47 M` explicit and band-26 at `q = 29` -/

theorem w12_betaB_canon_dvd {M : ℕ} (hB : w8BetaB M) (hM0 : 0 < M) :
    2206413 ∣ M := by
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hB
  have g3 : 3 ≤ M.factorization 3 := by omega
  have g11 : 1 ≤ M.factorization 11 := by omega
  have g17 : 1 ≤ M.factorization 17 := by omega
  have g19 : 1 ≤ M.factorization 19 := by omega
  have g23 : 1 ≤ M.factorization 23 := by omega
  have hMne : M ≠ 0 := by omega
  apply (Nat.factorization_le_iff_dvd (by norm_num) hMne).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hp3 : p = 3
    · subst hp3
      have hle3 : (2206413 : ℕ).factorization 3 ≤ 3 := by
        by_contra hc
        push_neg at hc
        have hd4 : (3 : ℕ) ^ 4 ∣ 2206413 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mpr hc
        norm_num at hd4
      omega
    · by_cases hpm : p ∈ ([11, 17, 19, 23] : List ℕ)
      · have hle1 : (2206413 : ℕ).factorization p ≤ 1 := by
          by_contra hc
          push_neg at hc
          have hd2 : p ^ 2 ∣ 2206413 :=
            (hp.pow_dvd_iff_le_factorization (by norm_num)).mpr hc
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpm
          rcases hpm with rfl | rfl | rfl | rfl <;> norm_num at hd2
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpm
        rcases hpm with rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
      · have hz : (2206413 : ℕ).factorization p = 0 := by
          apply w12_fac_eq_zero_of_not_dvd hp (by norm_num)
          intro hd
          have hmem := w12_prime_dvd_canonB hp hd
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem hpm
          rcases hmem with rfl | h | h | h | h
          · exact hp3 rfl
          · exact hpm (Or.inl h)
          · exact hpm (Or.inr (Or.inl h))
          · exact hpm (Or.inr (Or.inr (Or.inl h)))
          · exact hpm (Or.inr (Or.inr (Or.inr h)))
        rw [hz]; exact Nat.zero_le _
  · rw [w12_fac_eq_zero_of_not_prime hp]; exact Nat.zero_le _

theorem w12_betaB_B47 {M : ℕ} (hB : w8BetaB M) (hpmax : w606PmaxLE23 M)
    (hodd : Odd M) (hM0 : 0 < M) :
    w606B47 M = {1, 3, 9, 11, 17, 19, 23, 27, 33} := by
  have hBc := hB
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hB
  have g3 : 3 ≤ M.factorization 3 := by omega
  have e5 : M.factorization 5 = 0 := by omega
  have e7 : M.factorization 7 = 0 := by omega
  have g11 : 1 ≤ M.factorization 11 := by omega
  have e13 : M.factorization 13 = 0 := by omega
  have g17 : 1 ≤ M.factorization 17 := by omega
  have g19 : 1 ≤ M.factorization 19 := by omega
  have g23 : 1 ≤ M.factorization 23 := by omega
  have hMne : M ≠ 0 := by omega
  have hcandvd : 2206413 ∣ M := w12_betaB_canon_dvd hBc hM0
  have hM47 : 47 < M := by
    have h1 : 2206413 ≤ M := Nat.le_of_dvd hM0 hcandvd
    omega
  have hd3 : (3 : ℕ) ∣ M := by
    have h1 : (3 : ℕ) ^ 1 ∣ M :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd9 : (9 : ℕ) ∣ M := by
    have h3' : (3 : ℕ) ^ 2 ∣ M :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h3'
  have hd27 : (27 : ℕ) ∣ M := by
    have h3' : (3 : ℕ) ^ 3 ∣ M :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h3'
  have hd11 : (11 : ℕ) ∣ M := by
    have h1 : (11 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (11 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd17 : (17 : ℕ) ∣ M := by
    have h1 : (17 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (17 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd19 : (19 : ℕ) ∣ M := by
    have h1 : (19 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (19 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd23 : (23 : ℕ) ∣ M := by
    have h1 : (23 : ℕ) ^ 1 ∣ M :=
      ((by norm_num : (23 : ℕ).Prime).pow_dvd_iff_le_factorization hMne).mpr (by omega)
    simpa using h1
  have hd33 : (33 : ℕ) ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd3 hd11
  ext d
  simp only [w606B47, Nat.mem_properDivisors, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hdvd, _hdlt⟩, hd47⟩
    have hdpos : 0 < d := by
      by_contra hc
      push_neg at hc
      have hz : d = 0 := by omega
      subst hz
      simp only [zero_dvd_iff] at hdvd
      omega
    have hdne : d ≠ 0 := by omega
    have hdcanon : d ∣ 2206413 := by
      apply (Nat.factorization_le_iff_dvd hdne (by norm_num)).mp
      intro p
      by_cases hp : p.Prime
      · have hdp : d.factorization p ≤ M.factorization p :=
          (Nat.factorization_le_iff_dvd hdne hMne).mpr hdvd p
        by_cases hp3 : p = 3
        · subst hp3
          have hle3 : d.factorization 3 ≤ 3 := by
            by_contra hc
            push_neg at hc
            have hd4 : (3 : ℕ) ^ 4 ∣ d :=
              (Nat.prime_three.pow_dvd_iff_le_factorization hdne).mpr hc
            have h81 : (81 : ℕ) ≤ d := Nat.le_of_dvd hdpos hd4
            omega
          have hge3 : 3 ≤ (2206413 : ℕ).factorization 3 :=
            (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp (by decide)
          omega
        · by_cases hpm : p ∈ ([11, 17, 19, 23] : List ℕ)
          · have hle1 : d.factorization p ≤ 1 := by
              by_contra hc
              push_neg at hc
              have hd2 : p ^ 2 ∣ d := (hp.pow_dvd_iff_le_factorization hdne).mpr hc
              have hpd : p ^ 2 ≤ d := Nat.le_of_dvd hdpos hd2
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpm
              rcases hpm with rfl | rfl | rfl | rfl <;> norm_num at hpd <;> omega
            have hge1 : 1 ≤ (2206413 : ℕ).factorization p := by
              apply (Nat.Prime.dvd_iff_one_le_factorization hp (by norm_num)).mp
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpm
              rcases hpm with rfl | rfl | rfl | rfl <;> decide
            omega
          · by_cases hpm2 : p ∈ ([5, 7, 13] : List ℕ)
            · have h0 : d.factorization p = 0 := by
                apply w12_fac_eq_zero_of_not_dvd hp hdne
                intro hpd
                have hMd : p ∣ M := dvd_trans hpd hdvd
                have h1le : 1 ≤ M.factorization p :=
                  (Nat.Prime.dvd_iff_one_le_factorization hp hMne).mp hMd
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpm2
                rcases hpm2 with rfl | rfl | rfl
                · omega
                · omega
                · omega
              rw [h0]; exact Nat.zero_le _
            · have hnot8 : p ∉ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by
                simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
                refine ⟨fun h => by simp [h] at hp3, fun h => hpm2 (by simp [h]),
                  fun h => hpm2 (by simp [h]), fun h => hpm (by simp [h]),
                  fun h => hpm2 (by simp [h]), fun h => hpm (by simp [h]),
                  fun h => hpm (by simp [h]), fun h => hpm (by simp [h])⟩
              have hzM : M.factorization p = 0 :=
                w12_fac_eq_zero_outside hpmax hodd hp hnot8
              have h0 : d.factorization p = 0 := by omega
              rw [h0]; exact Nat.zero_le _
      · rw [w12_fac_eq_zero_of_not_prime hp]; exact Nat.zero_le _
    interval_cases d <;> first
      | exact absurd hdcanon (by decide)
      | norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨one_dvd M, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd3, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd9, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd11, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd17, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd19, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd23, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd27, by omega⟩, by norm_num⟩
    · exact ⟨⟨hd33, by omega⟩, by norm_num⟩

theorem w12_betaB29_band {M : ℕ} (hB : w8BetaB M) (hpmax : w606PmaxLE23 M)
    (hodd : Odd M) (hM0 : 0 < M) :
    w8BandK (M * 29) 26 ∧ 2 * 26 + 46 ≤ ∑ d ∈ w606B47 (M * 29), d := by
  have hcandvd : 2206413 ∣ M := w12_betaB_canon_dvd hB hM0
  have hM47 : 47 < M := by
    have h1 : 2206413 ≤ M := Nat.le_of_dvd hM0 hcandvd
    omega
  have hqn29 : ¬ (29 : ℕ) ∣ M := by
    intro h29
    have hz : M.factorization 29 = 0 :=
      w12_fac_eq_zero_outside hpmax hodd (by norm_num) (by decide)
    have h1le : 1 ≤ M.factorization 29 :=
      (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) (by omega)).mp h29
    omega
  have hBeq : w606B47 (M * 29) =
      [1, 3, 9, 11, 17, 19, 23, 27, 29, 33].toFinset := by
    rw [w12B47_mul_prime (by norm_num) hqn29 hM47, w12_betaB_B47 hB hpmax hodd hM0]
    decide
  exact w12_bandK_of_B47_eq (by decide) hBeq (by norm_num) (by norm_num)
    w702_b_band26

/-! ## 7. The one remaining named Prop for the generic case, and assembly -/

/-- **Isolated residual (generic patterns only).** For admissible `pmax ≤ 23`
pairs that are neither βa nor (βb with `q = 29`): the batch `B47 (M*q)` is
the explicit finset predicted by the capped pattern code, and that explicit
finset has the band-24 property with `2*24+46 ≤ W0` and `24 ≤ M*q`.
Discharging this is the finite classification of wave7_02 §5: the necessary
Ilo/Ihi filter from admissibility leaves 1126 pattern-q cases (Python
prototype in persistent scratch `wave12_01_enum.py`), of which band-24
failures are exactly the βa/βb cases excluded here (proved above). -/
def w12EnumProp : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → ¬ w8BetaA M → ¬ (w8BetaB M ∧ q = 29) →
    w606B47 (M * q) = w12ExplicitB47 (w12PatternCode M) q ∧
    Set.Icc 24 ((∑ d ∈ w12ExplicitB47 (w12PatternCode M) q, d) - 24) ⊆
      Sumset (w12ExplicitB47 (w12PatternCode M) q) ∧
    2 * 24 + 46 ≤ ∑ d ∈ w12ExplicitB47 (w12PatternCode M) q, d ∧ 24 ≤ M * q

/-- βa `q`-bound integration: from `I M ≤ I_hi(βa) = 17017/8640` and
admissibility, `q ≤ 64` by `Base47Prime.w807_q_le_64`. -/
theorem w12_betaA_q_le_64 {M q : ℕ} (hadm : w606Adm M q)
    (hI : I M ≤ 17017 / 8640) : q ≤ 64 := by
  obtain ⟨-, -, -, -, -, -, hlo, -⟩ := hadm
  exact w807_q_le_64 (lt_of_lt_of_le hlo hI)

/-- **H1 assembly**: `w8BaseEnum` from the single named residual
`w12EnumProp`. The βa and βb/q=29 disjuncts are discharged unconditionally
above (`w12_betaA_band27`, `w12_betaB29_band`). -/
theorem w12_w8BaseEnum_of_enumProp (h : w12EnumProp) : w8BaseEnum := by
  intro M q hadm hpmax
  have hq : q.Prime := hadm.1
  have hqn : ¬ q ∣ M := hadm.2.1
  have hqodd : Odd q := hadm.2.2.1
  have hM0 : 0 < M := hadm.2.2.2.1
  have hModd : Odd M := hadm.2.2.2.2.1
  by_cases hA : w8BetaA M
  · right; left
    obtain ⟨hband, hsum⟩ := w12_betaA_band27 hA hpmax hModd hM0 hq hqn hqodd
    exact ⟨hA, hband, hsum⟩
  · by_cases hB29 : w8BetaB M ∧ q = 29
    · right; right
      obtain ⟨hB, rfl⟩ := hB29
      obtain ⟨hband, hsum⟩ := w12_betaB29_band hB hpmax hModd hM0
      exact ⟨hB, rfl, hband, hsum⟩
    · left
      obtain ⟨hBeq, hband, hsum, h24⟩ := h M q hadm hpmax hA hB29
      refine ⟨?_, ?_, h24⟩
      · unfold w8BandK
        rw [hBeq]
        exact hband
      · rw [hBeq]
        exact hsum

end Erdos470
