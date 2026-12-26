import Erdos470.Final
import Erdos470.Base47Prime
import Erdos470.Rmax71
import Erdos470.Cap276
import Erdos470.Rmid
import Mathlib.Tactic

/-! Wave12-02 (W12-B, core-divisor route): H2 `w8FitExc` discharge assembly.

NOTE: a parallel W12-B session is working the same target under the filename
`wave12_02_fitexc.lean` (capped-enumeration route). This file is the
independent core-divisor route, kept under the `_core` name to avoid collision.

Route (wave8#07 components, integrated):
* βa/βb patterns force cores `51051 = 3·7·11·13·17 ∣ M` resp.
  `2206413 = 3³·11·17·19·23 ∣ M` (exponents from the `min(v_p,c_p)` facts).
* `D ≤ 276`, `D ∣ M`, `D < q` slice (the Cap276 range): `slack_{Mq}(D) = slack_M(D)`
  (transfer, `slack_mul_prime` + `D/q = 0`), and `Ψ'_M(D) ≥ 2D+53` (βa) resp.
  `2D+51` (βb) by the forced core divisors ≤ D plus D's own divisors outside
  the core list — finite `decide` over `List.range 277`. Hence `slack ≥ 77/75`.
  (The unrestricted `w7DFS` at target 53 fails at D=49, probed wave12_02:
  pattern restriction is essential; the core-divisor bound supplies it.)
* Remaining cases (`276 < D ∨ q ≤ D`) plus the σ-excess clauses are isolated
  as the single named residual `w12StepCostFit` (wave8#07 step-cost
  thr53/51 + μ₀=41/20, Δ-split 2202/2122 in `Base47Prime`, Padé endpoints in
  `Rmax71`/`Base47Prime` cited in the report; the `I(M) ≤ I_hi` bridge for
  `w807_q_le_64/29` is part of that residual math and is not needed here).
* `w12_w8FitExc_of_stepCost : w12StepCostFit → w8FitExc` then assembles. -/

namespace Erdos470

open Finset

set_option maxRecDepth 100000

/-! ## Forced core divisors (βa / βb cores ≤ 276) -/

/-- Divisors of the βa core `51051 = 3·7·11·13·17` that are `≤ 276`. -/
def w12ForcedA : List ℕ :=
  [1, 3, 7, 11, 13, 17, 21, 33, 39, 51, 77, 91, 119, 143, 187, 221, 231, 273]

/-- Divisors of the βb core `2206413 = 3³·11·17·19·23` that are `≤ 276`. -/
def w12ForcedB : List ℕ :=
  [1, 3, 9, 11, 17, 19, 23, 27, 33, 51, 57, 69, 99, 153, 171, 187, 207, 209, 253]

theorem w12ForcedA_dvd_core : ∀ e ∈ w12ForcedA, e ∣ (51051 : ℕ) := by decide

theorem w12ForcedB_dvd_core : ∀ e ∈ w12ForcedB, e ∣ (2206413 : ℕ) := by decide

theorem w12ForcedA_nodup : w12ForcedA.Nodup := by decide

theorem w12ForcedB_nodup : w12ForcedB.Nodup := by decide

/-! ## Cores divide M -/

theorem w12_coreA_dvd {M : ℕ} (hM : M ≠ 0) (hβ : w8BetaA M) : 51051 ∣ M := by
  unfold w8BetaA at hβ
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hβ
  have hdvd : ∀ {p : ℕ} (hp : p.Prime) (k : ℕ), k ≤ M.factorization p → p ^ k ∣ M :=
    fun hp k hk => (hp.pow_dvd_iff_le_factorization hM).mpr hk
  have h3' : (3 : ℕ) ∣ M := by simpa using hdvd (by norm_num) 1 (by omega)
  have h7' : (7 : ℕ) ∣ M := by simpa using hdvd (by norm_num) 1 (by omega)
  have h11' : (11 : ℕ) ∣ M := by simpa using hdvd (by norm_num) 1 (by omega)
  have h13' : (13 : ℕ) ∣ M := by simpa using hdvd (by norm_num) 1 (by omega)
  have h17' : (17 : ℕ) ∣ M := by simpa using hdvd (by norm_num) 1 (by omega)
  have h37 : 3 * 7 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3' h7'
  have h3711 : 3 * 7 * 11 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h37 h11'
  have h371113 : 3 * 7 * 11 * 13 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3711 h13'
  have hfull : 3 * 7 * 11 * 13 * 17 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h371113 h17'
  norm_num at hfull ⊢
  exact hfull

theorem w12_coreB_dvd {M : ℕ} (hM : M ≠ 0) (hβ : w8BetaB M) : 2206413 ∣ M := by
  unfold w8BetaB at hβ
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hβ
  have hdvd : ∀ {p : ℕ} (hp : p.Prime) (k : ℕ), k ≤ M.factorization p → p ^ k ∣ M :=
    fun hp k hk => (hp.pow_dvd_iff_le_factorization hM).mpr hk
  have h27 : (27 : ℕ) ∣ M := by
    have h := hdvd (p := 3) (by norm_num) 3 (by omega)
    norm_num at h
    exact h
  have h11' : (11 : ℕ) ∣ M := by simpa using hdvd (by norm_num) 1 (by omega)
  have h17' : (17 : ℕ) ∣ M := by simpa using hdvd (by norm_num) 1 (by omega)
  have h19' : (19 : ℕ) ∣ M := by simpa using hdvd (by norm_num) 1 (by omega)
  have h23' : (23 : ℕ) ∣ M := by simpa using hdvd (by norm_num) 1 (by omega)
  have step1 : 27 * 11 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h27 h11'
  have step2 : 27 * 11 * 17 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) step1 h17'
  have step3 : 27 * 11 * 17 * 19 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) step2 h19'
  have hfull : 27 * 11 * 17 * 19 * 23 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) step3 h23'
  norm_num at hfull ⊢
  exact hfull

/-! ## Finite forced-sum bounds, D ≤ 276 -/

/-- βa: for `47 < D ≤ 276` with all prime factors of `D` in `{3,7,11,13,17}`
(encoded by `w7Strip = 1`), the forced core divisors `≤ D` plus D's own
divisors outside the core list already sum to `≥ 2D + 53`. -/
theorem w12_forcedA_bound : ∀ D ∈ List.range 277, 47 < D →
    w7Strip [3, 7, 11, 13, 17] D = 1 →
    2 * D + 53 ≤ (w12ForcedA.filter (· ≤ D)).sum
      + ∑ e ∈ D.divisors.filter (fun e => e ∉ w12ForcedA), e := by
  decide

/-- βb: for odd `47 < D ≤ 276` not divisible by `5, 7, 13`, the forced core
divisors `≤ D` alone sum to `≥ 2D + 51`. -/
theorem w12_forcedB_bound : ∀ D ∈ List.range 277, 47 < D → D % 2 = 1 →
    ¬ (5 : ℕ) ∣ D → ¬ (7 : ℕ) ∣ D → ¬ (13 : ℕ) ∣ D →
    2 * D + 51 ≤ (w12ForcedB.filter (· ≤ D)).sum := by
  decide

/-! ## Transfer: slack at D < q -/

theorem w12_Psi_one {M : ℕ} (hM : M ≠ 0) : Psi M 1 = 0 := by
  unfold Psi
  apply Finset.sum_eq_zero
  intro d hd
  rw [Nat.mem_divisors] at hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hM)
  simp [show ¬ d < 1 by omega]

/-- For `D < q`, `slack_{Mq}(D) = slack_M(D)` (the `q·Ψ'` term vanishes). -/
theorem w12_slack_Mq_eq_of_lt {M q D : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hM : M ≠ 0) (hDq : D < q) : slack (M * q) D = slack M D := by
  rw [slack_mul_prime hq hqn hM D, Nat.div_eq_of_lt hDq]
  simp [w12_Psi_one hM]

/-! ## The D ≤ 276 slices (proved) -/

/-- βa slice: `47 < D ≤ 276`, `D ∣ M`, `D < q` ⟹ `slack_{Mq}(D) ≥ 77`. -/
theorem w12_slack77_slice_a {M q D : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (h47 : 47 < D) (h276 : D ≤ 276) (hDM : D ∣ M) (hDq : D < q) :
    (77 : ℤ) ≤ slack (M * q) D := by
  obtain ⟨hq, hqn, _hqodd, hM0, hM, _hdef, _hIlo, _hIhi⟩ := hadm
  have hMne : M ≠ 0 := Nat.ne_of_gt hM0
  have hcore : 51051 ∣ M := w12_coreA_dvd hMne hβ
  -- prime factors of D lie in {3,7,11,13,17}
  have hOddD : Odd D := Odd.of_dvd_nat hM hDM
  have h2D : ¬ (2 : ℕ) ∣ D := by
    obtain ⟨k, hk⟩ := hOddD
    rintro ⟨c, hc⟩
    omega
  have hβ' := hβ
  unfold w8BetaA at hβ'
  obtain ⟨_h3, h5, _h7, _h11, _h13, _h17, h19, h23⟩ := hβ'
  have notdvd : ∀ {p : ℕ} (hp : p.Prime), min (M.factorization p) 1 = 0 → ¬ p ∣ M := by
    intro p hp hmin hdvd
    have h1 : (1 : ℕ) ≤ M.factorization p :=
      (hp.pow_dvd_iff_le_factorization hMne).mp (by simpa using hdvd)
    omega
  have not5 : ¬ (5 : ℕ) ∣ M := by
    intro hdvd
    have h1 : (1 : ℕ) ≤ M.factorization 5 :=
      ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hMne).mp (by simpa using hdvd)
    omega
  have not19 : ¬ (19 : ℕ) ∣ M := notdvd (by norm_num) h19
  have not23 : ¬ (23 : ℕ) ∣ M := notdvd (by norm_num) h23
  have hstrip : ∀ p : ℕ, p.Prime → p ∣ D → p ∈ [3, 7, 11, 13, 17] := by
    intro p hp hpD
    have hpM : p ∣ M := dvd_trans hpD hDM
    have hple : p ≤ 23 := hpmax p hp hpM
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p <;> simp_all <;> norm_num at hp
  have hstrip1 : w7Strip [3, 7, 11, 13, 17] D = 1 :=
    w7Strip_eq_one (by decide) (by omega) hstrip
  have hbound := w12_forcedA_bound D (List.mem_range.mpr (by omega)) h47 hstrip1
  -- Ψ'_M(D) ≥ forced sum, via Psi_ge_sum on core divisors ∪ D's extra divisors
  set s1 := (w12ForcedA.filter (· ≤ D)).toFinset with hs1def
  set s2 := D.divisors.filter (fun e => e ∉ w12ForcedA) with hs2def
  have hsub : s1 ∪ s2 ⊆ M.divisors := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · have heA : e ∈ w12ForcedA := by
        rw [hs1def, List.mem_toFinset] at he1
        exact (List.mem_filter.mp he1).1
      exact Nat.mem_divisors.mpr ⟨dvd_trans (w12ForcedA_dvd_core e heA) hcore, hMne⟩
    · rw [hs2def, Finset.mem_filter] at he2
      exact Nat.mem_divisors.mpr
        ⟨dvd_trans (Nat.dvd_of_mem_divisors he2.1) hDM, hMne⟩
  have hlt : ∀ e ∈ s1 ∪ s2, e < D + 1 := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · rw [hs1def, List.mem_toFinset] at he1
      have hle : e ≤ D := of_decide_eq_true (List.mem_filter.mp he1).2
      omega
    · rw [hs2def, Finset.mem_filter] at he2
      have hle : e ≤ D :=
        Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he2.1)
      omega
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have heA : e ∈ w12ForcedA := by
      rw [hs1def, List.mem_toFinset] at he1
      exact (List.mem_filter.mp he1).1
    rw [hs2def, Finset.mem_filter] at he2
    exact he2.2 heA
  have hPsi : (s1 ∪ s2).sum id ≤ Psi M (D + 1) := Psi_ge_sum hsub hlt
  have hs1sum : s1.sum id = (w12ForcedA.filter (· ≤ D)).sum := by
    have h := list_sum_eq_sum_toFinset (w12ForcedA_nodup.filter (· ≤ D))
    rw [hs1def]
    exact h.symm
  have hs2sum : s2.sum id = ∑ e ∈ D.divisors.filter (fun e => e ∉ w12ForcedA), e := rfl
  have hPsi2 : 2 * D + 53 ≤ Psi M (D + 1) := by
    have h1 : (s1 ∪ s2).sum id = s1.sum id + s2.sum id := Finset.sum_union hdisj
    have hbound2 : 2 * D + 53 ≤ (w12ForcedA.filter (· ≤ D)).sum
        + ∑ e ∈ D.divisors.filter (fun e => e ∉ w12ForcedA), e := hbound
    refine le_trans hbound2 ?_
    rw [← hs1sum, ← hs2sum, ← h1]
    exact hPsi
  have hslackM : (77 : ℤ) ≤ slack M D := by
    have hz : ((2 * D + 53 : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast hPsi2
    unfold slack
    push_cast at hz
    linarith
  rwa [w12_slack_Mq_eq_of_lt hq hqn hMne hDq]

/-- βb slice: `47 < D ≤ 276`, `D ∣ M`, `D < q` ⟹ `slack_{Mq}(D) ≥ 75`. -/
theorem w12_slack75_slice_b {M q D : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (h47 : 47 < D) (h276 : D ≤ 276) (hDM : D ∣ M) (hDq : D < q) :
    (75 : ℤ) ≤ slack (M * q) D := by
  obtain ⟨hq, hqn, _hqodd, hM0, hM, _hdef, _hIlo, _hIhi⟩ := hadm
  have hMne : M ≠ 0 := Nat.ne_of_gt hM0
  have hcore : 2206413 ∣ M := w12_coreB_dvd hMne hβ
  have hOddD : Odd D := Odd.of_dvd_nat hM hDM
  have hβ' := hβ
  unfold w8BetaB at hβ'
  obtain ⟨_h3, h5, h7, _h11, h13, _h17, _h19, _h23⟩ := hβ'
  have notdvd : ∀ {p : ℕ} (hp : p.Prime), min (M.factorization p) 1 = 0 → ¬ p ∣ M := by
    intro p hp hmin hdvd
    have h1 : (1 : ℕ) ≤ M.factorization p :=
      (hp.pow_dvd_iff_le_factorization hMne).mp (by simpa using hdvd)
    omega
  have not5 : ¬ (5 : ℕ) ∣ M := by
    intro hdvd
    have h1 : (1 : ℕ) ≤ M.factorization 5 :=
      ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hMne).mp (by simpa using hdvd)
    omega
  have not7 : ¬ (7 : ℕ) ∣ M := notdvd (by norm_num) h7
  have not13 : ¬ (13 : ℕ) ∣ M := notdvd (by norm_num) h13
  have hbound := w12_forcedB_bound D (List.mem_range.mpr (by omega)) h47
    (Nat.odd_iff.mp hOddD)
    (fun hd => not5 (dvd_trans hd hDM)) (fun hd => not7 (dvd_trans hd hDM))
    (fun hd => not13 (dvd_trans hd hDM))
  set s1 := (w12ForcedB.filter (· ≤ D)).toFinset with hs1def
  have hsub : s1 ⊆ M.divisors := by
    intro e he
    have heB : e ∈ w12ForcedB := by
      rw [hs1def, List.mem_toFinset] at he
      exact (List.mem_filter.mp he).1
    exact Nat.mem_divisors.mpr ⟨dvd_trans (w12ForcedB_dvd_core e heB) hcore, hMne⟩
  have hlt : ∀ e ∈ s1, e < D + 1 := by
    intro e he
    rw [hs1def, List.mem_toFinset] at he
    have hle : e ≤ D := of_decide_eq_true (List.mem_filter.mp he).2
    omega
  have hPsi : s1.sum id ≤ Psi M (D + 1) := Psi_ge_sum hsub hlt
  have hs1sum : s1.sum id = (w12ForcedB.filter (· ≤ D)).sum := by
    have h := list_sum_eq_sum_toFinset (w12ForcedB_nodup.filter (· ≤ D))
    rw [hs1def]
    exact h.symm
  have hPsi2 : 2 * D + 51 ≤ Psi M (D + 1) := by
    rw [hs1sum] at hPsi
    omega
  have hslackM : (75 : ℤ) ≤ slack M D := by
    have hz : ((2 * D + 51 : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast hPsi2
    unfold slack
    push_cast at hz
    linarith
  rwa [w12_slack_Mq_eq_of_lt hq hqn hMne hDq]

/-! ## Slack propagation at thresholds 77 / 75 (Rmax71 pattern) -/

theorem w12_slack77_of_le {M D' D : ℕ} (h : ConsecutiveDivisors M D' D)
    (hprev : 77 ≤ slack M D') (hle : (D : ℤ) ≤ 2 * (D' : ℤ)) :
    77 ≤ slack M D := by
  rw [slack_rec_of_consecutive h]
  linarith

theorem w12_slack75_of_le {M D' D : ℕ} (h : ConsecutiveDivisors M D' D)
    (hprev : 75 ≤ slack M D') (hle : (D : ℤ) ≤ 2 * (D' : ℤ)) :
    75 ≤ slack M D := by
  rw [slack_rec_of_consecutive h]
  linarith

/-! ## q-bound corollaries (wave8#07, `Base47Prime`) -/

theorem w12_q_le_64_of_Ihi {q : ℕ} (h : (2 * q : ℚ) / (q + 1) < 17017 / 8640) :
    q ≤ 64 := w807_q_le_64 h

theorem w12_q_le_29_of_Ihi {q : ℕ} (h : (2 * q : ℚ) / (q + 1) < 7429 / 3840) :
    q ≤ 29 := w807_q_le_29 h

/-! ## The residual: step-cost at D > 276 or D ≥ q, plus σ-excess -/

/-- **Residual (wave8#07 step-cost, thr 53/51).** The `D ≤ 276 ∧ D < q` slice of
`w8FitExc` is discharged above (`w12_slack77_slice_a/b`); what remains is:
slack `≥ 77` (βa) resp. `≥ 75` (βb) at proper `D > 47` with `276 < D ∨ q ≤ D`
(the `q ≤ D` case includes `q ∣ D`, the Rmid-type regime, and `D ∣ M, D ≥ q`),
and the excess clauses `27/26 + 2Mq ≤ σ(Mq)`. This is exactly the wave8-G
math residual: μ₀ = 41/20 step costs, Δ-split at 2202/2122
(`w807_delta_split_a/b`), discreteness (`w807_disc_a/b`), μ_q bounds
(`w807_mu_q19/23/29/31/37`), and the φ/h Padé endpoints at `D > 10^8`
(`w807_phi57_mu0_pos`, `w807_hImin_pos`, `w606_phi57_quant` etc.). -/
def w12StepCostFit : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    (∀ D ∈ (M * q).properDivisors, 47 < D → (276 < D ∨ q ≤ D) →
      (77 : ℤ) ≤ slack (M * q) D) ∧
      27 + 2 * (M * q) ≤ sigma (M * q)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    (∀ D ∈ (M * q).properDivisors, 47 < D → (276 < D ∨ q ≤ D) →
      (75 : ℤ) ≤ slack (M * q) D) ∧
      26 + 2 * (M * q) ≤ sigma (M * q))

/-! ## Assembly -/

/-- `w12StepCostFit` (the single residual Prop) discharges H2 `w8FitExc`:
every proper `D > 47` of `Mq` either lies in the proved `D ≤ 276 ∧ D < q`
slice (then `D ∣ M` since `¬ q ∣ D`) or in the residual range; the size
clauses `27/26 ≤ Mq` follow from the cores (`51051/2206413 ∣ M`). -/
theorem w12_w8FitExc_of_stepCost (hstep : w12StepCostFit) : w8FitExc := by
  obtain ⟨hA, hB⟩ := hstep
  constructor
  · intro M q hadm hpmax hβ
    have hadm0 := hadm
    obtain ⟨hq, hqn, _hqodd, hM0, _hM, _hdef, _hIlo, _hIhi⟩ := hadm
    obtain ⟨hstepA, hexc⟩ := hA M q hadm0 hpmax hβ
    refine ⟨?_, ?_, hexc⟩
    · intro D hDmem h47
      by_cases h276 : D ≤ 276
      · by_cases hDq : D < q
        · have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
          have hqD : ¬ q ∣ D := by
            intro hdvd
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
          have hcop : Nat.Coprime D q :=
            ((hq.coprime_iff_not_dvd).mpr hqD).symm
          have hDM : D ∣ M := hcop.dvd_of_dvd_mul_right hDdvd
          exact w12_slack77_slice_a hadm0 hpmax hβ h47 h276 hDM hDq
        · have hqle : q ≤ D := by omega
          exact hstepA D hDmem h47 (Or.inr hqle)
      · exact hstepA D hDmem h47 (Or.inl (by omega))
    · have hcore : 51051 ∣ M := w12_coreA_dvd (Nat.ne_of_gt hM0) hβ
      have hMge : 51051 ≤ M := Nat.le_of_dvd hM0 hcore
      have hMq : M ≤ M * q := by
        simpa using Nat.mul_le_mul le_rfl (show 1 ≤ q by have := hq.two_le; omega)
      omega
  · intro M q hadm hpmax hβ
    have hadm0 := hadm
    obtain ⟨hq, hqn, _hqodd, hM0, _hM, _hdef, _hIlo, _hIhi⟩ := hadm
    obtain ⟨hstepB, hexc⟩ := hB M q hadm0 hpmax hβ
    refine ⟨?_, ?_, hexc⟩
    · intro D hDmem h47
      by_cases h276 : D ≤ 276
      · by_cases hDq : D < q
        · have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
          have hqD : ¬ q ∣ D := by
            intro hdvd
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
          have hcop : Nat.Coprime D q :=
            ((hq.coprime_iff_not_dvd).mpr hqD).symm
          have hDM : D ∣ M := hcop.dvd_of_dvd_mul_right hDdvd
          exact w12_slack75_slice_b hadm0 hpmax hβ h47 h276 hDM hDq
        · have hqle : q ≤ D := by omega
          exact hstepB D hDmem h47 (Or.inr hqle)
      · exact hstepB D hDmem h47 (Or.inl (by omega))
    · have hcore : 2206413 ∣ M := w12_coreB_dvd (Nat.ne_of_gt hM0) hβ
      have hMge : 2206413 ≤ M := Nat.le_of_dvd hM0 hcore
      have hMq : M ≤ M * q := by
        simpa using Nat.mul_le_mul le_rfl (show 1 ≤ q by have := hq.two_le; omega)
      omega

end Erdos470
