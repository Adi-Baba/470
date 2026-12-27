import Erdos470.StepCost53b
import Erdos470.StepCost53e
import Erdos470.StepCost53g
import Erdos470.StepCost53h26
import Erdos470.StepCost53h0
import Erdos470.StepCost53d
import Mathlib.Tactic

/-!
# Wave18_15 (H2 Phase-8 B2 redo): repaired Checker′ assembly + CAP-PROPER + headline

Sources read first: `debate_h2phase8.md`, `wave18_11_prosecution.md` §2B/§4
(Checker′ `D < Mc·q`, CAP-PROPER, B-MID exact forms), `wave18_07_midchecker_lean.lean`
(predecessor glue reused below: `w18_psi_add_of_slack_ge_f`, predecessor propagation,
Δ=1/`q∣D` vacuity by the `v_q` cap), `wave18_08_delta1qd.lean` (claim C closed;
copied in §5), `wave18_04_restated.lean` (A1) and `wave18_05_exactsum_lean.lean`
(A2) — and, for the **B2-swap**, `wave18_13_exactsum_final.lean` (A1-redo) and
debate §A-redo.

## CoreR shape: SWAPPED to A1-redo assembly-native (wave18_13)

This file originally targeted wave18_05's **abstract** `(A,d,p,i)` shape
(+`1≤i`). Wave18_13 refuted it: for any prime `p>51051`, `A=51051, d=3, i=1`
satisfies every abstract antecedent (shape `j=0`, support via 7, `1≤i`,
`σ(3p)=4p+4<6p+53`) yet the sum is `p·Ψ_A(4)+Ψ_A(3p+1)=4p+96768<6p+53`
(sum `≥6p+53` would need `p≤48357`). So `p∣Mq` — hence `p≤61` — is essential
and cannot be traded for the support invariant. §4 below therefore uses
wave18_13's native two-branch `w18ExactSumCoreR_cpf` verbatim (`K=53` both β,
`276<D`, explicit `1≤D.factorization p`, explicit
`∃r∈supp(w8Cofactor (Mq) p), r∉supp(w8Cofactor D p)`), with antecedents
discharged at call sites by `w18_mset_betaA_cpf/B` (which derive `p≤61` from
`p∣D∣Mq`, `supp(Mq)=PVβ∪{q}`, `w20_betaA/B_supp`/`w20_q_mem_betaA/B`) and
`w18_one_le_factorization_of_dvd_cpf`. The old `w15_decomp_eq` bridge and the
abstract lift glue are deleted. Proving the native CoreR itself remains
modulo (★-FIN) + (FAM-APP) (wave18_13 §5) — residuals inside CoreR, not
extra headline hypotheses.

## What is proved here (unconditional glue, reused from wave18_07/08 + new)

* §1–§3: wave18_07 glue verbatim: `w18_psi_add_of_slack_ge_f` (slack ≥ K+24 ⟹
  checker Ψ′ form, via `slack_mul_prime` Rmid:102), q∈Qs prime/odd/`∤` tuple
  helpers, predecessor propagation (`slack_le_of_lt_dvd` Rmid:160), Δ=1 `q∣D`
  vacuity for tuples by the `v_q` cap.
* §4 (swapped): wave18_13 native `w18ExactSumCoreR_cpf` + A-MSET discharge
  `w18_mset_betaA_cpf/B` + `w17ExactSumLiftSmallSigma_of_coreR_cpf`, and the
  large-`p` refutation of the old abstract shape (§4b).
* §5: wave18_08 verbatim: `w18Delta1QD_proved_cpf`, hence claim C is **not** a
  hypothesis of the headline below.
* §7 (**new**): CAP-PROPER `w18CapProperA_f/B`: for odd β-pattern `M` (`w8BetaA/B`,
  `w606PmaxLE23`), `w508Capped M 10^8 < M ⟹ 10^8 < w508Capped M 10^8`. Proof:
  a witness prime `p` with `w508CapExp p 10^8 < v_p(M)` (else capped = M by
  divisibility both ways); `p ∈ {3,5,7,11,13,17,19,23}`; the impossible cases
  die against `w12_betaA/B_exps`; each live case lower-bounds the capped
  product (expanded via `w12_P8_toFinset`, the StepCost53b:340 pattern) by
  replacing the witness factor by `p^{cap_p}` and the others by β-minima —
  exact products `≥ 7.25·10^10` (βa, witness 17) resp. `≥ 6.17·10^11` (βb,
  witness 23), all `> 10^8` by `norm_num`.
* §8 (**new**): primed soundness `w18_mid_slack77_of_checkerPrime_f` /
  `...75...`: copy of `w16_mid_slack77/75_of_checker` (StepCost53b:421/:485)
  with the unprimed checker replaced by Checker′. Case `D ∣ Mc`: `D ≤ Mc <
  Mc·q` supplied directly. Case `D = q·e`, `e ∣ Mc`: `e < Mc` supplied by
  CAP-PROPER — if `e = Mc` then `q·e < M·q` (proper) forces `Mc < M`, hence
  `Mc > 10^8`, hence `q·e ≥ Mc > 10^8`, contradicting `D ≤ 10^8`.

## Assemblies modulo exactly the remaining named Props

* `w18MidCheckerA'_of_analytic_f : w18MidTupleGapA'_f → w18MidTupleWindowA'_f →
  w18MidTupleDelta1A'_f → w16MidCheckerA'_f` (βb analogue). The Δ-split is
  exhaustive; the `σ ≥ 2D+53/51` branch is unconditional
  (`w16_slack_ge_of_sigma_ge`, StepCost53b:236); Δ=1 `q∣D` vacuous (§3);
  the three cores are restated with the new antecedent `D < Mc·q`.
* `w21_w8FitExc_of_checkerprime_f`: headline modulo exactly
  `w18ExactSumCoreR_cpf`, the six Checker′ cores (`Gap/Window/Delta1` × A/B),
  and `w17DeltaWindowQ`. (`w18Delta1QD` discharged §5; `w18StepGap`
  discharged by integrated `w20StepGap`, StepCost53h26:2595.)

Why the cores must be in slack-conclusion form (B2 obstructions, wave18_07 §4):
(1) residual antecedent: `w8ResidualCase D` means `∀ p∣D, 12p ≤ d_p`, while
CoreR needs some `d_p < 12p` — CoreR says nothing at residual `D`;
(2) predecessor jumps: CoreR at a lift predecessor `s` gives
`slack(D) ≥ 77 − (D − 2s)`, vacuous for `D > 2s` (e.g. `s=231, D=3003`);
§2's `w18_slack77_of_predecessor_budget_f` isolates exactly the jump the Gap
core must cover (caps `w18_cap_gen`, StepCost53d:97, are its intended tool);
(3) `w20StepGap` is inapplicable in tuple range (`D > 10^8` + `w606Adm`;
`Mc=51051, q=61`: `I(Mc)=4608/2431 < 61/31`), and the gap form alone gives
`slack ≥ (21/20)Δ + √(41D/30) + 24 ≈ 45.6 < 77` at `D=277, Δ=2`.
Intended discharge of Gap/Window cores: prosecution B-MID,
`(21/20)(2−t(S,q)) + c(S,q) ≥ K / ∏_{p∈S} p^{L_p(S,q)}` per mid shape,
with the excess family at a prime where `v_p(D) < v_p(Mc·q)` (exists iff
`D < Mc·q` — exactly the Checker′ antecedent).

Status: UNCOMPILED at delivery if the dual gate is closed (see .md for the
gate evidence and rerun commands). No incomplete-proof escapes.
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-! ## 0. Prime/divisibility helpers for the checker tuples (wave18_07 §0, verbatim) -/

theorem w18_eq_of_prime_dvd_prime_f {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q) : p = q := by
  rcases (Nat.dvd_prime hq).mp h with h1 | h1
  · exact absurd h1 hp.ne_one
  · exact h1

theorem w18_prime_of_mem_QsA_f {q : ℕ} (hq : q ∈ w12QsA) : q.Prime := by
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem w18_prime_of_mem_QsB_f {q : ℕ} (hq : q ∈ w12QsB) : q.Prime := by
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

theorem w18_odd_of_mem_QsA_f {q : ℕ} (hq : q ∈ w12QsA) : Odd q := by
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem w18_odd_of_mem_QsB_f {q : ℕ} (hq : q ∈ w12QsB) : Odd q := by
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

theorem w18_not_dvd_tupleA_f {q a b c d : ℕ} (hq : q.Prime)
    (h3 : q ≠ 3) (h7 : q ≠ 7) (h11 : q ≠ 11) (h13 : q ≠ 13) (h17 : q ≠ 17) :
    ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := by
  intro h
  rcases (hq.dvd_mul.mp h) with h | h
  · rcases (hq.dvd_mul.mp h) with h | h
    · rcases (hq.dvd_mul.mp h) with h | h
      · rcases (hq.dvd_mul.mp h) with h | h
        · exact h3 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) h)
        · exact h7 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) (hq.dvd_of_dvd_pow h))
      · exact h11 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) (hq.dvd_of_dvd_pow h))
    · exact h13 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) (hq.dvd_of_dvd_pow h))
  · exact h17 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) (hq.dvd_of_dvd_pow h))

theorem w18_not_dvd_tupleB_f {q a b c d e : ℕ} (hq : q.Prime)
    (h3 : q ≠ 3) (h11 : q ≠ 11) (h17 : q ≠ 17) (h19 : q ≠ 19) (h23 : q ≠ 23) :
    ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
  intro h
  rcases (hq.dvd_mul.mp h) with h | h
  · rcases (hq.dvd_mul.mp h) with h | h
    · rcases (hq.dvd_mul.mp h) with h | h
      · rcases (hq.dvd_mul.mp h) with h | h
        · exact h3 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) (hq.dvd_of_dvd_pow h))
        · exact h11 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) (hq.dvd_of_dvd_pow h))
      · exact h17 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) (hq.dvd_of_dvd_pow h))
    · exact h19 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) (hq.dvd_of_dvd_pow h))
  · exact h23 (w18_eq_of_prime_dvd_prime_f hq (by norm_num) (hq.dvd_of_dvd_pow h))

theorem w18_not_dvd_tupleA_of_mem_f {q a b c d : ℕ} (hqmem : q ∈ w12QsA) :
    ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := by
  have hq : q.Prime := w18_prime_of_mem_QsA_f hqmem
  have hne : q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 17 := by
    have hqmem' := hqmem
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      at hqmem'
    rcases hqmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact w18_not_dvd_tupleA_f hq hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2

theorem w18_not_dvd_tupleB_of_mem_f {q a b c d e : ℕ} (hqmem : q ∈ w12QsB) :
    ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
  have hq : q.Prime := w18_prime_of_mem_QsB_f hqmem
  have hne : q ≠ 3 ∧ q ≠ 11 ∧ q ≠ 17 ∧ q ≠ 19 ∧ q ≠ 23 := by
    have hqmem' := hqmem
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      at hqmem'
    rcases hqmem' with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact w18_not_dvd_tupleB_f hq hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2

/-! ## 1. Transfer: slack bound ⟹ checker Ψ′ inequality (wave18_07 §1, verbatim) -/

/-- Converse transfer to `w16_mid_slack77_of_checker`: if
`slack (M*q) D ≥ K + 24` then `2D + K ≤ Ψ'_M(D) + q·Ψ'_M(D/q)`. -/
theorem w18_psi_add_of_slack_ge_f {M q D K : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (h : (K : ℤ) + 24 ≤ slack (M * q) D) :
    2 * D + K ≤ Psi M (D + 1) + q * Psi M (D / q + 1) := by
  rw [slack_mul_prime hq hqM hM] at h
  unfold slack at h
  push_cast at h
  have hZ : ((2 * D + K : ℕ) : ℤ) ≤
      ((Psi M (D + 1) + q * Psi M (D / q + 1) : ℕ) : ℤ) := by
    push_cast
    linarith [h]
  exact_mod_cast hZ

/-! ## 2. Predecessor propagation (wave18_07 §2, verbatim) -/

/-- Predecessor step: slack at a smaller divisor `s` with `D ≤ 2s`
propagates to `D`. (CoreR at a lift predecessor only covers jumps `D ≤ 2s`;
the Gap core must cover the rest — header (2).) -/
theorem w18_slack_ge_of_predecessor_f {N s D K : ℕ} (hN : N ≠ 0) (hsD : s < D)
    (hD : D ∣ N) (hs : (K : ℤ) ≤ slack N s) (hle : (D : ℤ) ≤ 2 * (s : ℤ)) :
    (K : ℤ) ≤ slack N D := by
  have h := slack_le_of_lt_dvd hN hsD hD
  linarith [h, hs, hle]

/-- Predecessor step with jump budget: slack 77 at `D` follows from
slack `≥ 77 + (D − 2s)` at any smaller divisor `s`. -/
theorem w18_slack77_of_predecessor_budget_f {N s D : ℕ} (hN : N ≠ 0) (hsD : s < D)
    (hD : D ∣ N) (hs : (77 : ℤ) + (D : ℤ) - 2 * (s : ℤ) ≤ slack N s) :
    (77 : ℤ) ≤ slack N D := by
  have h := slack_le_of_lt_dvd hN hsD hD
  linarith [h, hs]

/-! ## 3. Δ=1, `q ∣ D` subcase for tuples (wave18_07 §3, verbatim) -/

theorem w18_mid_q_factorization_eq_one_f {M q : ℕ}
    (hq : q.Prime) (hqn : ¬ q ∣ M) (hMne : M ≠ 0) :
    (M * q).factorization q = 1 := by
  rw [Nat.factorization_mul hMne hq.ne_zero]
  simp [Nat.factorization_eq_zero_of_not_dvd hqn, hq.factorization_self]

/-- A square divisor `D` of `M*q` (`q` prime, `q ∤ M`) cannot be divisible
by `q`: `v_q(D) ≤ v_q(Mq) = 1` but squareness + `q ∣ D` needs `v_q(D)`
even and `≥ 1`. No admissibility/`σ` hypotheses needed. -/
theorem w18_mid_delta1_false_of_q_dvd_f {M q D : ℕ}
    (hq : q.Prime) (hqn : ¬ q ∣ M) (hMne : M ≠ 0) (hDdvd : D ∣ M * q)
    (hDne : D ≠ 0) (hsq : ∀ p : ℕ, Even (D.factorization p)) (hqD : q ∣ D) :
    False := by
  have hMqne : M * q ≠ 0 := mul_ne_zero hMne hq.ne_zero
  have hqpos : 0 < D.factorization q := hq.factorization_pos_of_dvd hDne hqD
  have hle : D.factorization q ≤ (M * q).factorization q :=
    ((Nat.factorization_le_iff_dvd hDne hMqne).mpr hDdvd) q
  rw [w18_mid_q_factorization_eq_one_f hq hqn hMne] at hle
  obtain ⟨k, hk⟩ := hsq q
  omega

/-! ## 4. Exact-sum core R (**A1-redo assembly-native**, wave18_13) + lift glue

**Swap notice (B2-swap).** This file originally targeted wave18_05's abstract
`(A,d,p,i)` CoreR (+`1≤i`). That shape is **FALSE for every prime `p>51051`**
(`A=51051, d=3, i=1`: all abstract antecedents hold, incl. shape at `j=0` and
support via `7`, but the sum is `4p+96768 < 6p+53`; proved below as
`w18_abstract_large_p_counterexample_cpf`, copied from wave18_13). The native
restriction is load-bearing: here `p ∣ D ∣ M·q`, so `p ∈ supp(Mq) =
PVβ ∪ {q}`, hence `p ≤ 61` (resp. `≤29`): discharged inside
`w18_mset_betaA_cpf/B` below from `hpD`/`hDdvd` exactly as in the StepCost53e
assembly context (`w17ExactSumLiftSmallSigma` antecedents give `p∣D`,
`D∈(Mq).properDivisors`). The def, A-MSET discharge, and sufficiency skeleton
are copied from `wave18_13_exactsum_final.lean` (one name fix:
`Finset.erase_eq_of_notMem`, current Mathlib spelling). The proof of this
CoreR itself remains modulo (★-FIN) + (FAM-APP) (wave18_13 §5) — those are
residuals inside CoreR, not extra hypotheses of the headline in §10. -/

/-- **Final reconciled exact-sum core** (assembly-native, wave18_13;
`K=53` in both β branches, βb assembly weakens `53⇒51`; explicit
`1≤D.factorization p` and explicit support invariant
`∃r∈supp(w8Cofactor (Mq) p), r∉supp(w8Cofactor D p)`). -/
def w18ExactSumCoreR_cpf : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 276 < D →
      ∀ p : ℕ, p.Prime → p ∣ D → w8Cofactor D p < 12 * p →
        1 ≤ D.factorization p →
        (∃ r : ℕ, r ∈ (w8Cofactor (M * q) p).primeFactors ∧
          r ∉ (w8Cofactor D p).primeFactors) →
        sigma D < 2 * D + 53 →
        2 * D + 53 ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t)
            * Psi (w8Cofactor (M * q) p) (w8Cofactor D p * p ^ t + 1)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 276 < D →
      ∀ p : ℕ, p.Prime → p ∣ D → w8Cofactor D p < 12 * p →
        1 ≤ D.factorization p →
        (∃ r : ℕ, r ∈ (w8Cofactor (M * q) p).primeFactors ∧
          r ∉ (w8Cofactor D p).primeFactors) →
        sigma D < 2 * D + 53 →
        2 * D + 53 ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t)
            * Psi (w8Cofactor (M * q) p) (w8Cofactor D p * p ^ t + 1))

/-- `1≤i` is free from `p∣D` (prosecution addendum (ii);
pattern `StepCost53e.lean:132`). (wave18_13.) -/
theorem w18_one_le_factorization_of_dvd_cpf {D p : ℕ} (hp : p.Prime)
    (hD0 : D ≠ 0) (hpD : p ∣ D) : 1 ≤ D.factorization p :=
  hp.factorization_pos_of_dvd hD0 hpD

/-- A-MSET discharge, βa branch (wave18_13, verbatim modulo the
`erase_eq_of_notMem` spelling fix): at admissible call-site data some βa prime
outside `p` divides `A` but not `d`. The `p∣Mq` discharge is `hp61`:
`p∈(Mq).primeFactors` from `p∣D∣Mq`, `supp(Mq)=PVa∪{q}` (`w20_betaA_supp`,
StepCost53h0:876), `q∈w12QsA` (`w20_q_mem_betaA`, h0:977) — hence `p≤61`,
which is exactly what the abstract form lacked. -/
theorem w18_mset_betaA_cpf {M q D p : ℕ} (hadm : w606Adm M q)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M)
    (hD : D ∈ (M * q).properDivisors) (hp : p.Prime) (hpD : p ∣ D)
    (hdlt : w8Cofactor D p < 12 * p) :
    ∃ r : ℕ, r ∈ (w8Cofactor (M * q) p).primeFactors ∧
      r ∉ (w8Cofactor D p).primeFactors := by
  have hadm2 := hadm
  obtain ⟨hq, -, -, hM0, hModd, -, -, -⟩ := hadm
  have hMq0 : M * q ≠ 0 := mul_ne_zero (by omega) hq.ne_zero
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
  have hD0 : D ≠ 0 :=
    (Nat.pos_of_dvd_of_pos hDdvd (Nat.pos_of_ne_zero hMq0)).ne'
  have hdpos : 0 < w8Cofactor D p := by
    obtain ⟨-, -, -, hDeq, -⟩ := w15_decomp_eq hD0 hD0 hp (dvd_refl D)
    by_contra h0
    have hz : w8Cofactor D p = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hDeq
    simp at hDeq
    exact hD0 hDeq
  have hsuppMq : (M * q).primeFactors = {3, 7, 11, 13, 17} ∪ {q} := by
    rw [Nat.primeFactors_mul (by omega) hq.ne_zero,
      w20_betaA_supp hβ hpmax hModd hM0, hq.primeFactors]
  have hsuppA : (w8Cofactor (M * q) p).primeFactors =
      (({3, 7, 11, 13, 17} : Finset ℕ) ∪ {q}).erase p := by
    rw [w20_supp_cofactor hp hMq0, hsuppMq]
  have hp61 : p ≤ 61 := by
    have hpMq : p ∈ (M * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpD hDdvd, hMq0⟩
    rw [hsuppMq, Finset.mem_union] at hpMq
    rcases hpMq with h | h
    · have hle : ∀ x ∈ ({3, 7, 11, 13, 17} : Finset ℕ), x ≤ 17 := by decide
      exact le_trans (hle p h) (by norm_num)
    · have hpq : p = q := by simpa using h
      have hqmem : q ∈ w12QsA := w20_q_mem_betaA hadm2 hpmax hβ
      have hle : ∀ x ∈ w12QsA, x ≤ 61 := by decide
      have hq61 := hle q hqmem
      omega
  have hSsub : (({3, 7, 11, 13, 17} : Finset ℕ).erase p) ⊆
      (w8Cofactor (M * q) p).primeFactors := by
    intro r hr
    rw [Finset.mem_erase] at hr
    rw [hsuppA, Finset.mem_erase]
    exact ⟨hr.1, Finset.mem_union_left _ hr.2⟩
  by_contra hcon
  push_neg at hcon
  have hsubd : (({3, 7, 11, 13, 17} : Finset ℕ).erase p) ⊆
      (w8Cofactor D p).primeFactors :=
    fun r hr => hcon r (hSsub hr)
  have hSdvd : (∏ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ).erase p, r) ∣
      w8Cofactor D p :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsubd)
      (Nat.prod_primeFactors_dvd _)
  have hprodge : 3003 ≤ ∏ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ).erase p, r := by
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [Finset.erase_eq_of_notMem hpPV]; decide
  have hle := Nat.le_of_dvd hdpos hSdvd
  omega

/-- A-MSET discharge, βb branch (wave18_13; `p≤61` via `q∈w12QsB`, in fact
`≤29` from the list; `∏_{PVb∖{p}}≥10659≥3003`). -/
theorem w18_mset_betaB_cpf {M q D p : ℕ} (hadm : w606Adm M q)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M)
    (hD : D ∈ (M * q).properDivisors) (hp : p.Prime) (hpD : p ∣ D)
    (hdlt : w8Cofactor D p < 12 * p) :
    ∃ r : ℕ, r ∈ (w8Cofactor (M * q) p).primeFactors ∧
      r ∉ (w8Cofactor D p).primeFactors := by
  have hadm2 := hadm
  obtain ⟨hq, -, -, hM0, hModd, -, -, -⟩ := hadm
  have hMq0 : M * q ≠ 0 := mul_ne_zero (by omega) hq.ne_zero
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
  have hD0 : D ≠ 0 :=
    (Nat.pos_of_dvd_of_pos hDdvd (Nat.pos_of_ne_zero hMq0)).ne'
  have hdpos : 0 < w8Cofactor D p := by
    obtain ⟨-, -, -, hDeq, -⟩ := w15_decomp_eq hD0 hD0 hp (dvd_refl D)
    by_contra h0
    have hz : w8Cofactor D p = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hDeq
    simp at hDeq
    exact hD0 hDeq
  have hsuppMq : (M * q).primeFactors = {3, 11, 17, 19, 23} ∪ {q} := by
    rw [Nat.primeFactors_mul (by omega) hq.ne_zero,
      w20_betaB_supp hβ hpmax hModd hM0, hq.primeFactors]
  have hsuppA : (w8Cofactor (M * q) p).primeFactors =
      (({3, 11, 17, 19, 23} : Finset ℕ) ∪ {q}).erase p := by
    rw [w20_supp_cofactor hp hMq0, hsuppMq]
  have hp61 : p ≤ 61 := by
    have hpMq : p ∈ (M * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpD hDdvd, hMq0⟩
    rw [hsuppMq, Finset.mem_union] at hpMq
    rcases hpMq with h | h
    · have hle : ∀ x ∈ ({3, 11, 17, 19, 23} : Finset ℕ), x ≤ 23 := by decide
      exact le_trans (hle p h) (by norm_num)
    · have hpq : p = q := by simpa using h
      have hqmem : q ∈ w12QsB := w20_q_mem_betaB hadm2 hpmax hβ
      have hle : ∀ x ∈ w12QsB, x ≤ 61 := by decide
      have hq61 := hle q hqmem
      omega
  have hSsub : (({3, 11, 17, 19, 23} : Finset ℕ).erase p) ⊆
      (w8Cofactor (M * q) p).primeFactors := by
    intro r hr
    rw [Finset.mem_erase] at hr
    rw [hsuppA, Finset.mem_erase]
    exact ⟨hr.1, Finset.mem_union_left _ hr.2⟩
  by_contra hcon
  push_neg at hcon
  have hsubd : (({3, 11, 17, 19, 23} : Finset ℕ).erase p) ⊆
      (w8Cofactor D p).primeFactors :=
    fun r hr => hcon r (hSsub hr)
  have hSdvd : (∏ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ).erase p, r) ∣
      w8Cofactor D p :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsubd)
      (Nat.prod_primeFactors_dvd _)
  have hprodge : 3003 ≤ ∏ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ).erase p, r := by
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [Finset.erase_eq_of_notMem hpPV]; decide
  have hle := Nat.le_of_dvd hdpos hSdvd
  omega

/-- Sufficiency: the native core discharges `w17ExactSumLiftSmallSigma`
(wave18_13 skeleton; βb: hypothesis `<2D+51` weakened to `<2D+53`,
conclusion `2D+53` weakened to `2D+51`). No `w15_decomp_eq` bridge:
`1≤i` and the support antecedent are discharged above from the native
call-site data (`p∣D`, `D∈(Mq).properDivisors`). -/
theorem w17ExactSumLiftSmallSigma_of_coreR_cpf (hcore : w18ExactSumCoreR_cpf) :
    w17ExactSumLiftSmallSigma := by
  constructor
  · intro M q hadm hpmax hβ D hD _h47 h276 hlift hσlt
    obtain ⟨p, hp, hpD, hdlt⟩ := hlift
    have hD0 : D ≠ 0 := by omega
    have h1le : 1 ≤ D.factorization p :=
      w18_one_le_factorization_of_dvd_cpf hp hD0 hpD
    have hsupp := w18_mset_betaA_cpf hadm hpmax hβ hD hp hpD hdlt
    exact ⟨p, hp, hpD, hdlt,
      hcore.1 M q hadm hpmax hβ D hD h276 p hp hpD hdlt h1le hsupp hσlt⟩
  · intro M q hadm hpmax hβ D hD _h47 h276 hlift hσlt
    obtain ⟨p, hp, hpD, hdlt⟩ := hlift
    have hD0 : D ≠ 0 := by omega
    have h1le : 1 ≤ D.factorization p :=
      w18_one_le_factorization_of_dvd_cpf hp hD0 hpD
    have hsupp := w18_mset_betaB_cpf hadm hpmax hβ hD hp hpD hdlt
    have hc := hcore.2 M q hadm hpmax hβ D hD h276 p hp hpD hdlt h1le hsupp
      (by omega)
    exact ⟨p, hp, hpD, hdlt, by omega⟩

/-! ### 4b. Why the swap was forced: abstract form refuted (wave18_13) -/

/-- `sigma 51051 = 96768` (`4·8·12·14·18`), by multiplicativity
(`sigma_mul_of_coprime` + `sigma_prime`); kernel `decide` on the full
divisor list of 51051 exceeds recursion depth. -/
theorem w18_sigma_51051_cpf : sigma 51051 = 96768 := by
  have h3 : sigma 3 = 4 := sigma_prime 3 (by norm_num)
  have h7 : sigma 7 = 8 := sigma_prime 7 (by norm_num)
  have h11 : sigma 11 = 12 := sigma_prime 11 (by norm_num)
  have h13 : sigma 13 = 14 := sigma_prime 13 (by norm_num)
  have h17 : sigma 17 = 18 := sigma_prime 17 (by norm_num)
  have e1 : sigma (3 * 7) = 32 := by
    rw [sigma_mul_of_coprime (by decide), h3, h7]
  have e2 : sigma (3 * 7 * 11) = 384 := by
    rw [sigma_mul_of_coprime (by decide), e1, h11]
  have e3 : sigma (3 * 7 * 11 * 13) = 5376 := by
    rw [sigma_mul_of_coprime (by decide), e2, h13]
  have e4 : sigma (3 * 7 * 11 * 13 * 17) = 96768 := by
    rw [sigma_mul_of_coprime (by decide), e3, h17]
  exact e4

/-- `Psi_{51051}(4)=4`: divisors `<4` of `51051` are `1,3`. (wave18_13.) -/
theorem w18_Psi_51051_four_cpf : Psi 51051 (3 * 1 + 1) = 4 := by
  have hfilt : (51051).divisors.filter (fun e => e ≤ 3) = {1, 3} := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, -⟩, hle⟩
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
      interval_cases e <;> norm_num at hdvd <;> norm_num
    · rintro (rfl | rfl) <;> exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h := Psi_eq_sum_filter 51051 3
  rw [show (3 : ℕ) * 1 + 1 = 3 + 1 from by norm_num, h, hfilt]
  decide

/-- **Refutation of the abstract `(A,d,p,i)` form** (wave18_05 CoreR, even
augmented with `1≤i` and `suppA∖suppd≠∅`): for every prime `p>51051`,
`A=51051, d=3, i=1` satisfies all abstract antecedents (incl.
`σ(3p)=4p+4<6p+53`, shape at `j=0`, support via `7`) but the exact sum is
`4p+96768<6p+53`. Hence the native `p∣Mq` restriction (`p≤61`) is essential
— this is why §4 above swapped shapes. (wave18_13, verbatim.) -/
theorem w18_abstract_large_p_counterexample_cpf {p : ℕ} (hp : p.Prime)
    (hpgt : 51051 < p) :
    ¬ (2 * (3 * p) + 53 ≤
      p * Psi 51051 (3 * 1 + 1) + Psi 51051 (3 * p + 1)) := by
  have hPsi_le : Psi 51051 (3 * p + 1) ≤ sigma 51051 := by
    rw [Psi_eq_sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e _ _ => Nat.zero_le _)
  rw [w18_Psi_51051_four_cpf]
  have hsig : sigma 51051 = 96768 := w18_sigma_51051_cpf
  intro hle
  omega


/-! ## 5. Claim C discharged (wave18_08_delta1qd.lean, verbatim) -/

/-- `(M*q).factorization q = 1` when `q` is prime and `q ∤ M`. -/
theorem w18_delta1_q_factorization_eq_one_cpf {M q : ℕ}
    (hq : q.Prime) (hqn : ¬ q ∣ M) (hMne : M ≠ 0) :
    (M * q).factorization q = 1 := by
  rw [Nat.factorization_mul hMne hq.ne_zero]
  simp [Nat.factorization_eq_zero_of_not_dvd hqn, hq.factorization_self]

/-- Generic core: a square divisor `D` of `M*q` cannot be divisible by `q`. -/
theorem w18_delta1_false_of_q_dvd_square_cpf {M q D : ℕ}
    (hadm : w606Adm M q) (hDmem : D ∈ (M * q).properDivisors)
    (hDgt : 100000000 < D) (hsq : ∀ p : ℕ, Even (D.factorization p))
    (hqD : q ∣ D) : False := by
  obtain ⟨hq, hqn, -, hM0, -, -, -, -⟩ := hadm
  have hMne : M ≠ 0 := Nat.ne_of_gt hM0
  have hDne : D ≠ 0 := by omega
  have hMqne : M * q ≠ 0 := mul_ne_zero hMne hq.ne_zero
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
  have hqpos : 0 < D.factorization q := hq.factorization_pos_of_dvd hDne hqD
  have hle : D.factorization q ≤ (M * q).factorization q :=
    ((Nat.factorization_le_iff_dvd hDne hMqne).mpr hDdvd) q
  rw [w18_delta1_q_factorization_eq_one_cpf hq hqn hMne] at hle
  obtain ⟨k, hk⟩ := hsq q
  omega

/-- `w18Delta1QD` (StepCost53e:60-66), both `βa`/`βb` branches. **Proved**
(wave18_08); not a hypothesis of the headline in §10. -/
theorem w18Delta1QD_proved_cpf : w18Delta1QD := by
  refine ⟨?_, ?_⟩
  · intro M q hadm _hpmax _hβ D hD hgt _hres _hσ1 hsq hqD
    exact w18_delta1_false_of_q_dvd_square_cpf hadm hD hgt hsq hqD
  · intro M q hadm _hpmax _hβ D hD hgt _hres _hσ1 hsq hqD
    exact w18_delta1_false_of_q_dvd_square_cpf hadm hD hgt hsq hqD

/-- Downstream: full integrated Δ=1 square exclusion (StepCost53e assembly). -/
theorem w16Delta1SquareExclusion_proved_cpf : w16Delta1SquareExclusion :=
  w16Delta1SquareExclusion_of_q w18Delta1QD_proved_cpf

/-! ## 6. Checker′ (prosecution §2B repair) and its slack-form cores -/

/-- **Mid checker′ (βa)**: `w16MidCheckerA` (StepCost53b:402) repaired with
the antecedent `D < Mc·q`. The unprimed prop is **false** at `D = Mc·q`
(`Mc=51051, q=61`: LHS `6,228,275` needed vs `5,999,616` actual, deficit
`228,659`); the primed form excludes exactly that point. -/
def w16MidCheckerA'_f : Prop :=
  ∀ a b c d q D : ℕ, a ∈ List.range' 1 9 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 7 → d ∈ List.range' 1 6 → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    D < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → w8ResidualCase D →
    2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (D + 1) +
      q * Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (D / q + 1)

/-- **Mid checker′ (βb)**: `w16MidCheckerB` (StepCost53b:411) with
`D < Mc·q` (unprimed false at `Mc=2206413, q=29`, deficit `3,556,005`). -/
def w16MidCheckerB'_f : Prop :=
  ∀ a b c d e q D : ℕ, a ∈ List.range' 3 14 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 6 → d ∈ List.range' 1 6 → e ∈ List.range' 1 5 →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D →
    D ≤ 100000000 → D < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q →
    w8ResidualCase D →
    2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (D + 1) +
      q * Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (D / q + 1)

/-- Mid Δ≥2 step-cost core, βa tuples in Checker′ range (slack-conclusion
form; cf. header (1)–(3) for why not gap form, not CoreR, not `w20StepGap`).
Remaining analytic core for claim B′, βa/Δ≥2 branch. -/
def w18MidTupleGapA'_f : Prop :=
  ∀ a b c d q D : ℕ, a ∈ List.range' 1 9 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 7 → d ∈ List.range' 1 6 → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    D < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q →
    w8ResidualCase D → sigma D + 2 ≤ 2 * D →
    (77 : ℤ) ≤ slack ((3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q) D

/-- Mid Δ≥2 step-cost core, βb tuples in Checker′ range. -/
def w18MidTupleGapB'_f : Prop :=
  ∀ a b c d e q D : ℕ, a ∈ List.range' 3 14 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 6 → d ∈ List.range' 1 6 → e ∈ List.range' 1 5 →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D →
    D ≤ 100000000 → D < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q →
    w8ResidualCase D → sigma D + 2 ≤ 2 * D →
    (75 : ℤ) ≤ slack ((3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q) D

/-- Mid Δ≤0 window core, βa tuples in Checker′ range: `2D ≤ σ(D) ≤ 2D+52`
(outside the window slack 77 is unconditional via `w16_slack_ge_of_sigma_ge`). -/
def w18MidTupleWindowA'_f : Prop :=
  ∀ a b c d q D : ℕ, a ∈ List.range' 1 9 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 7 → d ∈ List.range' 1 6 → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    D < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q →
    w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 →
    (77 : ℤ) ≤ slack ((3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q) D

/-- Mid Δ≤0 window core, βb tuples in Checker′ range (`≤ 2D+50`). -/
def w18MidTupleWindowB'_f : Prop :=
  ∀ a b c d e q D : ℕ, a ∈ List.range' 3 14 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 6 → d ∈ List.range' 1 6 → e ∈ List.range' 1 5 →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D →
    D ≤ 100000000 → D < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q →
    w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 →
    (75 : ℤ) ≤ slack ((3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q) D

/-- Mid Δ=1 exclusion, βa tuples in Checker′ range, `q ∤ D` branch only
(the `q ∣ D` branch is proved unconditionally in §3 by the `v_q` cap). -/
def w18MidTupleDelta1A'_f : Prop :=
  ∀ a b c d q D : ℕ, a ∈ List.range' 1 9 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 7 → d ∈ List.range' 1 6 → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    D < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q →
    w8ResidualCase D → sigma D + 1 = 2 * D → ¬ q ∣ D → False

/-- Mid Δ=1 exclusion, βb tuples in Checker′ range, `q ∤ D` branch only. -/
def w18MidTupleDelta1B'_f : Prop :=
  ∀ a b c d e q D : ℕ, a ∈ List.range' 3 14 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 6 → d ∈ List.range' 1 6 → e ∈ List.range' 1 5 →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D →
    D ≤ 100000000 → D < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q →
    w8ResidualCase D → sigma D + 1 = 2 * D → ¬ q ∣ D → False

/-! ## 7. Checker′ assembly (wave18_07 §6 Δ-split, + `D < Mc·q` routing) -/

/-- **βa checker′ from named Δ-cores.** Modulo exactly `w18MidTupleGapA'_f`,
`w18MidTupleWindowA'_f`, `w18MidTupleDelta1A'_f`. -/
theorem w18MidCheckerA'_of_analytic_f (hgap : w18MidTupleGapA'_f)
    (hwin : w18MidTupleWindowA'_f) (hdel : w18MidTupleDelta1A'_f) :
    w16MidCheckerA'_f := by
  intro a b c d q D ha hb hc hdd hqmem hDdvd h276 hle1e8 hDlt hres
  have hq : q.Prime := w18_prime_of_mem_QsA_f hqmem
  have hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d :=
    w18_not_dvd_tupleA_of_mem_f hqmem
  have hMcpos : 0 < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := by positivity
  have hMcne : 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d ≠ 0 := ne_of_gt hMcpos
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  by_cases hσ2 : sigma D + 2 ≤ 2 * D
  · have h77 : (77 : ℤ) ≤ slack ((3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q) D :=
      hgap a b c d q D ha hb hc hdd hqmem hDdvd h276 hle1e8 hDlt hres hσ2
    exact w18_psi_add_of_slack_ge_f hq hqM hMcne (K := 53) (by omega)
  · by_cases hσ1 : sigma D + 1 = 2 * D
    · exfalso
      have hMcOdd : Odd (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) := by
        apply Odd.mul
        · apply Odd.mul
          · apply Odd.mul
            · apply Odd.mul
              · norm_num
              · apply Odd.pow; norm_num
            · apply Odd.pow; norm_num
          · apply Odd.pow; norm_num
        · apply Odd.pow; norm_num
      have hqodd : Odd q := w18_odd_of_mem_QsA_f hqmem
      have hDodd : Odd D := w16_odd_of_dvd_mul hMcOdd hqodd hDdvd
      have hsq : ∀ p : ℕ, Even (D.factorization p) :=
        w15_delta1_even_factorization hDodd hσ1
      by_cases hqD : q ∣ D
      · exact w18_mid_delta1_false_of_q_dvd_f hq hqM hMcne hDdvd hDne hsq hqD
      · exact hdel a b c d q D ha hb hc hdd hqmem hDdvd h276 hle1e8 hDlt hres hσ1 hqD
    · by_cases h53 : 2 * D + 53 ≤ sigma D
      · have hN : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q ≠ 0 :=
          mul_ne_zero hMcne hq.ne_zero
        have h77 : (77 : ℤ) ≤ slack ((3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q) D := by
          have h := w16_slack_ge_of_sigma_ge hN hD0 hDdvd h53
          norm_num at h
          exact h
        exact w18_psi_add_of_slack_ge_f hq hqM hMcne (K := 53) (by omega)
      · have hge : 2 * D ≤ sigma D := by omega
        have hle52 : sigma D ≤ 2 * D + 52 := by omega
        have h77 : (77 : ℤ) ≤ slack ((3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q) D :=
          hwin a b c d q D ha hb hc hdd hqmem hDdvd h276 hle1e8 hDlt hres hge hle52
        exact w18_psi_add_of_slack_ge_f hq hqM hMcne (K := 53) (by omega)

/-- **βb checker′ from named Δ-cores.** Modulo exactly `w18MidTupleGapB'_f`,
`w18MidTupleWindowB'_f`, `w18MidTupleDelta1B'_f`. -/
theorem w18MidCheckerB'_of_analytic_f (hgap : w18MidTupleGapB'_f)
    (hwin : w18MidTupleWindowB'_f) (hdel : w18MidTupleDelta1B'_f) :
    w16MidCheckerB'_f := by
  intro a b c d e q D ha hb hc hdd he hqmem hDdvd h276 hle1e8 hDlt hres
  have hq : q.Prime := w18_prime_of_mem_QsB_f hqmem
  have hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e :=
    w18_not_dvd_tupleB_of_mem_f hqmem
  have hMcpos : 0 < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by positivity
  have hMcne : 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e ≠ 0 := ne_of_gt hMcpos
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  by_cases hσ2 : sigma D + 2 ≤ 2 * D
  · have h75 : (75 : ℤ) ≤ slack ((3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q) D :=
      hgap a b c d e q D ha hb hc hdd he hqmem hDdvd h276 hle1e8 hDlt hres hσ2
    exact w18_psi_add_of_slack_ge_f hq hqM hMcne (K := 51) (by omega)
  · by_cases hσ1 : sigma D + 1 = 2 * D
    · exfalso
      have hMcOdd : Odd (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
        apply Odd.mul
        · apply Odd.mul
          · apply Odd.mul
            · apply Odd.mul
              · apply Odd.pow; norm_num
              · apply Odd.pow; norm_num
            · apply Odd.pow; norm_num
          · apply Odd.pow; norm_num
        · apply Odd.pow; norm_num
      have hqodd : Odd q := w18_odd_of_mem_QsB_f hqmem
      have hDodd : Odd D := w16_odd_of_dvd_mul hMcOdd hqodd hDdvd
      have hsq : ∀ p : ℕ, Even (D.factorization p) :=
        w15_delta1_even_factorization hDodd hσ1
      by_cases hqD : q ∣ D
      · exact w18_mid_delta1_false_of_q_dvd_f hq hqM hMcne hDdvd hDne hsq hqD
      · exact hdel a b c d e q D ha hb hc hdd he hqmem hDdvd h276 hle1e8 hDlt hres hσ1 hqD
    · by_cases h51 : 2 * D + 51 ≤ sigma D
      · have hN : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q ≠ 0 :=
          mul_ne_zero hMcne hq.ne_zero
        have h75 : (75 : ℤ) ≤ slack ((3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q) D := by
          have h := w16_slack_ge_of_sigma_ge hN hD0 hDdvd h51
          norm_num at h
          exact h
        exact w18_psi_add_of_slack_ge_f hq hqM hMcne (K := 51) (by omega)
      · have hge : 2 * D ≤ sigma D := by omega
        have hle50 : sigma D ≤ 2 * D + 50 := by omega
        have h75 : (75 : ℤ) ≤ slack ((3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q) D :=
          hwin a b c d e q D ha hb hc hdd he hqmem hDdvd h276 hle1e8 hDlt hres hge hle50
        exact w18_psi_add_of_slack_ge_f hq hqM hMcne (K := 51) (by omega)

/-! ## 8. CAP-PROPER (prosecution §2B; new) -/

/-- Prime support of an odd ` ≤23`-prime `M` lies in `w7P8`
(pattern of `w16_capped_support_subset`, StepCost53b:267). -/
theorem w18_primeFactors_subset_P8_f {M : ℕ} (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) : M.primeFactors ⊆ w7P8.toFinset := by
  intro p hp
  obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
  exact List.mem_toFinset.mpr
    (w7mem_P8 hodd (fun q hq hd => hpmax q hq hd) hpprime hpdvd)

/-- **CAP-PROPER (βa)**: if the `10^8`-capped pattern is a proper divisor
(`Mc < M`), then `Mc > 10^8`. Witness prime `p` with `cap_p < v_p(M)`;
live cases `p ∈ {7,11,13,17}` give `Mc ≥ 3·7^9·11·13·17`,
`3·7·11^7·13·17`, `3·7·11·13^7·17`, `3·7·11·13·17^6`, each `> 10^8`. -/
theorem w18CapProperA_f {M : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M)
    (hlt : w508Capped M 100000000 < M) :
    100000000 < w508Capped M 100000000 := by
  obtain ⟨hv3, hv5, hv7, hv11, hv13, hv17, hv19, hv23⟩ := w12_betaA_exps hβ
  have hlog3 : w508CapExp 3 100000000 = 16 := by decide
  have hlog5 : w508CapExp 5 100000000 = 11 := by decide
  have hlog7 : w508CapExp 7 100000000 = 9 := by decide
  have hlog11 : w508CapExp 11 100000000 = 7 := by decide
  have hlog13 : w508CapExp 13 100000000 = 7 := by decide
  have hlog17 : w508CapExp 17 100000000 = 6 := by decide
  have hlog19 : w508CapExp 19 100000000 = 6 := by decide
  have hlog23 : w508CapExp 23 100000000 = 5 := by decide
  obtain ⟨p, hpgt⟩ : ∃ p, w508CapExp p 100000000 < M.factorization p := by
    by_contra hcon
    push_neg at hcon
    have hMcne : w508Capped M 100000000 ≠ 0 := w508Capped_ne_zero hM
    have hMdvdMc : M ∣ w508Capped M 100000000 := by
      rw [← Nat.factorization_le_iff_dvd hM hMcne, w508_factorization_capped]
      intro r
      rw [w508CappedFactorization_apply, min_eq_left (hcon r)]
    have hle1 : w508Capped M 100000000 ≤ M :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (w508Capped_dvd M 100000000)
    have hle2 : M ≤ w508Capped M 100000000 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hMcne) hMdvdMc
    omega
  have hvppos : 0 < M.factorization p := lt_of_le_of_lt (Nat.zero_le _) hpgt
  have hpP8 : p ∈ w7P8.toFinset := by
    have hpM : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hvppos)
    exact w18_primeFactors_subset_P8_f hodd hpmax hpM
  have hprod := Finsupp.prod_of_support_subset (w508CappedFactorization M 100000000)
    (w16_capped_support_subset hodd hpmax) (fun p e => p ^ e) (fun i _ => by simp)
  have he3 : min (M.factorization 3) (w508CapExp 3 100000000) = 1 := by
    rw [hv3]; decide
  have he5 : min (M.factorization 5) (w508CapExp 5 100000000) = 0 := by
    rw [hv5]; decide
  have he19 : min (M.factorization 19) (w508CapExp 19 100000000) = 0 := by
    rw [hv19]; decide
  have he23 : min (M.factorization 23) (w508CapExp 23 100000000) = 0 := by
    rw [hv23]; decide
  have hMc_exp : w508Capped M 100000000 =
      3 * 7 ^ (min (M.factorization 7) 9) * 11 ^ (min (M.factorization 11) 7) *
        13 ^ (min (M.factorization 13) 7) * 17 ^ (min (M.factorization 17) 6) := by
    unfold w508Capped
    rw [hprod]
    simp only [w508CappedFactorization_apply]
    rw [w12_P8_toFinset, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      he3, he5, he19, he23, hlog7, hlog11, hlog13, hlog17]
    simp only [pow_one, pow_zero, mul_one, one_mul]
    ring
  rw [w12_P8_toFinset] at hpP8
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpP8
  rcases hpP8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hlog3, hv3] at hpgt; omega
  · rw [hlog5, hv5] at hpgt; omega
  · rw [hlog7] at hpgt
    have hmin7 : min (M.factorization 7) 9 = 9 := Nat.min_eq_right (by omega)
    calc (100000000 : ℕ) < 3 ^ 1 * 7 ^ 9 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1 := by norm_num
      _ ≤ w508Capped M 100000000 := by
          rw [hMc_exp, hmin7]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by norm_num)
              (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [hlog11] at hpgt
    have hmin11 : min (M.factorization 11) 7 = 7 := Nat.min_eq_right (by omega)
    calc (100000000 : ℕ) < 3 ^ 1 * 7 ^ 1 * 11 ^ 7 * 13 ^ 1 * 17 ^ 1 := by norm_num
      _ ≤ w508Capped M 100000000 := by
          rw [hMc_exp, hmin11]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by norm_num)
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [hlog13] at hpgt
    have hmin13 : min (M.factorization 13) 7 = 7 := Nat.min_eq_right (by omega)
    calc (100000000 : ℕ) < 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 7 * 17 ^ 1 := by norm_num
      _ ≤ w508Capped M 100000000 := by
          rw [hMc_exp, hmin13]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by norm_num)
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [hlog17] at hpgt
    have hmin17 : min (M.factorization 17) 6 = 6 := Nat.min_eq_right (by omega)
    calc (100000000 : ℕ) < 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 * 17 ^ 6 := by norm_num
      _ ≤ w508Capped M 100000000 := by
          rw [hMc_exp, hmin17]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by norm_num)
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  · rw [hlog19, hv19] at hpgt; omega
  · rw [hlog23, hv23] at hpgt; omega

/-- **CAP-PROPER (βb)**: live witness cases `p ∈ {3,11,17,19,23}` give
`Mc ≥ 3^16·11·17·19·23`, `3^3·11^7·17·19·23`, `3^3·11·17^6·19·23`,
`3^3·11·17·19^6·23`, `3^3·11·17·19·23^5`, each `> 10^8`. -/
theorem w18CapProperB_f {M : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M)
    (hlt : w508Capped M 100000000 < M) :
    100000000 < w508Capped M 100000000 := by
  obtain ⟨hv3, hv5, hv7, hv11, hv13, hv17, hv19, hv23⟩ := w12_betaB_exps hβ
  have hlog3 : w508CapExp 3 100000000 = 16 := by decide
  have hlog5 : w508CapExp 5 100000000 = 11 := by decide
  have hlog7 : w508CapExp 7 100000000 = 9 := by decide
  have hlog11 : w508CapExp 11 100000000 = 7 := by decide
  have hlog13 : w508CapExp 13 100000000 = 7 := by decide
  have hlog17 : w508CapExp 17 100000000 = 6 := by decide
  have hlog19 : w508CapExp 19 100000000 = 6 := by decide
  have hlog23 : w508CapExp 23 100000000 = 5 := by decide
  obtain ⟨p, hpgt⟩ : ∃ p, w508CapExp p 100000000 < M.factorization p := by
    by_contra hcon
    push_neg at hcon
    have hMcne : w508Capped M 100000000 ≠ 0 := w508Capped_ne_zero hM
    have hMdvdMc : M ∣ w508Capped M 100000000 := by
      rw [← Nat.factorization_le_iff_dvd hM hMcne, w508_factorization_capped]
      intro r
      rw [w508CappedFactorization_apply, min_eq_left (hcon r)]
    have hle1 : w508Capped M 100000000 ≤ M :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (w508Capped_dvd M 100000000)
    have hle2 : M ≤ w508Capped M 100000000 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hMcne) hMdvdMc
    omega
  have hvppos : 0 < M.factorization p := lt_of_le_of_lt (Nat.zero_le _) hpgt
  have hpP8 : p ∈ w7P8.toFinset := by
    have hpM : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hvppos)
    exact w18_primeFactors_subset_P8_f hodd hpmax hpM
  have hprod := Finsupp.prod_of_support_subset (w508CappedFactorization M 100000000)
    (w16_capped_support_subset hodd hpmax) (fun p e => p ^ e) (fun i _ => by simp)
  have he5 : min (M.factorization 5) (w508CapExp 5 100000000) = 0 := by
    rw [hv5]; decide
  have he7 : min (M.factorization 7) (w508CapExp 7 100000000) = 0 := by
    rw [hv7]; decide
  have he13 : min (M.factorization 13) (w508CapExp 13 100000000) = 0 := by
    rw [hv13]; decide
  have hMc_exp : w508Capped M 100000000 =
      3 ^ (min (M.factorization 3) 16) * 11 ^ (min (M.factorization 11) 7) *
        17 ^ (min (M.factorization 17) 6) * 19 ^ (min (M.factorization 19) 6) *
        23 ^ (min (M.factorization 23) 5) := by
    unfold w508Capped
    rw [hprod]
    simp only [w508CappedFactorization_apply]
    rw [w12_P8_toFinset, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      he5, he7, he13, hlog3, hlog11, hlog17, hlog19, hlog23]
    simp only [pow_one, pow_zero, mul_one, one_mul]
    ring
  rw [w12_P8_toFinset] at hpP8
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpP8
  rcases hpP8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hlog3] at hpgt
    have hmin3 : min (M.factorization 3) 16 = 16 := Nat.min_eq_right (by omega)
    calc (100000000 : ℕ) < 3 ^ 16 * 11 ^ 1 * 17 ^ 1 * 19 ^ 1 * 23 ^ 1 := by norm_num
      _ ≤ w508Capped M 100000000 := by
          rw [hMc_exp, hmin3]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by norm_num) (by norm_num))
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [hlog5, hv5] at hpgt; omega
  · rw [hlog7, hv7] at hpgt; omega
  · rw [hlog11] at hpgt
    have hmin11 : min (M.factorization 11) 7 = 7 := Nat.min_eq_right (by omega)
    calc (100000000 : ℕ) < 3 ^ 3 * 11 ^ 7 * 17 ^ 1 * 19 ^ 1 * 23 ^ 1 := by norm_num
      _ ≤ w508Capped M 100000000 := by
          rw [hMc_exp, hmin11]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [hlog13, hv13] at hpgt; omega
  · rw [hlog17] at hpgt
    have hmin17 : min (M.factorization 17) 6 = 6 := Nat.min_eq_right (by omega)
    calc (100000000 : ℕ) < 3 ^ 3 * 11 ^ 1 * 17 ^ 6 * 19 ^ 1 * 23 ^ 1 := by norm_num
      _ ≤ w508Capped M 100000000 := by
          rw [hMc_exp, hmin17]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [hlog19] at hpgt
    have hmin19 : min (M.factorization 19) 6 = 6 := Nat.min_eq_right (by omega)
    calc (100000000 : ℕ) < 3 ^ 3 * 11 ^ 1 * 17 ^ 1 * 19 ^ 6 * 23 ^ 1 := by norm_num
      _ ≤ w508Capped M 100000000 := by
          rw [hMc_exp, hmin19]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [hlog23] at hpgt
    have hmin23 : min (M.factorization 23) 5 = 5 := Nat.min_eq_right (by omega)
    calc (100000000 : ℕ) < 3 ^ 3 * 11 ^ 1 * 17 ^ 1 * 19 ^ 1 * 23 ^ 5 := by norm_num
      _ ≤ w508Capped M 100000000 := by
          rw [hMc_exp, hmin23]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-! ## 9. Primed soundness (StepCost53b:421/:485 skeleton, Checker′ + CAP-PROPER) -/

/-- Mid soundness (βa) from **checker′**: checker′ ⟹ slack `≥77` at residual
`276<D≤10^8`. Case `D∣Mc`: `D ≤ Mc < Mc·q`. Case `D=q·e`: `e<Mc` by
CAP-PROPER (§8) + properness (`q·e < M·q`). -/
theorem w18_mid_slack77_of_checkerPrime_f (hcheck : w16MidCheckerA'_f) {M q D : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M)
    (hDprop : D ∈ (M * q).properDivisors) (h47 : 47 < D) (h276 : 276 < D)
    (h1e8 : D ≤ 100000000) (hres : w8ResidualCase D) :
    (77 : ℤ) ≤ slack (M * q) D := by
  have hadm0 := hadm
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, hIlo, -⟩ := hadm
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  have hq64 : q ≤ 64 :=
    w807_q_le_64 (lt_of_lt_of_le hIlo (w12_I_le_betaA hM hModd hpmax hβ))
  have hqmem : q ∈ w12QsA := w12_q_mem_betaA hq hqodd hqn hβ hq64
  obtain ⟨a, b, c, d, ha, hb, hc, hd, htup⟩ :=
    w16_capped_tuple_betaA hM hModd hpmax hβ
  obtain ⟨hDdvd, hDltMq⟩ := Nat.mem_properDivisors.mp hDprop
  have hcappos : 0 < w508Capped M 100000000 :=
    Nat.pos_of_ne_zero (w508Capped_ne_zero hM)
  have hPsiq : ∀ y : ℕ, y ≤ 100000000 →
      (Psi M (y + 1) : ℤ) = (Psi (w508Capped M 100000000) (y + 1) : ℤ) := by
    intro y hy
    exact_mod_cast w16_Psi_eq_capped hM hy
  rcases dvd_mul_prime_split hq hqn hDdvd with hDM | ⟨e, heM, rfl⟩
  · have hDMc : D ∣ w508Capped M 100000000 :=
      w508_dvd_capped_of_dvd_le hM (by omega) hDM h1e8
    have hdvdMcq : D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q := by
      rw [← htup]
      exact dvd_trans hDMc (dvd_mul_right _ _)
    have hDleMc : D ≤ w508Capped M 100000000 := Nat.le_of_dvd hcappos hDMc
    have hltMcq : w508Capped M 100000000 < w508Capped M 100000000 * q := by
      have h := (Nat.mul_lt_mul_left hcappos).mpr hq.one_lt
      simpa using h
    have hDlt : D < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q := by
      rw [← htup]
      exact lt_of_le_of_lt hDleMc hltMcq
    have hcheckD := hcheck a b c d q D ha hb hc hd hqmem hdvdMcq h276 h1e8 hDlt hres
    rw [← htup] at hcheckD
    have hcheckZ : ((2 * D + 53 : ℕ) : ℤ)
        ≤ (Psi (w508Capped M 100000000) (D + 1) : ℤ) +
          (q : ℤ) * (Psi (w508Capped M 100000000) (D / q + 1) : ℤ) := by
      exact_mod_cast hcheckD
    rw [slack_mul_prime hq hqn hM D]
    unfold slack
    rw [hPsiq D h1e8, hPsiq (D / q) (le_trans (Nat.div_le_self D q) h1e8)]
    push_cast at hcheckZ
    linarith [hcheckZ]
  · have he1e8 : e ≤ 100000000 := by
      have h1 : e ≤ q * e := by
        conv_lhs => rw [← one_mul e]
        exact Nat.mul_le_mul_right e hq.pos
      omega
    have hepos : 0 < e := by
      by_contra hnot
      have hz : e = 0 := Nat.eq_zero_of_not_pos hnot
      subst hz
      simp at h276
    have heMc : e ∣ w508Capped M 100000000 :=
      w508_dvd_capped_of_dvd_le hM hepos heM he1e8
    have hele : e ≤ w508Capped M 100000000 := Nat.le_of_dvd hcappos heMc
    have helt : e < w508Capped M 100000000 := by
      rcases hele.eq_or_lt with heq | hlt'
      · exfalso
        have hleM : w508Capped M 100000000 ≤ M :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (w508Capped_dvd M 100000000)
        have hneM : w508Capped M 100000000 ≠ M := by
          intro hEq
          rw [heq, hEq, Nat.mul_comm q M] at hDltMq
          exact lt_irrefl _ hDltMq
        have hltM : w508Capped M 100000000 < M := lt_of_le_of_ne hleM hneM
        have hcapgt := w18CapProperA_f hM hModd hpmax hβ hltM
        have hle2 : w508Capped M 100000000 ≤ q * w508Capped M 100000000 :=
          Nat.le_mul_of_pos_left _ hq.pos
        rw [heq] at h1e8
        omega
      · exact hlt'
    have hdvdMcq : q * e ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q := by
      rw [← htup]
      have h1 := Nat.mul_dvd_mul (dvd_refl q) heMc
      rwa [Nat.mul_comm q (w508Capped M 100000000)] at h1
    have hDlt : q * e < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q := by
      rw [← htup]
      calc q * e < q * w508Capped M 100000000 :=
            (Nat.mul_lt_mul_left hq.pos).mpr helt
        _ = w508Capped M 100000000 * q := Nat.mul_comm _ _
    have hres' : w8ResidualCase (q * e) := hres
    have hcheckD := hcheck a b c d q (q * e) ha hb hc hd hqmem hdvdMcq h276 h1e8 hDlt hres'
    rw [← htup] at hcheckD
    have hdiv : q * e / q = e := by
      rw [Nat.mul_comm q e]; exact Nat.mul_div_cancel e hq.pos
    rw [hdiv] at hcheckD
    have hcheckZ : 2 * ((q * e : ℕ) : ℤ) + 53
        ≤ (Psi (w508Capped M 100000000) (q * e + 1) : ℤ)
          + (q : ℤ) * (Psi (w508Capped M 100000000) (e + 1) : ℤ) := by
      exact_mod_cast hcheckD
    have hgoal := slack_qe_eq (e := e) hq hqn hM e
    rw [hPsiq (q * e) h1e8, hPsiq e he1e8] at hgoal
    omega

/-- Mid soundness (βb) from **checker′**: checker′ ⟹ slack `≥75`. -/
theorem w18_mid_slack75_of_checkerPrime_f (hcheck : w16MidCheckerB'_f) {M q D : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M)
    (hDprop : D ∈ (M * q).properDivisors) (h47 : 47 < D) (h276 : 276 < D)
    (h1e8 : D ≤ 100000000) (hres : w8ResidualCase D) :
    (75 : ℤ) ≤ slack (M * q) D := by
  have hadm0 := hadm
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, hIlo, -⟩ := hadm
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  have hq29 : q ≤ 29 :=
    w807_q_le_29 (lt_of_lt_of_le hIlo (w12_I_le_betaB hM hModd hpmax hβ))
  have hqmem : q ∈ w12QsB := w12_q_mem_betaB hq hqodd hqn hβ hq29
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, htup⟩ :=
    w16_capped_tuple_betaB hM hModd hpmax hβ
  obtain ⟨hDdvd, hDltMq⟩ := Nat.mem_properDivisors.mp hDprop
  have hcappos : 0 < w508Capped M 100000000 :=
    Nat.pos_of_ne_zero (w508Capped_ne_zero hM)
  have hPsiq : ∀ y : ℕ, y ≤ 100000000 →
      (Psi M (y + 1) : ℤ) = (Psi (w508Capped M 100000000) (y + 1) : ℤ) := by
    intro y hy
    exact_mod_cast w16_Psi_eq_capped hM hy
  rcases dvd_mul_prime_split hq hqn hDdvd with hDM | ⟨e', heM, rfl⟩
  · have hDMc : D ∣ w508Capped M 100000000 :=
      w508_dvd_capped_of_dvd_le hM (by omega) hDM h1e8
    have hdvdMcq : D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q := by
      rw [← htup]
      exact dvd_trans hDMc (dvd_mul_right _ _)
    have hDleMc : D ≤ w508Capped M 100000000 := Nat.le_of_dvd hcappos hDMc
    have hltMcq : w508Capped M 100000000 < w508Capped M 100000000 * q := by
      have h := (Nat.mul_lt_mul_left hcappos).mpr hq.one_lt
      simpa using h
    have hDlt : D < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q := by
      rw [← htup]
      exact lt_of_le_of_lt hDleMc hltMcq
    have hcheckD := hcheck a b c d e q D ha hb hc hd he hqmem hdvdMcq h276 h1e8 hDlt hres
    rw [← htup] at hcheckD
    have hcheckZ : ((2 * D + 51 : ℕ) : ℤ)
        ≤ (Psi (w508Capped M 100000000) (D + 1) : ℤ) +
          (q : ℤ) * (Psi (w508Capped M 100000000) (D / q + 1) : ℤ) := by
      exact_mod_cast hcheckD
    rw [slack_mul_prime hq hqn hM D]
    unfold slack
    rw [hPsiq D h1e8, hPsiq (D / q) (le_trans (Nat.div_le_self D q) h1e8)]
    push_cast at hcheckZ
    linarith [hcheckZ]
  · have he1e8 : e' ≤ 100000000 := by
      have h1 : e' ≤ q * e' := by
        conv_lhs => rw [← one_mul e']
        exact Nat.mul_le_mul_right e' hq.pos
      omega
    have hepos : 0 < e' := by
      by_contra hnot
      have hz : e' = 0 := Nat.eq_zero_of_not_pos hnot
      subst hz
      simp at h276
    have heMc : e' ∣ w508Capped M 100000000 :=
      w508_dvd_capped_of_dvd_le hM hepos heM he1e8
    have hele : e' ≤ w508Capped M 100000000 := Nat.le_of_dvd hcappos heMc
    have helt : e' < w508Capped M 100000000 := by
      rcases hele.eq_or_lt with heq | hlt'
      · exfalso
        have hleM : w508Capped M 100000000 ≤ M :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (w508Capped_dvd M 100000000)
        have hneM : w508Capped M 100000000 ≠ M := by
          intro hEq
          rw [heq, hEq, Nat.mul_comm q M] at hDltMq
          exact lt_irrefl _ hDltMq
        have hltM : w508Capped M 100000000 < M := lt_of_le_of_ne hleM hneM
        have hcapgt := w18CapProperB_f hM hModd hpmax hβ hltM
        have hle2 : w508Capped M 100000000 ≤ q * w508Capped M 100000000 :=
          Nat.le_mul_of_pos_left _ hq.pos
        rw [heq] at h1e8
        omega
      · exact hlt'
    have hdvdMcq : q * e' ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q := by
      rw [← htup]
      have h1 := Nat.mul_dvd_mul (dvd_refl q) heMc
      rwa [Nat.mul_comm q (w508Capped M 100000000)] at h1
    have hDlt : q * e' < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q := by
      rw [← htup]
      calc q * e' < q * w508Capped M 100000000 :=
            (Nat.mul_lt_mul_left hq.pos).mpr helt
        _ = w508Capped M 100000000 * q := Nat.mul_comm _ _
    have hres' : w8ResidualCase (q * e') := hres
    have hcheckD := hcheck a b c d e q (q * e') ha hb hc hd he hqmem hdvdMcq h276 h1e8 hDlt hres'
    rw [← htup] at hcheckD
    have hdiv : q * e' / q = e' := by
      rw [Nat.mul_comm q e']; exact Nat.mul_div_cancel e' hq.pos
    rw [hdiv] at hcheckD
    have hcheckZ : 2 * ((q * e' : ℕ) : ℤ) + 51
        ≤ (Psi (w508Capped M 100000000) (q * e' + 1) : ℤ)
          + (q : ℤ) * (Psi (w508Capped M 100000000) (e' + 1) : ℤ) := by
      exact_mod_cast hcheckD
    have hgoal := slack_qe_eq (e := e') hq hqn hM e'
    rw [hPsiq (q * e') h1e8, hPsiq e' he1e8] at hgoal
    omega

/-! ## 10. Primed residual decomposition + headline -/

/-- Primed components ⟹ `w15ResidualDecomp`: copy of
`w16ResidualDecomp_of_components` (StepCost53b:586) with the mid bullets
replaced by primed soundness (§9), lift from native CoreR (§4), StepData
from integrated `w20StepGap` (StepCost53h26:2595), Δ=1 from §5 (proved),
window from `w16DeltaWindow_of_q`. -/
theorem w18ResidualDecomp_of_checkerprime_f (hliftcore : w18ExactSumCoreR_cpf)
    (hgapA : w18MidTupleGapA'_f) (hwinA : w18MidTupleWindowA'_f)
    (hdelA : w18MidTupleDelta1A'_f)
    (hgapB : w18MidTupleGapB'_f) (hwinB : w18MidTupleWindowB'_f)
    (hdelB : w18MidTupleDelta1B'_f)
    (hwindowQ : w17DeltaWindowQ) : w15ResidualDecomp := by
  have hlift : w16ExactSumLift :=
    w16ExactSumLift_of_smallSigma (w17ExactSumLiftSmallSigma_of_coreR_cpf hliftcore)
  have hcheckA' : w16MidCheckerA'_f := w18MidCheckerA'_of_analytic_f hgapA hwinA hdelA
  have hcheckB' : w16MidCheckerB'_f := w18MidCheckerB'_of_analytic_f hgapB hwinB hdelB
  have hdata : w16StepDataExistence := w16StepDataExistence_of_gap w20StepGap
  have hdelta1 : w16Delta1SquareExclusion := w16Delta1SquareExclusion_proved_cpf
  have hwindow : w16DeltaWindow := w16DeltaWindow_of_q hwindowQ
  constructor
  · intro M q hadm hpmax hβ
    refine ⟨hlift.1 M q hadm hpmax hβ, ?_, ?_, ?_, ?_, w15_excess_betaA hadm hpmax hβ⟩
    · intro D hD h47 h276 hle hres
      exact w18_mid_slack77_of_checkerPrime_f hcheckA' hadm hpmax hβ hD h47 h276 hle hres
    · intro D hD hgt hres hσ2
      have hMq0 : M * q ≠ 0 := by
        obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
        exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
      obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hD
      exact w16_slack77_of_stepdata hMq0 hDdvd (by omega) hgt hσ2
        (hdata.1 M q hadm hpmax hβ D hD hgt hres hσ2)
    · intro D hD hgt hres hσ1
      have hDodd : Odd D := w16_odd_of_dvd_mul hadm.2.2.2.2.1 hadm.2.2.1
        (Nat.mem_properDivisors.mp hD).1
      exact hdelta1.1 M q hadm hpmax hβ D hD hgt hres hσ1
        (w15_delta1_even_factorization hDodd hσ1)
    · intro D hD hgt hres hΔle
      by_cases h53 : 2 * D + 53 ≤ sigma D
      · have hMq0 : M * q ≠ 0 := by
          obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
          exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
        have h := w16_slack_ge_of_sigma_ge hMq0 (by omega : 0 < D)
          (Nat.mem_properDivisors.mp hD).1 h53 (K := 53)
        norm_num at h
        exact h
      · have hle52 : sigma D ≤ 2 * D + 52 := by omega
        exact hwindow.1 M q hadm hpmax hβ D hD hgt hres hΔle hle52
  · intro M q hadm hpmax hβ
    refine ⟨hlift.2 M q hadm hpmax hβ, ?_, ?_, ?_, ?_, w15_excess_betaB hadm hpmax hβ⟩
    · intro D hD h47 h276 hle hres
      exact w18_mid_slack75_of_checkerPrime_f hcheckB' hadm hpmax hβ hD h47 h276 hle hres
    · intro D hD hgt hres hσ2
      have hMq0 : M * q ≠ 0 := by
        obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
        exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
      obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hD
      exact w16_slack75_of_stepdata hMq0 hDdvd (by omega) hgt hσ2
        (hdata.2 M q hadm hpmax hβ D hD hgt hres hσ2)
    · intro D hD hgt hres hσ1
      have hDodd : Odd D := w16_odd_of_dvd_mul hadm.2.2.2.2.1 hadm.2.2.1
        (Nat.mem_properDivisors.mp hD).1
      exact hdelta1.2 M q hadm hpmax hβ D hD hgt hres hσ1
        (w15_delta1_even_factorization hDodd hσ1)
    · intro D hD hgt hres hΔle
      by_cases h51 : 2 * D + 51 ≤ sigma D
      · have hMq0 : M * q ≠ 0 := by
          obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
          exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
        have h := w16_slack_ge_of_sigma_ge hMq0 (by omega : 0 < D)
          (Nat.mem_properDivisors.mp hD).1 h51 (K := 51)
        norm_num at h
        exact h
      · have hle50 : sigma D ≤ 2 * D + 50 := by omega
        exact hwindow.2 M q hadm hpmax hβ D hD hgt hres hΔle hle50

/-! ## 11. Component discharge (wave18_19): Gap′/Window′/Delta1′ from components

Components (Props below; math proofs in `wave18_14_checkerprime_math.md`
§3–§5 and `wave18_19_windowgrid_math.md`):
* `w18Gap1000PrimeA/B` — GAP-REPLAY component: replay of integrated
  `StepCost53h7–h25` leaves in size-free `D/1000` form at tuples
  (audit: `hgt` only via `w20_sqrt_small`; PV excess prime from `D<Mc·q`).
* `w18BMIDPrimeA/B` — B-MID small-Δ component (wave18_14 §5, proved there
  by support bounds + one hand-B shape).
* `w18WindowGridPrimeA/B` — WINDOW-GRID component (wave18_19 task 1:
  per-combo excess routes, no tuple enumeration).
* `w18Delta1TuplePrimeA/B` — tuple Δ=1 `q∤D` sentinel component
  (wave18_14 §3.2).
Gap′ cores are *proved* below from Gap1000′+BMID′ (arithmetic only). -/

/-- GAP-REPLAY component, βa: size-free gap bound at tuples. -/
def w18Gap1000PrimeA : Prop :=
  ∀ a b c d q D : ℕ, a ∈ List.range' 1 9 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 7 → d ∈ List.range' 1 6 → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    D < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q →
    w8ResidualCase D → sigma D + 2 ≤ 2 * D →
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi ((3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q) (D + 1) : ℝ) - (sigma D : ℝ)

/-- GAP-REPLAY component, βb. -/
def w18Gap1000PrimeB : Prop :=
  ∀ a b c d e q D : ℕ, a ∈ List.range' 3 14 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 6 → d ∈ List.range' 1 6 → e ∈ List.range' 1 5 →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D →
    D ≤ 100000000 → D < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q →
    w8ResidualCase D → sigma D + 2 ≤ 2 * D →
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi ((3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q) (D + 1) : ℝ) - (sigma D : ℝ)

/-- B-MID component, βa: small-Δ residual case (wave18_14 §5). -/
def w18BMIDPrimeA : Prop :=
  ∀ a b c d q D : ℕ, a ∈ List.range' 1 9 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 7 → d ∈ List.range' 1 6 → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    D < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q →
    w8ResidualCase D → sigma D + 2 ≤ 2 * D →
    (21 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 < 53 →
    (77 : ℤ) ≤ slack ((3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q) D

/-- B-MID component, βb. -/
def w18BMIDPrimeB : Prop :=
  ∀ a b c d e q D : ℕ, a ∈ List.range' 3 14 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 6 → d ∈ List.range' 1 6 → e ∈ List.range' 1 5 →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D →
    D ≤ 100000000 → D < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q →
    w8ResidualCase D → sigma D + 2 ≤ 2 * D →
    (21 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 < 51 →
    (75 : ℤ) ≤ slack ((3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q) D

/-- WINDOW-GRID component, βa (wave18_19 task 1: excess routes per combo). -/
def w18WindowGridPrimeA : Prop :=
  ∀ a b c d q D : ℕ, a ∈ List.range' 1 9 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 7 → d ∈ List.range' 1 6 → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    D < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q →
    w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 →
    (77 : ℤ) ≤ slack ((3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q) D

/-- WINDOW-GRID component, βb. -/
def w18WindowGridPrimeB : Prop :=
  ∀ a b c d e q D : ℕ, a ∈ List.range' 3 14 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 6 → d ∈ List.range' 1 6 → e ∈ List.range' 1 5 →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D →
    D ≤ 100000000 → D < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q →
    w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 →
    (75 : ℤ) ≤ slack ((3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q) D

/-- Tuple Δ=1 component, βa (sentinel; wave18_14 §3.2). -/
def w18Delta1TuplePrimeA : Prop :=
  ∀ a b c d q D : ℕ, a ∈ List.range' 1 9 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 7 → d ∈ List.range' 1 6 → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    D < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q →
    w8ResidualCase D → sigma D + 1 = 2 * D → ¬ q ∣ D → False

/-- Tuple Δ=1 component, βb. -/
def w18Delta1TuplePrimeB : Prop :=
  ∀ a b c d e q D : ℕ, a ∈ List.range' 3 14 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 6 → d ∈ List.range' 1 6 → e ∈ List.range' 1 5 →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D →
    D ≤ 100000000 → D < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q →
    w8ResidualCase D → sigma D + 1 = 2 * D → ¬ q ∣ D → False

/-- Gap′ βa from Gap1000′ + B-MID (arithmetic: split at `(21/20)Δ+D/1000≥53`). -/
theorem w18MidTupleGapA'_f_of_components (hgap : w18Gap1000PrimeA)
    (hbmid : w18BMIDPrimeA) : w18MidTupleGapA'_f := by
  intro a b c d q D ha hb hc hdd hqmem hDdvd h276 hle1e8 hDlt hres hσ2
  by_cases hge : (53 : ℝ) ≤ (21 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000
  · have hg := hgap a b c d q D ha hb hc hdd hqmem hDdvd h276 hle1e8 hDlt hres hσ2
    have hR : ((77 : ℤ) : ℝ) ≤
        ((slack ((3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q) D : ℤ) : ℝ) := by
      unfold slack
      push_cast
      push_cast at hg
      linarith [hg, hge]
    exact_mod_cast hR
  · exact hbmid a b c d q D ha hb hc hdd hqmem hDdvd h276 hle1e8 hDlt hres hσ2 (by
      push Not at hge; exact hge)

/-- Gap′ βb from Gap1000′ + B-MID. -/
theorem w18MidTupleGapB'_f_of_components (hgap : w18Gap1000PrimeB)
    (hbmid : w18BMIDPrimeB) : w18MidTupleGapB'_f := by
  intro a b c d e q D ha hb hc hdd he hqmem hDdvd h276 hle1e8 hDlt hres hσ2
  by_cases hge : (51 : ℝ) ≤ (21 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000
  · have hg := hgap a b c d e q D ha hb hc hdd he hqmem hDdvd h276 hle1e8 hDlt hres hσ2
    have hR : ((75 : ℤ) : ℝ) ≤
        ((slack ((3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q) D : ℤ) : ℝ) := by
      unfold slack
      push_cast
      push_cast at hg
      linarith [hg, hge]
    exact_mod_cast hR
  · exact hbmid a b c d e q D ha hb hc hdd he hqmem hDdvd h276 hle1e8 hDlt hres hσ2 (by
      push Not at hge; exact hge)

/-- Window′ βa = WINDOW-GRID component (defeq restatement). -/
theorem w18MidTupleWindowA'_f_of_grid (h : w18WindowGridPrimeA) :
    w18MidTupleWindowA'_f := h

/-- Window′ βb = WINDOW-GRID component. -/
theorem w18MidTupleWindowB'_f_of_grid (h : w18WindowGridPrimeB) :
    w18MidTupleWindowB'_f := h

/-- Delta1′ βa = tuple Δ=1 component. -/
theorem w18Delta1TupleA'_of_tuple (h : w18Delta1TuplePrimeA) :
    w18MidTupleDelta1A'_f := h

/-- Delta1′ βb = tuple Δ=1 component. -/
theorem w18Delta1TupleB'_of_tuple (h : w18Delta1TuplePrimeB) :
    w18MidTupleDelta1B'_f := h

/-- **Headline (checker′)**: `w8FitExc` modulo exactly
`w18ExactSumCoreR_cpf` (A1-redo native, §4), the six Checker′ cores
(`w18MidTupleGapA'_f/WindowA'/Delta1A'`, `...B'`), and `w17DeltaWindowQ`.
`w18Delta1QD` is discharged by §5; `w18StepGap` by integrated `w20StepGap`. -/
theorem w21_w8FitExc_of_cores (hliftcore : w18ExactSumCoreR_cpf)
    (hgapA : w18MidTupleGapA'_f) (hwinA : w18MidTupleWindowA'_f)
    (hdelA : w18MidTupleDelta1A'_f)
    (hgapB : w18MidTupleGapB'_f) (hwinB : w18MidTupleWindowB'_f)
    (hdelB : w18MidTupleDelta1B'_f)
    (hwindowQ : w17DeltaWindowQ) : w8FitExc :=
  w12_w8FitExc (w15_w12StepCost53_of_decomp
    (w18ResidualDecomp_of_checkerprime_f hliftcore hgapA hwinA hdelA
      hgapB hwinB hdelB hwindowQ))

/-- **Headline (checker′, final form, wave18_19)**: `w8FitExc` modulo
`w18ExactSumCoreR_cpf` (native, §4), `w17DeltaWindowQ`, and the four
components of §11 (GAP-REPLAY Gap1000′, B-MID′, WINDOW-GRID′,
Delta1Tuple′ — math proofs in wave18_14 + wave18_19_windowgrid_math).
`w18Delta1QD` discharged by §5; `w18StepGap` by integrated `w20StepGap`. -/
theorem w21_w8FitExc_of_checkerprime_f (hliftcore : w18ExactSumCoreR_cpf)
    (hgap1000A : w18Gap1000PrimeA) (hbmidA : w18BMIDPrimeA)
    (hwinA : w18WindowGridPrimeA) (hdelA : w18Delta1TuplePrimeA)
    (hgap1000B : w18Gap1000PrimeB) (hbmidB : w18BMIDPrimeB)
    (hwinB : w18WindowGridPrimeB) (hdelB : w18Delta1TuplePrimeB)
    (hwindowQ : w17DeltaWindowQ) : w8FitExc :=
  w21_w8FitExc_of_cores hliftcore
    (w18MidTupleGapA'_f_of_components hgap1000A hbmidA)
    (w18MidTupleWindowA'_f_of_grid hwinA)
    (w18Delta1TupleA'_of_tuple hdelA)
    (w18MidTupleGapB'_f_of_components hgap1000B hbmidB)
    (w18MidTupleWindowB'_f_of_grid hwinB)
    (w18Delta1TupleB'_of_tuple hdelB)
    hwindowQ

end Erdos470
