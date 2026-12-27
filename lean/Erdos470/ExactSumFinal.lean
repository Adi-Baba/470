import Erdos470.StepCost53e
import Erdos470.StepCost53h0
import Mathlib.Tactic

/-!
# Wave18-13 (H2 Phase-8, claim A redo): ONE reconciled `w18ExactSumCoreR`

Math companion: `wave18_13_exactsum_final.md` (same directory).
Reconciles wave18_04 (A1, assembly-native restatement + proof modulo (★)),
wave18_11 prosecution (support invariant A-MSET, K-split F2, add `1≤i`),
and wave18_05 (A2, abstract CoreR + necessity counterexamples).

**UNCOMPILED if dual gate closed at delivery** (see .md §6 for gate status
and rerun commands). Imports only `StepCost53e`/`StepCost53h0` chains
(oleans present; `StepCost53h26` deliberately not imported).

Contents:
- `w18ExactSumCoreR`: THE final statement — assembly-native, `K=53` both
  β branches, `276<D`, explicit `1≤D.factorization p`, explicit support
  antecedent `∃r∈suppA, r∉suppd` (`suppA∖suppd≠∅`).
  ⚠ Same name as the (different) defs in `wave18_04_restated.lean` and
  `wave18_05_exactsum_lean.lean`: do not import all three together.
- `w18_mset_betaA/B`: A-MSET discharge at call sites (product bound
  `∏(PVβ∖{p})≥3003`, `d<12p≤732`; `Nat.prod_primeFactors_dvd` +
  `Finset.prod_dvd_prod_of_subset`). Least-certain proofs here; isolated
  so they can be swapped for hypotheses without touching the def/skeleton.
- `w17ExactSumLiftSmallSigma_of_coreR`: sufficiency for the headline
  assembly (wave18_04 skeleton + `1≤i`/`supp` discharge).
- `w18_w8FitExc_of_coreR`: headline modulo exactly CoreR, MidCheckerA/B,
  StepGap, Delta1QD, DeltaWindowQ (53e-level; h26 `w20StepGap` discharge
  is a one-line swap once h26 olean exists, cf. wave18_05).
- Exclusions: shape/support antecedents fail at the three
  counterexamples (`A=d=1,p=3,i=2` twice; CE1 `i=6`; CE2 `4997,19,3,3`).
- `w18_abstract_large_p_counterexample`: NEW — A2's abstract form
  (even +`1≤i`+supp) is FALSE for large primes `p>51051`
  (`A=51051,d=3,i=1`); the native restriction `p∣Mq` is essential.
-/

namespace Erdos470

open Finset

/-- **Final reconciled exact-sum core** (assembly-native; see .md §1).
`K=53` in both β branches (βb assembly weakens `53⇒51`); explicit
`1≤D.factorization p` and explicit support invariant
`∃r∈supp(w8Cofactor (Mq) p), r∉supp(w8Cofactor D p)`. -/
def w18ExactSumCoreR : Prop :=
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
pattern `StepCost53e.lean:132`). -/
theorem w18_one_le_factorization_of_dvd {D p : ℕ} (hp : p.Prime)
    (hD0 : D ≠ 0) (hpD : p ∣ D) : 1 ≤ D.factorization p :=
  hp.factorization_pos_of_dvd hD0 hpD

/-- A-MSET discharge, βa branch: at admissible call-site data some βa prime
outside `p` divides `A` but not `d`. Suppose instead
`suppA⊆suppd`; then `∏_{r∈PVa∖{p}}r ∣ ∏_{r∈suppd}r ∣ d`
(`Finset.prod_dvd_prod_of_subset`, `Nat.prod_primeFactors_dvd`), so
`3003≤∏_{PVa∖{p}}≤d<12p≤732`, contradiction. -/
theorem w18_mset_betaA {M q D p : ℕ} (hadm : w606Adm M q)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M)
    (hD : D ∈ (M * q).properDivisors) (hp : p.Prime) (hpD : p ∣ D)
    (hdlt : w8Cofactor D p < 12 * p) :
    ∃ r : ℕ, r ∈ (w8Cofactor (M * q) p).primeFactors ∧
      r ∉ (w8Cofactor D p).primeFactors := by
  have hadm0 := hadm
  obtain ⟨hq, -, -, hM0, hModd, -, -, -⟩ := hadm
  have hMq0 : M * q ≠ 0 := mul_ne_zero (by omega) hq.ne_zero
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
  have hD0 : D ≠ 0 := by
    intro hDz
    subst hDz
    have h0Mq : M * q = 0 := by simpa using hDdvd
    exact hMq0 h0Mq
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
      (({3, 7, 11, 13, 17} ∪ {q} : Finset ℕ).erase p) := by
    rw [w20_supp_cofactor hp hMq0, hsuppMq]
  have hp61 : p ≤ 61 := by
    have hpMq : p ∈ (M * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpD hDdvd, hMq0⟩
    rw [hsuppMq, Finset.mem_union] at hpMq
    rcases hpMq with h | h
    · have hle : ∀ x ∈ ({3, 7, 11, 13, 17} : Finset ℕ), x ≤ 17 := by decide
      exact le_trans (hle p h) (by norm_num)
    · have hpq : p = q := by simpa using h
      subst hpq
      have hqmem : p ∈ w12QsA := w20_q_mem_betaA hadm0 hpmax hβ
      have hle : ∀ x ∈ w12QsA, x ≤ 61 := by decide
      exact hle p hqmem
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

/-- A-MSET discharge, βb branch (identical argument;
`∏_{PVb∖{p}}≥10659≥3003`, `q∈w12QsB` gives `p≤29≤61`). -/
theorem w18_mset_betaB {M q D p : ℕ} (hadm : w606Adm M q)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M)
    (hD : D ∈ (M * q).properDivisors) (hp : p.Prime) (hpD : p ∣ D)
    (hdlt : w8Cofactor D p < 12 * p) :
    ∃ r : ℕ, r ∈ (w8Cofactor (M * q) p).primeFactors ∧
      r ∉ (w8Cofactor D p).primeFactors := by
  have hadm0 := hadm
  obtain ⟨hq, -, -, hM0, hModd, -, -, -⟩ := hadm
  have hMq0 : M * q ≠ 0 := mul_ne_zero (by omega) hq.ne_zero
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
  have hD0 : D ≠ 0 := by
    intro hDz
    subst hDz
    have h0Mq : M * q = 0 := by simpa using hDdvd
    exact hMq0 h0Mq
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
      (({3, 11, 17, 19, 23} ∪ {q} : Finset ℕ).erase p) := by
    rw [w20_supp_cofactor hp hMq0, hsuppMq]
  have hp61 : p ≤ 61 := by
    have hpMq : p ∈ (M * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpD hDdvd, hMq0⟩
    rw [hsuppMq, Finset.mem_union] at hpMq
    rcases hpMq with h | h
    · have hle : ∀ x ∈ ({3, 11, 17, 19, 23} : Finset ℕ), x ≤ 23 := by decide
      exact le_trans (hle p h) (by norm_num)
    · have hpq : p = q := by simpa using h
      subst hpq
      have hqmem : p ∈ w12QsB := w20_q_mem_betaB hadm0 hpmax hβ
      have hle : ∀ x ∈ w12QsB, x ≤ 61 := by decide
      exact hle p hqmem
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

/-- Sufficiency: the final core discharges `w17ExactSumLiftSmallSigma`
(βb: hypothesis `<2D+51` weakened to `<2D+53`, conclusion `2D+53`
weakened to `2D+51`). Skeleton of `wave18_04_restated.lean`, with the
`1≤i` and support antecedents discharged above. -/
theorem w17ExactSumLiftSmallSigma_of_coreR (hcore : w18ExactSumCoreR) :
    w17ExactSumLiftSmallSigma := by
  constructor
  · intro M q hadm hpmax hβ D hD _h47 h276 hlift hσlt
    obtain ⟨p, hp, hpD, hdlt⟩ := hlift
    have hD0 : D ≠ 0 := by omega
    have h1le : 1 ≤ D.factorization p :=
      w18_one_le_factorization_of_dvd hp hD0 hpD
    have hsupp := w18_mset_betaA hadm hpmax hβ hD hp hpD hdlt
    exact ⟨p, hp, hpD, hdlt,
      hcore.1 M q hadm hpmax hβ D hD h276 p hp hpD hdlt h1le hsupp hσlt⟩
  · intro M q hadm hpmax hβ D hD _h47 h276 hlift hσlt
    obtain ⟨p, hp, hpD, hdlt⟩ := hlift
    have hD0 : D ≠ 0 := by omega
    have h1le : 1 ≤ D.factorization p :=
      w18_one_le_factorization_of_dvd hp hD0 hpD
    have hsupp := w18_mset_betaB hadm hpmax hβ hD hp hpD hdlt
    have hc := hcore.2 M q hadm hpmax hβ D hD h276 p hp hpD hdlt h1le hsupp
      (by omega)
    exact ⟨p, hp, hpD, hdlt, by omega⟩

/-- Headline modulo exactly: final `w18ExactSumCoreR`, `w16MidCheckerA`,
`w16MidCheckerB`, `w18StepGap`, `w18Delta1QD`, `w17DeltaWindowQ`
(`w18_w8FitExc_of_gap` with the core replaced; `w18StepGap` discharged
by integrated `w20StepGap` in h26 once that olean exists). -/
theorem w18_w8FitExc_of_coreR (hliftcore : w18ExactSumCoreR)
    (hmidA : w16MidCheckerA) (hmidB : w16MidCheckerB)
    (hstepgap : w18StepGap) (hdelta1q : w18Delta1QD)
    (hwindowQ : w17DeltaWindowQ) : w8FitExc :=
  w17_w8FitExc_of_components (w17ExactSumLiftSmallSigma_of_coreR hliftcore)
    hmidA hmidB (w16StepDataExistence_of_gap hstepgap)
    (w16Delta1SquareExclusion_of_q hdelta1q) hwindowQ

/-- Abstract β-shape fails at `A=1, p=3` for every `j` (excludes the
original CE at `i=2` and CE1 at `i=6`). Proof as in wave18_05. -/
theorem w18final_shape_false_at_1_3 :
    ¬ ((∃ j : ℕ, 51051 ∣ (1 : ℕ) * 3 ^ j) ∨
      (∃ j : ℕ, 2206413 ∣ (1 : ℕ) * 3 ^ j)) := by
  rintro (⟨j, hj⟩ | ⟨j, hj⟩)
  · have h7 : (7 : ℕ) ∣ 3 ^ j := by
      have h2 := dvd_trans (by norm_num : (7 : ℕ) ∣ 51051) hj
      simpa using h2
    have h73 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) h7
    norm_num at h73
  · have h11 : (11 : ℕ) ∣ 3 ^ j := by
      have h2 := dvd_trans (by norm_num : (11 : ℕ) ∣ 2206413) hj
      simpa using h2
    have h113 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 11) h11
    norm_num at h113

/-- Support antecedent fails at `A=1` (`primeFactors 1 = ∅`):
second exclusion of the `i=2` CE, load-bearing exclusion of CE1. -/
theorem w18final_supp_false_at_1 :
    ¬ ∃ r : ℕ, r ∈ (1 : ℕ).primeFactors ∧ r ∉ (1 : ℕ).primeFactors := by
  simp

/-- First exclusion of the original CE: `276 < 1*3^2` is false
(`D'=9≤276`). Combined with `w18final_supp_false_at_1`: excluded twice. -/
theorem w18final_excludes_i2_twice :
    ¬ (276 < (1 : ℕ) * 3 ^ 2) ∧
    ¬ ∃ r : ℕ, r ∈ (1 : ℕ).primeFactors ∧ r ∉ (1 : ℕ).primeFactors :=
  ⟨by norm_num, w18final_supp_false_at_1⟩

/-- Abstract β-shape fails at CE2 (`A=4997=19·263, p=3`):
`7∣51051` and `11∣2206413`, neither divides `4997·3^j`. -/
theorem w18final_shape_false_CE2 :
    ¬ ((∃ j : ℕ, 51051 ∣ 4997 * 3 ^ j) ∨
      (∃ j : ℕ, 2206413 ∣ 4997 * 3 ^ j)) := by
  rintro (⟨j, hj⟩ | ⟨j, hj⟩)
  · have h7 : (7 : ℕ) ∣ 4997 * 3 ^ j :=
      dvd_trans (by norm_num : (7 : ℕ) ∣ 51051) hj
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp h7 with h | h
    · norm_num at h
    · have h73 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) h
      norm_num at h73
  · have h11 : (11 : ℕ) ∣ 4997 * 3 ^ j :=
      dvd_trans (by norm_num : (11 : ℕ) ∣ 2206413) hj
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 11)).mp h11 with h | h
    · norm_num at h
    · have h113 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 11) h
      norm_num at h113

/-- `sigma 51051 = 96768` (`4·8·12·14·18`), by multiplicativity over
`51051=3·7·11·13·17` (kernel `decide` on all of `51051` hits maxRecDepth). -/
theorem w18_sigma_51051 : sigma 51051 = 96768 := by
  rw [show (51051 : ℕ) = 3 * 7 * 11 * 13 * 17 from by norm_num,
    sigma_mul_of_coprime (by decide), sigma_mul_of_coprime (by decide),
    sigma_mul_of_coprime (by decide), sigma_mul_of_coprime (by decide)]
  norm_num [show sigma 3 = 4 from by decide, show sigma 7 = 8 from by decide,
    show sigma 11 = 12 from by decide, show sigma 13 = 14 from by decide,
    show sigma 17 = 18 from by decide]

/-- `Psi_{51051}(4)=4`: divisors `<4` of `51051` are `1,3`. -/
theorem w18_Psi_51051_four : Psi 51051 (3 * 1 + 1) = 4 := by
  have hfilt : (51051).divisors.filter (fun e => e ≤ 3) = {1, 3} := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, -⟩, hle⟩
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
      have hcases : e = 1 ∨ e = 2 ∨ e = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact Or.inl rfl
      · norm_num at hdvd
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h := Psi_eq_sum_filter 51051 3
  rw [show (3 : ℕ) * 1 + 1 = 3 + 1 from by norm_num, h, hfilt]
  decide

/-- **New refutation of the abstract (A,d,p,i) form** (wave18_05 CoreR,
even augmented with `1≤i` and `suppA∖suppd≠∅`): for every prime
`p>51051`, `A=51051, d=3, i=1` satisfies all abstract antecedents
(incl. `σ(3p)=4p+4<6p+53`, shape at `j=0`, support via `7`) but the
exact sum is `4p+96768<6p+53`. Hence `p≤61` (native `p∣Mq`) cannot be
dropped. Quantified over all such `p`: no trial division needed. -/
theorem w18_abstract_large_p_counterexample {p : ℕ} (hp : p.Prime)
    (hpgt : 51051 < p) :
    ¬ (2 * (3 * p) + 53 ≤
      p * Psi 51051 (3 * 1 + 1) + Psi 51051 (3 * p + 1)) := by
  have hPsi_le : Psi 51051 (3 * p + 1) ≤ sigma 51051 := by
    rw [Psi_eq_sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e _ _ => Nat.zero_le _)
  rw [w18_Psi_51051_four]
  have hsig : sigma 51051 = 96768 := w18_sigma_51051
  intro hle
  omega

end Erdos470
/- Axiom audit (agent wave18_13/18 axioms_out): standard-3 only. -/
