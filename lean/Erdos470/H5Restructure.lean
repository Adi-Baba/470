import Erdos470.Final
import Erdos470.GendCentre
import Mathlib.Tactic

/-!
W14-A scratch (wave14_01): capstone H5 restructure adapters.

Integrated inputs (unchanged):
* `Final.w8CentreTopJ` / `Final.w8_centreRegime2_of_topJ` (the proof
  skeleton copied below; the task brief's `w8_hTopJ_of_centre_topj` is
  this theorem — grep of `Final.lean` shows no other H5 consumer).
* `GendCentre.w13GENDend`, `GendCentre.w13CentreTopJ'`,
  `GendCentre.w13GENDdirect`.

New in this file:
1. `w14CentreTopJ2` — `w13CentreTopJ'` with ONE inserted antecedent
   `(hint : ∀ p, p.Prime → p ∣ M → p < q)` (the INT / `q > pmax(M)`
   clause, expressed exactly as `w606PmaxLE23`/`hpmax` are expressed in
   Discharge/Final: a ∀ over prime divisors, since there is no `pmax`
   function in the integrated tree).
2. Centre adapters (skeleton copied from `w8_centreRegime2_of_topJ`):
   `w14CentreNG` (the `¬GENDend`-restricted ∀-shape centre conclusion),
   pointwise centre lemmas from `w13CentreTopJ'` and from
   `w14CentreTopJ2`.
3. GEND leaf: `w14_pp_of_dq_mem` (`dnat M * q ∈ Σ(M.properDivisors)`
   ⟹ `Pseudoperfect (M * q)`, via `Sumset.compl` + integrated
   `pseudoperfect_Mq_of_small_t`, i.e. the Lemma-4 complement trick of
   `RegimeII_mainLemma`/`excess_repr_of_complement`) and
   `w14_pp_of_GENDdirect`.
4. Combined restructured centre leaf at the `Pseudoperfect` level
   (case split `GENDend` / `¬GENDend`): `w14_pp_of_centreNG_or_GEND`,
   `w14_pp_of_w13_or_GEND` (no INT antecedent on the conclusion),
   `w14_pp_of_w14INT_or_GEND` (INT antecedent, from `w14CentreTopJ2`).

NOTE (honesty): `w606CentreRegime2` itself (unrestricted centre
∀-shape) is NOT proved from `w13CentreTopJ' + w13GENDdirect`, and
cannot be: on GEND instances with small `q` the centre conclusion is
false (W13-C, Thm F1/F2), while `w13GENDdirect` gives the point
membership `dq ∈ Σ(M)`, which closes `Pseudoperfect (M*q)` directly
without any centre interval. The restructure therefore replaces the
centre ∀-shape by the pp-shaped leaf (4) at the Assembly call site.
-/

namespace Erdos470

open Finset

/-! ## 1. INT-amended repaired H5 (`w14CentreTopJ2`) -/

/-- **INT-amended repaired H5**: `w13CentreTopJ'` (GendCentre.lean:133-152)
with the single inserted antecedent
`(hint : ∀ p : ℕ, p.Prime → p ∣ M → p < q)` immediately before
`¬ w13GENDend M`.  This is the coordinator amendment requested in the
W14-A brief (W13-D: B1(pmax) emergence also fails without `q > pmax`).
`pmax` has no function definition in the integrated tree; the ∀-form
matches `w606PmaxLE23` (Discharge.lean:43). -/
def w14CentreTopJ2 : Prop :=
  ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
    (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime →
    (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
    88 ≤ cap M - dnat M * q →
    (∀ p : ℕ, p.Prime → p ∣ M → p < q) → ¬ w13GENDend M →
    ∃ (A X J PJ PJ1 : ℕ) (S : Finset ℕ),
      M ≠ 0 ∧ (∀ p ∈ S, p.Prime ∧ p ∣ M) ∧
      Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
        ⊆ Sumset (divisorBatchLE M X) ∧
      2 * A ≤ ∑ s ∈ divisorBatchLE M X, s ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ PJ →
        D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1) ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ < D → D ≤ PJ1 →
        (∀ T ∈ S.powersetCard J, (∏ p ∈ T, p) < D) ∧
        D + 2 * A ≤ E S J
          + (∑ T ∈ (S.powersetCard (J + 1)).filter
              (fun T => (∏ p ∈ T, p) ≤ PJ), ∏ p ∈ T, p) + 1) ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ1 < D →
        D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1) ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q

/-- The unamended integrated repaired H5 ⟹ the INT-amended one
(extra antecedent only weakens the ∀-statement; the INT clause is
supplied at the application site). -/
theorem w14CentreTopJ2_of_w13CentreTopJ' (hC : w13CentreTopJ') :
    w14CentreTopJ2 := by
  intro M q h1M hOdd hdef hpmin hq hIlo hdqcap ht88 _hint hNG
  exact hC M q h1M hOdd hdef hpmin hq hIlo hdqcap ht88 hNG

/-! ## 2. Centre adapters (skeleton of `w8_centreRegime2_of_topJ`) -/

/-- `¬GENDend`-restricted ∀-shape centre conclusion (the honest
replacement for the `w606CentreRegime2` slot of
`w8_centreRegime2_of_topJ` when the hypothesis is `w13CentreTopJ'`):
same binder list as `w606CentreRegime2` plus `¬ w13GENDend M`. -/
def w14CentreNG : Prop :=
  ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
    (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime →
    (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
    88 ≤ cap M - dnat M * q → ¬ w13GENDend M →
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q

/-- Pointwise centre from integrated `w13CentreTopJ'` under `¬GENDend`
(proof skeleton copied from `Final.w8_centreRegime2_of_topJ`). -/
theorem w14_exists_centre_of_w13CentreTopJ' (hC : w13CentreTopJ')
    {M q : ℕ} (h1M : 1 < M) (hOdd : Odd M) (hdef : 0 < deficiency M)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) (hq : q.Prime)
    (hIlo : (2 * q : ℚ) / (q + 1) < I M) (hdqcap : dnat M * q ≤ cap M)
    (ht88 : 88 ≤ cap M - dnat M * q) (hNG : ¬ w13GENDend M) :
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q := by
  obtain ⟨A, X, J, PJ, PJ1, S, hM0, hS, hseed, hA2, hsmall, hbridge, hchain,
    hsize1, hsize2⟩ :=
    hC M q h1M hOdd hdef hpmin hq hIlo hdqcap ht88 hNG
  exact centre_of_topScale_growth_J_bridge hM0 hS hseed hA2 hsmall hbridge
    hchain hsize1 hsize2 hdqcap

/-- Pointwise centre from INT-amended `w14CentreTopJ2` under INT +
`¬GENDend` (same copied skeleton). -/
theorem w14_exists_centre_of_w14CentreTopJ2 (hC : w14CentreTopJ2)
    {M q : ℕ} (h1M : 1 < M) (hOdd : Odd M) (hdef : 0 < deficiency M)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) (hq : q.Prime)
    (hIlo : (2 * q : ℚ) / (q + 1) < I M) (hdqcap : dnat M * q ≤ cap M)
    (ht88 : 88 ≤ cap M - dnat M * q)
    (hint : ∀ p : ℕ, p.Prime → p ∣ M → p < q) (hNG : ¬ w13GENDend M) :
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q := by
  obtain ⟨A, X, J, PJ, PJ1, S, hM0, hS, hseed, hA2, hsmall, hbridge, hchain,
    hsize1, hsize2⟩ :=
    hC M q h1M hOdd hdef hpmin hq hIlo hdqcap ht88 hint hNG
  exact centre_of_topScale_growth_J_bridge hM0 hS hseed hA2 hsmall hbridge
    hchain hsize1 hsize2 hdqcap

/-- ∀-shape adapter: integrated `w13CentreTopJ'` ⟹ `w14CentreNG`. -/
theorem w14_centreNG_of_w13CentreTopJ' (hC : w13CentreTopJ') :
    w14CentreNG := by
  intro M q h1M hOdd hdef hpmin hq hIlo hdqcap ht88 hNG
  exact w14_exists_centre_of_w13CentreTopJ' hC h1M hOdd hdef hpmin hq hIlo
    hdqcap ht88 hNG

/-! ## 3. GEND leaf: point membership ⟹ pseudoperfect (complement trick) -/

/-- **Complement-trick leaf**: if `dq = dnat M * q ∈ Σ(M.properDivisors)`
(and `dq ≤ cap M`), then `M * q` is pseudoperfect.  Proof: complement
in `Σ(M.properDivisors)` (`Sumset.compl`, total `cap M` by
`sum_properDivisors`) gives `cap M - dq ∈ Σ(M.properDivisors)`, and
integrated `pseudoperfect_Mq_of_small_t` (TinyLeaves; the pointwise
Lemma-4 trick via `excess_repr_of_complement`, witness `insert M S`)
closes.  No centre interval is used. -/
theorem w14_pp_of_dq_mem {M q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (h1M : 1 < M) (hdef : 0 < deficiency M) (hdq : dnat M * q ≤ cap M)
    (hmem : dnat M * q ∈ Sumset M.properDivisors) :
    Pseudoperfect (M * q) := by
  have hcompl : cap M - dnat M * q ∈ Sumset M.properDivisors := by
    have h := Sumset.compl hmem
    rwa [sum_properDivisors] at h
  exact pseudoperfect_Mq_of_small_t hq hqn (by omega) hdef hdq rfl hcompl

/-- **GEND direct leaf**: integrated `w13GENDdirect` (point membership
on GEND instances) ⟹ `Pseudoperfect (M * q)`.  Extra hypothesis vs
`w13GENDdirect`: `¬ q ∣ M` (needed by the complement trick; it is an
Assembly admissibility hypothesis at every call site). -/
theorem w14_pp_of_GENDdirect (hG : w13GENDdirect)
    {M q : ℕ} (h1M : 1 < M) (hOdd : Odd M) (hdef : 0 < deficiency M)
    (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hIlo : (2 * q : ℚ) / (q + 1) < I M) (hdq : dnat M * q ≤ cap M)
    (hGEND : w13GENDend M) :
    Pseudoperfect (M * q) :=
  w14_pp_of_dq_mem hq hqn h1M hdef hdq
    (hG M q h1M hOdd hdef hq hIlo hdq hGEND)

/-! ## 4. Combined restructured centre leaf (pp-shaped) -/

/-- Centre existential ⟹ pp, via integrated `RegimeII_mainLemma`
(the exact conversion used in `Assembly.main_lemma_of_regimes`). -/
theorem w14_pp_of_centre {M q : ℕ} (h1M : 1 < M) (hq : q.Prime)
    (hqn : ¬ q ∣ M) (hdef : 0 < deficiency M) (hdq : dnat M * q ≤ cap M)
    (hcentre : ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q) :
    Pseudoperfect (M * q) := by
  obtain ⟨A, hc, _hA1, hA2⟩ := hcentre
  have hdpos : 0 < dnat M := by
    have hdZ := dnat_cast M hdef
    have hz : (0 : ℤ) < (dnat M : ℤ) := by rw [hdZ]; exact hdef
    exact_mod_cast hz
  have hA' : cap M - dnat M * q ≤ cap M - A := by omega
  have hreg := RegimeII_mainLemma h1M hq hqn hq.two_le hdpos A hc hdq hA2 hA'
  exact pseudoperfect_of_excessReprN hreg

/-- **Restructured centre leaf (¬GEND branch hypothesis form)**:
`w14CentreNG + w13GENDdirect` ⟹ pp on every centre-antecedent pair
(case split on `w13GENDend M`).  This is the pp-shaped replacement for
the `hcentreR2 : w606CentreRegime2` argument of
`w606_main_lemma_of_regimes_with_regime2_centre`. -/
theorem w14_pp_of_centreNG_or_GEND (hC : w14CentreNG) (hG : w13GENDdirect) :
    ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
      (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime → ¬ q ∣ M →
      (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
      88 ≤ cap M - dnat M * q → Pseudoperfect (M * q) := by
  intro M q h1M hOdd hdef hpmin hq hqn hIlo hdqcap ht88
  by_cases hGEND : w13GENDend M
  · exact w14_pp_of_GENDdirect hG h1M hOdd hdef hq hqn hIlo hdqcap hGEND
  · exact w14_pp_of_centre h1M hq hqn hdef hdqcap
      (hC M q h1M hOdd hdef hpmin hq hIlo hdqcap ht88 hGEND)

/-- **Restructured centre leaf from integrated repairs**: integrated
`w13CentreTopJ' + w13GENDdirect` ⟹ pp on every centre-antecedent pair.
No INT antecedent on the conclusion (INT is only needed to *discharge*
H5, W13-D; see `wave14_01_h5restructure.md`). -/
theorem w14_pp_of_w13_or_GEND (hC : w13CentreTopJ') (hG : w13GENDdirect) :
    ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
      (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime → ¬ q ∣ M →
      (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
      88 ≤ cap M - dnat M * q → Pseudoperfect (M * q) :=
  w14_pp_of_centreNG_or_GEND (w14_centreNG_of_w13CentreTopJ' hC) hG

/-- **INT-shaped restructured centre leaf**: INT-amended
`w14CentreTopJ2 + w13GENDdirect` ⟹ pp on centre-antecedent pairs
satisfying INT.  If the coordinator adopts the INT amendment, the
`¬INT` case at the Assembly call site is a separate remaining leaf
(see surgery list in `wave14_01_h5restructure.md`, item S4). -/
theorem w14_pp_of_w14INT_or_GEND (hC : w14CentreTopJ2) (hG : w13GENDdirect) :
    ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
      (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime → ¬ q ∣ M →
      (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
      88 ≤ cap M - dnat M * q →
      (∀ p : ℕ, p.Prime → p ∣ M → p < q) → Pseudoperfect (M * q) := by
  intro M q h1M hOdd hdef hpmin hq hqn hIlo hdqcap ht88 hint
  by_cases hGEND : w13GENDend M
  · exact w14_pp_of_GENDdirect hG h1M hOdd hdef hq hqn hIlo hdqcap hGEND
  · exact w14_pp_of_centre h1M hq hqn hdef hdqcap
      (w14_exists_centre_of_w14CentreTopJ2 hC h1M hOdd hdef hpmin hq hIlo
        hdqcap ht88 hint hGEND)

/-- **⚠ HYPOTHESIS `hG` IS FALSE (wave17#03):** `w13GENDdirect` is refuted
(parametric digit-hole families); this composed capstone is therefore
undischargeable as stated and must be re-pointed to the mixed-form GEND
leaf at H5-target time. The implication itself remains valid (ex falso
hypothesis). Prefer `Final.w14_no_odd_weird_of_all` (pp-leaf hypothesis).

**Composed capstone (wave-14 surgery stage 3)**: Final's
`w14_no_odd_weird_of_all` (pp-slot H5′) with the leaf supplied from
`w13CentreTopJ'` + `w13GENDdirect`. Replaces the deprecated v2 capstone
whose `w8CentreTopJ` hypothesis is false on GEND instances. -/
theorem w14_no_odd_weird_of_H5' (hC : w13CentreTopJ') (hG : w13GENDdirect)
    (hBaseEnum : w8BaseEnum) (hFitExc : w8FitExc) (hFit : w8FitMain)
    (hT2b : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → ¬ w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q))
    (hT4Char : w8T4Char) (hSmallTPres : w8SmallTPres)
    (hL42 : w606Lemma42RE) (hTinyRes : w8TinyResidual)
    (hFamCond : w8FamCond) (hPowGe4 : w7PowGe4)
    (n : ℕ) (hn : Odd n) (hw : Weird n) : False :=
  w14_no_odd_weird_of_all hBaseEnum hFitExc hFit hT2b
    (w14_pp_of_w13_or_GEND hC hG) hT4Char hSmallTPres hL42 hTinyRes
    hFamCond hPowGe4 n hn hw

end Erdos470

-- Axiom audit (expected: standard-3 only for every entry).
/- Axiom audit (agent wave14_01): all 10 theorems standard-3 only. -/
