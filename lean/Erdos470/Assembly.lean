import Erdos470.Regime2
import Erdos470.T4
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Wave-5 item 5b (scratch, #09): conditional assembly skeleton

Conditional versions of `Main.main_lemma` / `Main.no_odd_weird` with every
residual step as a *named hypothesis*, over the integrated modules
(`Regime2.RegimeII_mainLemma`, `Fringe.excess_decomp`, `Sigma`).
Fully proved: every theorem here takes its open inputs
as arguments.  Imports are restricted to modules with no hole dependency
for the theorems used (`Regime2`'s single hole is `centre_hypothesis`,
which is replicated here as a hypothesis, never applied).

Residual hypotheses remaining (see `wave5_09_assembly.md`):

* `hRegimeI`    — Regime I assembly for `E ≥ 24` (conclusion in the
  `RegimeII_mainLemma` excess shape `ExcessReprN (M*q)`).
* `hcentre`     — `Regime2.centre_hypothesis` statement verbatim (incl.
  `hE : dnat M * q ≤ cap M`, `ht : 88 ≤ cap M - dnat M * q`).
* `hT4`         — Regime II, `E < M` leaf (target T4).
* `hSmallT`     — Regime II, `E ≥ M` but `cap M - dnat M * q < 88` leaf
  (centre inapplicable: any valid `A` satisfies `A ≥ 88`, wave-3 #02).
* `htiny`       — `E ≤ 22` (Main's `hE22` bound, in ℤ-repr `2M-(q+1)d`).
* `hbase`       — odd abundant `N` with `≤ 3` distinct prime factors ⟹ pp.
* `hdup`        — repeated-prime transition: `A` odd deficient, `p ∣ A`
  prime, `A*p` abundant ⟹ `A*p` pp.  This is the formal content of the
  `j ≥ 2` branch of 05 §4: there the identity `I(M₀)(q+1)/q = I(M₀q)`
  does NOT hold (`q ∣ M₀`), so `Main Lemma γ` (which requires `q ∤ M`)
  does not literally apply.  Flagged, not hidden.

Proved outright here: the excess↔pseudoperfect bridge, parity of `E`
(`Odd q ⟹ Even E`, closing the `E = 23` hole for odd `q`), the regime
dichotomy, the scaling/`expansion_step` lemma (05 Lemma 1.1, in fact for
every multiplier `k ≥ 1`), perfect ⟹ pp, the small-sumset lemmas
`6 = 1+5`, `18 = 1+3+5+9`, `18 = 7+11`, and the strong induction itself.
-/
namespace Erdos470

open Finset

/-- Excess representation in the exact conclusion shape of
`RegimeII_mainLemma` (`∃ T ⊆ N.properDivisors, ∑ (t:ℤ) = σ(N) - 2N`). -/
def ExcessReprN (N : ℕ) : Prop :=
  ∃ T : Finset ℕ, T ⊆ N.properDivisors ∧
    (∑ t ∈ T, (t : ℤ)) = (sigma N : ℤ) - 2 * (N : ℤ)

/-- **Regime II** in the `centre_hypothesis` shape: every prime divisor `≥ 29`. -/
def RegimeII (M : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p

/-- **Regime I**: some prime divisor `≤ 23`. -/
def RegimeI (M : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ≤ 23

theorem prime_ge29_of_not_le23 {p : ℕ} (hp : p.Prime) (h : ¬ p ≤ 23) : 29 ≤ p := by
  by_contra hlt
  have hlt' : p < 29 := by omega
  have h24 : 24 ≤ p := by omega
  interval_cases p <;> revert hp <;> decide

/-- Regime I / Regime II dichotomy (any `M`; primes in `24..28` do not exist). -/
theorem regimeI_or_regimeII (M : ℕ) : RegimeI M ∨ RegimeII M := by
  by_cases h : RegimeI M
  · exact Or.inl h
  · right
    intro p hp hpdvd
    apply prime_ge29_of_not_le23 hp
    intro hp23
    exact h ⟨p, hp, hpdvd, hp23⟩

/-- Excess representation ⟹ pseudoperfect, by complementation in the
proper-divisor finset (`∑ proper = cap N = σ(N) - N`). -/
theorem pseudoperfect_of_excessReprN {N : ℕ} (h : ExcessReprN N) : Pseudoperfect N := by
  obtain ⟨T, hT, hsum⟩ := h
  refine ⟨N.properDivisors \ T, ?_, ?_⟩
  · intro d hd
    exact Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp hd).1
  · have hTz : ((∑ t ∈ T, t : ℕ) : ℤ) = (sigma N : ℤ) - 2 * (N : ℤ) := by
      push_cast
      exact hsum
    have hcapz : (cap N : ℤ) = (sigma N : ℤ) - (N : ℤ) := by
      unfold cap
      rw [Nat.cast_sub (sigma_ge_self N)]
    have hsd := Finset.sum_sdiff (f := fun x : ℕ => x) hT
    have hcap := sum_properDivisors N
    have hsumN : (∑ d ∈ N.properDivisors \ T, d) = N := by
      have hz : ((∑ d ∈ N.properDivisors \ T, d : ℕ) : ℤ) = (N : ℤ) := by
        have hcast : ((∑ d ∈ N.properDivisors \ T, d : ℕ) : ℤ) + ((∑ t ∈ T, t : ℕ) : ℤ)
            = (cap N : ℤ) := by exact_mod_cast (by omega : (∑ d ∈ N.properDivisors \ T, d) + (∑ t ∈ T, t) = cap N)
        rw [hTz, hcapz] at hcast
        push_cast at hcast ⊢
        linarith
      exact_mod_cast hz
    exact hsumN

/-- The excess `E(Mq)` in Main's ℤ-repr equals `σ(Mq) - 2Mq`
(`Fringe.excess_decomp`, commutativity of the product only). -/
theorem excessInt_eq {M q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M) :
    (2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M) =
      (sigma (M * q) : ℤ) - 2 * ((M * q : ℕ) : ℤ) := by
  have h := (excess_decomp M q hq hqn).1
  linear_combination -h

/-- For odd `q`, `E(Mq)` is even: `σ(Mq) = σ(M)(q+1)` with `q+1` even.
This closes the `E = 23` hole between `E ≤ 22` and `E ≥ 24` (odd `q` is the
odd-`N` regime; `Main.tiny_pair_excess` likewise carries `Odd q`). -/
theorem even_excessInt {M q : ℕ} (hq : q.Prime) (hqodd : Odd q) (hqn : ¬ q ∣ M) :
    Even (2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M) := by
  rw [excessInt_eq hq hqn]
  have hs : Even ((sigma (M * q) : ℤ)) := by
    obtain ⟨k, hk⟩ := hqodd
    have hkZ : (q : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    refine ⟨(sigma M : ℤ) * ((k : ℤ) + 1), ?_⟩
    have hmul : sigma (M * q) = sigma M * (q + 1) := sigma_mul_of_not_dvd hq hqn
    rw [hmul]
    push_cast
    rw [hkZ]
    ring
  exact hs.sub (even_two_mul _)

/-- Admissibility forces `1 < M`: at `M = 1`, `I(1) = 1 ≤ 2q/(q+1)` for prime `q`. -/
theorem one_lt_of_admissible {M q : ℕ} (hq : q.Prime) (hM0 : 0 < M)
    (hIlo : (2 * q : ℚ) / (q + 1) < I M) : 1 < M := by
  rcases Nat.lt_or_ge M 2 with h | h
  · interval_cases M
    simp only [I, sigma_one] at hIlo
    norm_num at hIlo
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.two_le
    have hpos : (0 : ℚ) < (q : ℚ) + 1 := by positivity
    have hlt := (div_lt_iff₀ hpos).mp hIlo
    linarith
  · omega

/-- `E ≥ M` (in ℤ) converts to `dnat M * q ≤ cap M` (in ℕ), the `hE`
hypothesis of `centre_hypothesis` / `low` of `RegimeII_mainLemma`. -/
theorem dnat_mul_le_cap_of_excess_ge {M q : ℕ} (hd : 0 < deficiency M)
    (hge : (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M) :
    dnat M * q ≤ cap M := by
  have hiff : deficiency M * (q : ℤ) ≤ (sigma M : ℤ) - (M : ℤ) := by
    apply (excess_ge_M_iff M q).mp
    have hcomm : (2 * (M : ℤ) - deficiency M * ((q : ℤ) + 1)) =
        (2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M) := by ring
    rw [hcomm]
    exact hge
  have hdZ := dnat_cast M hd
  have hcapz : (cap M : ℤ) = (sigma M : ℤ) - (M : ℤ) := by
    unfold cap
    rw [Nat.cast_sub (sigma_ge_self M)]
  have hz : ((dnat M * q : ℕ) : ℤ) ≤ (cap M : ℤ) := by
    push_cast
    rw [hdZ, hcapz]
    exact hiff
  exact_mod_cast hz

/-! ## (1) Conditional assembly of the Main Lemma -/

/-- **Conditional Main Lemma.** Given the Regime-I assembly (`hRegimeI`,
`E ≥ 24`), the centre statement (`hcentre`, verbatim `centre_hypothesis`
including `ht : 88 ≤ cap - dq` and `hE : dq ≤ cap`), the Regime-II `E < M`
leaf (`hT4`), the Regime-II small-`t` leaf (`hSmallT`: `E ≥ M` but
`cap - dq < 88`, where no centre `A` can exist since `A ≥ 88` is necessary),
and the tiny leaf (`htiny`, Main's `E ≤ 22` bound in `2M-(q+1)d` ℤ-repr),
every admissible pair (`Main.main_lemma` shape plus `Odd q`, the odd-`N`
regime) has `M*q` pseudoperfect.

Case split: `E ≤ 22` tiny; else `E ≥ 24` (parity) and Regime I/II; in
Regime II, `E < M` (T4) vs `E ≥ M`, where `t = cap - dq ≥ 88` goes through
the proved `RegimeII_mainLemma` and `t < 88` is `hSmallT`. -/
theorem main_lemma_of_regimes
    (hRegimeI : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeI M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M → ExcessReprN (M * q))
    (hcentre : ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
      (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime →
      (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
      88 ≤ cap M - dnat M * q →
      ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
        A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q)
    (hT4 : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) →
      Pseudoperfect (M * q))
    (hSmallT : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      cap M - dnat M * q < 88 → Pseudoperfect (M * q))
    (htiny : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M ≤ 22 →
      Pseudoperfect (M * q))
    (M q : ℕ) (hq : q.Prime) (hqn : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M)
    (hM : Odd M) (hdef : 0 < deficiency M)
    (hIlo : (2 * q : ℚ) / (q + 1) < I M) (hIhi : I M < 2) :
    Pseudoperfect (M * q) := by
  have hM1 : 1 < M := one_lt_of_admissible hq hM0 hIlo
  by_cases htinyCase : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M ≤ 22
  · exact htiny M q hq hqn hqodd hM0 hM hdef hIlo hIhi htinyCase
  · have hE24 : (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M := by
      obtain ⟨k, hk⟩ := even_excessInt hq hqodd hqn
      omega
    rcases regimeI_or_regimeII M with hRI | hRII
    · exact pseudoperfect_of_excessReprN
        (hRegimeI M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRI hE24)
    · by_cases hEM : (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M
      · have hdqle : dnat M * q ≤ cap M := dnat_mul_le_cap_of_excess_ge hdef hEM
        by_cases ht88 : 88 ≤ cap M - dnat M * q
        · obtain ⟨A, hc, hA1, hA2⟩ := hcentre M q hM1 hM hdef hRII hq hIlo hdqle ht88
          have hdpos : 0 < dnat M := by
            have hdZ := dnat_cast M hdef
            have hz : (0 : ℤ) < (dnat M : ℤ) := by rw [hdZ]; exact hdef
            exact_mod_cast hz
          have hA' : cap M - dnat M * q ≤ cap M - A := by omega
          have hreg := RegimeII_mainLemma hM1 hq hqn hq.two_le hdpos A hc hdqle hA2 hA'
          exact pseudoperfect_of_excessReprN hreg
        · have ht88' : cap M - dnat M * q < 88 := by omega
          exact hSmallT M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRII hEM ht88'
      · have hEM' : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) := by omega
        exact hT4 M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRII hEM'

/-- **Wave-14 pp-slot variant** of `main_lemma_of_regimes`: the centre
slot is replaced by a direct pseudoperfectness leaf (`hcentrePP`), because
`Regime2.centre_hypothesis` (ht88 form) is FALSE on GEND instances
(wave13#03). Supplied by `w14_pp_of_w13_or_GEND` (`H5Restructure.lean`)
from `w13CentreTopJ'` + `w13GENDdirect`. -/
theorem main_lemma_of_regimes_pp
    (hRegimeI : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeI M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M → ExcessReprN (M * q))
    (hcentrePP : ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
      (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime → ¬ q ∣ M →
      (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
      88 ≤ cap M - dnat M * q → Pseudoperfect (M * q))
    (hT4 : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) →
      Pseudoperfect (M * q))
    (hSmallT : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      cap M - dnat M * q < 88 → Pseudoperfect (M * q))
    (htiny : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M ≤ 22 →
      Pseudoperfect (M * q))
    (M q : ℕ) (hq : q.Prime) (hqn : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M)
    (hM : Odd M) (hdef : 0 < deficiency M)
    (hIlo : (2 * q : ℚ) / (q + 1) < I M) (hIhi : I M < 2) :
    Pseudoperfect (M * q) := by
  have hM1 : 1 < M := one_lt_of_admissible hq hM0 hIlo
  by_cases htinyCase : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M ≤ 22
  · exact htiny M q hq hqn hqodd hM0 hM hdef hIlo hIhi htinyCase
  · have hE24 : (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M := by
      obtain ⟨k, hk⟩ := even_excessInt hq hqodd hqn
      omega
    rcases regimeI_or_regimeII M with hRI | hRII
    · exact pseudoperfect_of_excessReprN
        (hRegimeI M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRI hE24)
    · by_cases hEM : (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M
      · have hdqle : dnat M * q ≤ cap M := dnat_mul_le_cap_of_excess_ge hdef hEM
        by_cases ht88 : 88 ≤ cap M - dnat M * q
        · exact hcentrePP M q hM1 hM hdef hRII hq hqn hIlo hdqle ht88
        · have ht88' : cap M - dnat M * q < 88 := by omega
          exact hSmallT M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRII hEM ht88'
      · have hEM' : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) := by omega
        exact hT4 M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRII hEM'


/-! ## (2) The reduction `Main Lemma ⟹ no odd weird` (05 §4) -/

/-- **Scaling (05 Lemma 1.1), proved for every multiplier** `k ≥ 1`:
`A` pseudoperfect ⟹ `A*k` pseudoperfect, witnessed by `k` times the
proper-divisor subset.  (No coprimality needed.) -/
theorem pseudoperfect_mul_right {A k : ℕ} (hk : 0 < k) (h : Pseudoperfect A) :
    Pseudoperfect (A * k) := by
  obtain ⟨S, hS, hsum⟩ := h
  refine ⟨S.image (fun t => k * t), ?_, ?_⟩
  · intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hdvd, hlt⟩ := hS t ht
    constructor
    · have h1 : k * t ∣ k * A := Nat.mul_dvd_mul_left k hdvd
      rwa [Nat.mul_comm k A] at h1
    · have h2 : k * t < k * A := (Nat.mul_lt_mul_left hk).mpr hlt
      rwa [Nat.mul_comm k A] at h2
  · have hsumA : (∑ t ∈ S, t) = A := hsum
    have himg : (∑ d ∈ S.image (fun t => k * t), d) = k * (∑ t ∈ S, t) := by
      rw [Finset.sum_image (fun x _ y _ hxy => Nat.mul_left_cancel hk hxy),
        ← Finset.mul_sum]
    show (∑ d ∈ S.image (fun t => k * t), d) = A * k
    rw [himg, hsumA, Nat.mul_comm]

/-- The `expansion_step` of 05 §4 as a proved lemma (prime multiplier). -/
theorem expansion_step {A p : ℕ} (hp : p.Prime) (h : Pseudoperfect A) :
    Pseudoperfect (A * p) := pseudoperfect_mul_right hp.pos h

/-- A perfect number is pseudoperfect (take all proper divisors). -/
theorem pseudoperfect_of_perfect {A : ℕ} (_hA : 0 < A) (hperf : sigma A = 2 * A) :
    Pseudoperfect A := by
  refine ⟨A.properDivisors, ?_, ?_⟩
  · intro d hd
    exact Nat.mem_properDivisors.mp hd
  · show (∑ d ∈ A.properDivisors, d) = A
    rw [sum_properDivisors]
    unfold cap
    omega

/-- **Strong-induction core of 05 §4.** Peel one prime factor `p` of the odd
abundant `N`, `N = A*p`, `A < N`:
abundant `A` ⟹ IH + scaling; perfect `A` ⟹ pp + scaling; deficient `A` with
`p ∤ A` ⟹ Main Lemma hypothesis (window from `N` abundant via
`σ(A*p) = (p+1)σ(A)`); deficient `A` with `p ∣ A` ⟹ the named transition
hypothesis `hdup` (the `j ≥ 2` branch of 05 §4, where `γ` does not apply);
`≤ 3` distinct prime factors ⟹ `hbase`. -/
theorem pp_of_odd_abundant_of_mainLemma
    (hmain : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q))
    (hbase : ∀ (N : ℕ), Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) →
      N.primeFactors.card ≤ 3 → Pseudoperfect N)
    (hdup : ∀ (A p : ℕ), Odd A → 0 < A → p.Prime → p ∣ A →
      0 < deficiency A → (2 * ((A * p : ℕ) : ℤ)) < (sigma (A * p) : ℤ) →
      Pseudoperfect (A * p)) :
    ∀ (N : ℕ), Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) → Pseudoperfect N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hOdd hab
    by_cases hcard : N.primeFactors.card ≤ 3
    · exact hbase N hOdd hab hcard
    · have hN0 : 0 < N := by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h
          simp [sigma] at hab
        · exact h
      have hNne1 : N ≠ 1 := by
        intro h
        subst h
        simp at hab
      obtain ⟨p, hpP, hpdvd⟩ := Nat.exists_prime_and_dvd hNne1
      have hp : p.Prime := hpP
      set A := N / p with hAdef
      have hAp : A * p = N := Nat.div_mul_cancel hpdvd
      have hA0 : 0 < A := Nat.div_pos (Nat.le_of_dvd hN0 hpdvd) hp.pos
      have hAlt : A < N := by
        have hle : A * 2 ≤ A * p := Nat.mul_le_mul_left A hp.two_le
        omega
      have hAN : A ∣ N := ⟨p, hAp.symm⟩
      have hOddA : Odd A := by
        rcases Nat.even_or_odd A with he | ho
        · exfalso
          have h2N : 2 ∣ N := dvd_trans (even_iff_two_dvd.mp he) hAN
          obtain ⟨u, hu⟩ := h2N
          obtain ⟨v, hv⟩ := hOdd
          omega
        · exact ho
      have habAp : (2 * ((A * p : ℕ) : ℤ)) < (sigma (A * p) : ℤ) := by
        rw [hAp]; exact hab
      have habApN : 2 * (A * p) < sigma (A * p) := by exact_mod_cast habAp
      rcases lt_trichotomy (sigma A : ℤ) (2 * (A : ℤ)) with hlt | heq | hgt
      · -- `A` deficient
        have hdefA : 0 < deficiency A := by unfold deficiency; linarith
        by_cases hpdvdA : p ∣ A
        · have hpp := hdup A p hOddA hA0 hp hpdvdA hdefA habAp
          rwa [hAp] at hpp
        · have hIhi : I A < 2 := by
            have hltN : sigma A < 2 * A := by exact_mod_cast hlt
            unfold I
            rw [div_lt_iff₀ (by exact_mod_cast hA0 : (0 : ℚ) < (A : ℚ))]
            exact_mod_cast hltN
          have hIlo : (2 * p : ℚ) / (p + 1) < I A := by
            have hσAp := sigma_mul_of_not_dvd hp hpdvdA
            have habQ : (2 * (A : ℚ) * (p : ℚ)) < (sigma A : ℚ) * ((p : ℚ) + 1) := by
              have h1 : 2 * ((A * p : ℕ) : ℚ) < ((sigma (A * p) : ℕ) : ℚ) := by
                exact_mod_cast habApN
              rw [hσAp] at h1
              push_cast at h1
              linarith
            unfold I
            rw [div_lt_iff₀ (by positivity : (0 : ℚ) < (p : ℚ) + 1),
              div_mul_eq_mul_div,
              lt_div_iff₀ (by exact_mod_cast hA0 : (0 : ℚ) < (A : ℚ))]
            linarith
          have hpp := hmain A p hp hpdvdA hA0 hOddA hdefA hIlo hIhi
          rwa [hAp] at hpp
      · -- `A` perfect
        have hperfN : sigma A = 2 * A := by exact_mod_cast heq
        have hpp := pseudoperfect_mul_right hp.pos
          (pseudoperfect_of_perfect hA0 hperfN)
        rwa [hAp] at hpp
      · -- `A` abundant: induction hypothesis + scaling
        have hppA := ih A hAlt hOddA hgt
        have hpp := pseudoperfect_mul_right hp.pos hppA
        rwa [hAp] at hpp

/-- **`no_odd_weird_of_mainLemma`**: the Main Lemma (hypothesis, exact
`Main.main_lemma` shape), the `k ≤ 3` base (hypothesis), and the
repeated-prime transition (hypothesis `hdup`, see header) imply no odd
weird number, by strong induction on `N`.  The expansion step is proved
(`expansion_step`), not hypothesized. -/
theorem no_odd_weird_of_mainLemma
    (hmain : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q))
    (hbase : ∀ (N : ℕ), Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) →
      N.primeFactors.card ≤ 3 → Pseudoperfect N)
    (hdup : ∀ (A p : ℕ), Odd A → 0 < A → p.Prime → p ∣ A →
      0 < deficiency A → (2 * ((A * p : ℕ) : ℤ)) < (sigma (A * p) : ℤ) →
      Pseudoperfect (A * p))
    (n : ℕ) (hn : Odd n) (hw : Weird n) : False :=
  hw.1 (pp_of_odd_abundant_of_mainLemma hmain hbase hdup n hn hw.2)

/-! ## (3) Tiny representability: `6 = 1+5`, `18 = 1+3+5+9`, `18 = 7+11` -/

theorem mem_sumset_of_subset {N v : ℕ} {T : Finset ℕ} (hT : T ⊆ N.properDivisors)
    (hsum : (∑ t ∈ T, t) = v) : v ∈ Sumset N.properDivisors := ⟨T, hT, hsum⟩

/-- `6 = 1 + 5`: if `5 ∣ N` and `5 < N`, then `6 ∈ Σ(properDivisors N)`. -/
theorem six_mem_sumset {N : ℕ} (h5 : 5 ∣ N) (h5N : 5 < N) :
    6 ∈ Sumset N.properDivisors := by
  refine mem_sumset_of_subset (T := {1, 5}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨one_dvd N, by omega⟩
    · exact ⟨h5, h5N⟩
  · decide

/-- `18 = 1 + 3 + 5 + 9`: if `3, 5, 9 ∣ N` and `9 < N`, then
`18 ∈ Σ(properDivisors N)`. -/
theorem eighteen_mem_sumset {N : ℕ} (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h9 : 9 ∣ N)
    (h9N : 9 < N) : 18 ∈ Sumset N.properDivisors := by
  refine mem_sumset_of_subset (T := {1, 3, 5, 9}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨one_dvd N, by omega⟩
    · exact ⟨h3, by omega⟩
    · exact ⟨h5, by omega⟩
    · exact ⟨h9, h9N⟩
  · decide

/-- `18 = 7 + 11`: if `7, 11 ∣ N` and `11 < N`, then
`18 ∈ Σ(properDivisors N)`. -/
theorem eighteen_mem_sumset' {N : ℕ} (h7 : 7 ∣ N) (h11 : 11 ∣ N) (h11N : 11 < N) :
    18 ∈ Sumset N.properDivisors := by
  refine mem_sumset_of_subset (T := {7, 11}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨h7, by omega⟩
    · exact ⟨h11, h11N⟩
  · decide

/-- Excess `6` with `5 ∣ N` (proper) ⟹ pseudoperfect. -/
theorem pseudoperfect_of_excess_eq_six {N : ℕ}
    (hE : (sigma N : ℤ) - 2 * (N : ℤ) = 6) (h5 : 5 ∣ N) (h5N : 5 < N) :
    Pseudoperfect N := by
  obtain ⟨T, hT, hsumN⟩ := six_mem_sumset h5 h5N
  refine pseudoperfect_of_excessReprN ⟨T, hT, ?_⟩
  have h6 : (∑ t ∈ T, (t : ℤ)) = 6 := by
    have hcast : ((∑ t ∈ T, t : ℕ) : ℤ) = 6 := by exact_mod_cast hsumN
    push_cast at hcast
    exact hcast
  rw [h6, hE]

/-- Excess `18` with `3,5,9 ∣ N` (proper) ⟹ pseudoperfect. -/
theorem pseudoperfect_of_excess_eq_eighteen {N : ℕ}
    (hE : (sigma N : ℤ) - 2 * (N : ℤ) = 18) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (h9 : 9 ∣ N) (h9N : 9 < N) : Pseudoperfect N := by
  obtain ⟨T, hT, hsumN⟩ := eighteen_mem_sumset h3 h5 h9 h9N
  refine pseudoperfect_of_excessReprN ⟨T, hT, ?_⟩
  have h18 : (∑ t ∈ T, (t : ℤ)) = 18 := by
    have hcast : ((∑ t ∈ T, t : ℕ) : ℤ) = 18 := by exact_mod_cast hsumN
    push_cast at hcast
    exact hcast
  rw [h18, hE]

/-- Excess `18` with `7,11 ∣ N` (proper) ⟹ pseudoperfect. -/
theorem pseudoperfect_of_excess_eq_eighteen' {N : ℕ}
    (hE : (sigma N : ℤ) - 2 * (N : ℤ) = 18) (h7 : 7 ∣ N) (h11 : 11 ∣ N)
    (h11N : 11 < N) : Pseudoperfect N := by
  obtain ⟨T, hT, hsumN⟩ := eighteen_mem_sumset' h7 h11 h11N
  refine pseudoperfect_of_excessReprN ⟨T, hT, ?_⟩
  have h18 : (∑ t ∈ T, (t : ℤ)) = 18 := by
    have hcast : ((∑ t ∈ T, t : ℕ) : ℤ) = 18 := by exact_mod_cast hsumN
    push_cast at hcast
    exact hcast
  rw [h18, hE]

/-- Pair form (`N = M*q`, excess in Main's `2M-(q+1)d` repr): `E = 6` and
`5 ∣ M*q` proper ⟹ `M*q` pseudoperfect. -/
theorem pseudoperfect_Mq_of_excess_six {M q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hE : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6)
    (h5 : 5 ∣ M * q) (h5N : 5 < M * q) : Pseudoperfect (M * q) :=
  pseudoperfect_of_excess_eq_six (by rw [← excessInt_eq hq hqn]; exact hE) h5 h5N

/-- Pair form: `E = 18` and `3,5,9 ∣ M*q` proper ⟹ `M*q` pseudoperfect. -/
theorem pseudoperfect_Mq_of_excess_eighteen {M q : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ M)
    (hE : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18)
    (h3 : 3 ∣ M * q) (h5 : 5 ∣ M * q) (h9 : 9 ∣ M * q) (h9N : 9 < M * q) :
    Pseudoperfect (M * q) :=
  pseudoperfect_of_excess_eq_eighteen (by rw [← excessInt_eq hq hqn]; exact hE)
    h3 h5 h9 h9N

/- Axiom audit (coordinator, pre-transplant): all 8 printed theorems standard-3 only. -/

end Erdos470
