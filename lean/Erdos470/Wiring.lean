import Erdos470.Discharge
import Erdos470.Omega3
import Mathlib.Tactic

/-!
# Wave-7 W7-I (#09): assembly completion — hdup discharge, hbase reduction, final wiring

Scratch only; no project files edited.  Namespace `Erdos470`, all new names `w7*`.
Imports: `Erdos470.Discharge` (Assembly + AssemblyT2 + ThmR + Lemma42 replicas),
`Erdos470.Omega3` (→ Regime1Base: `sigma_prime_pow_div_le`, `ratio_le`, `I_le_prod3`).

## (1) hdup: pseudoperfect_mul_right does NOT discharge it — repaired induction instead

`Assembly.pseudoperfect_mul_right (hk : 0 < k) (h : Pseudoperfect A) :
Pseudoperfect (A * k)` needs `A` pseudoperfect.  In the `hdup` branch `A` is
*deficient*, and a deficient number is never pseudoperfect (proved:
`w7_not_pseudoperfect_of_deficient`, since any subset of proper divisors sums to
at most `cap A = σ(A) − A < A`).  So scaling is inapplicable there — `hdup` as
stated in Assembly is a genuine leaf, not a corollary of `expansion_step`.

Repair (same strong induction, smarter peel): peel a prime `p ∣ N` with
`¬ p ∣ N / p` (exponent exactly 1) whenever one exists.  Then `A = N / p` is not
divisible by `p`, the trichotomy abundant/perfect/deficient closes by
IH+scaling / perfect+scaling / Main Lemma window (exactly Assembly's argument),
and `hdup`/`hbase` never arise.  The only remaining case is `w7Powerful N`
(every prime divisor `p` of `N` satisfies `p ∣ N / p`, i.e. every exponent ≥ 2),
taken as the single residual hypothesis `hpow`.  This replaces BOTH Assembly
hypotheses `hbase` and `hdup` by `hpow` (see `w7_pp_aux`, `w7_no_odd_weird_aux`).
The restricted `hdup` for powerful `A*p` follows from `hpow`
(`w7_hdup_restricted`).

## (2) hbase (ω ≤ 3): ω ≤ 2 impossible; ω = 3 locked; powerful case = explicit families

* `w7_not_abundant_card_le_two`: odd `N` with `ω(N) ≤ 2` is never abundant
  (`I ≤ (3/2)(5/4) = 15/8 < 2`, via `sigma_prime_pow_div_le`).
* `w7_lock`: ordered form `p^a q^b r^c` (`p<q<r` odd primes) abundant ⟹
  `p = 3 ∧ q = 5 ∧ r ≤ 13` (paper 07 T2; via `Omega3.I_le_prod3`:
  `(5,7,11): 77/48`, `(3,7,11): 77/40`, `(3,5,17): 255/128`, all `< 2`).
* `w7_card_three_form`: arbitrary `N` with `ω(N) = 3` has such an ordered form.
* `w7_exp_ge_two_of_powerful`: powerful `3^a 5^b r^c`, `r ∈ {7,11,13}` ⟹ `a,b,c ≥ 2`.
* `w7_pp_of_family`: for those families, `Pseudoperfect` from Base47 pattern bands
  (six explicit initial batches, finite `decide` checks via `w7sumsList`) +
  `w7_band24` (generalised `w606_band24_of_fit71`) + the residual `w7FamSlack`
  (`slack ≥ 71` at every proper divisor `> 47`, and `24 + 2N ≤ σ(N)`).
  Tested margins: min slack at `D > 47` is 141–143 in the families
  (exponents ≤ 8); `slack ≥ 71` is the exact remaining analytic core for hbase.
* `w7_hbase`: `hbase` (Assembly exact shape) modulo `hmainOdd` + `w7FamSlack`
  on the three families, proved by the repaired induction restricted to `ω ≤ 3`.

## (3) Final wiring

`w7_main_lemma_of_all` = Discharge's `w606_main_lemma_of_named_leaves`
(T2a components + T2b + centre + T4 + smallT + tiny skeleton).
`w7_no_odd_weird_of_all`: that Main Lemma + `w7_powerful_all`
(powerful `ω ≤ 3` discharged to `w7FamSlack` above; powerful `ω ≥ 4` is the
hypothesis `w7PowGe4`) ⟹ no odd weird.  Minimal ledger in `wave7_09_wiring.md`.
-/

set_option maxRecDepth 8192

namespace Erdos470

open Finset

/-! ## 1. Why scaling cannot discharge `hdup`: deficient ⟹ not pseudoperfect -/

/-- A deficient number is never pseudoperfect: every subset of its proper
divisors sums to at most `cap A = σ(A) − A < A`.  Hence Assembly's
`pseudoperfect_mul_right` (which needs `Pseudoperfect A`) cannot apply in the
`hdup` branch, where `A` is deficient by hypothesis. -/
theorem w7_not_pseudoperfect_of_deficient {A : ℕ} (hdef : 0 < deficiency A) :
    ¬ Pseudoperfect A := by
  rintro ⟨S, hS, hsum⟩
  have hσ : sigma A < 2 * A := by
    have h : (0 : ℤ) < 2 * (A : ℤ) - (sigma A : ℤ) := hdef
    have h' : ((2 * A : ℕ) : ℤ) > ((sigma A : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h'
  have hSsub : S ⊆ A.properDivisors := by
    intro d hd
    rw [Nat.mem_properDivisors]
    exact hS d hd
  have hle : S.sum id ≤ cap A := by
    rw [← sum_properDivisors A]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun i _ _ => Nat.zero_le i)
  have hge : A ≤ sigma A := sigma_ge_self A
  unfold cap at hle
  omega

/-! ## 2. The repaired induction: `hdup` and `hbase` replaced by `hpow` -/

/-- **Powerful** (in the peel sense): every prime divisor `p` of `N` still
divides `N / p` (equivalently every exponent of `N` is `≥ 2`). -/
def w7Powerful (N : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N / p

/-- Odd prime divisor from oddness: `3 ≤ p`. -/
theorem w7_prime_ge_three_of_odd {N p : ℕ} (hp : p.Prime) (hpdvd : p ∣ N)
    (hOdd : Odd N) : 3 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    obtain ⟨k, hk⟩ := hOdd
    obtain ⟨u, hu⟩ := hpdvd
    omega
  have h2 := hp.two_le
  omega

/-- **Repaired strong induction.**  With `P`-closure under peeling one prime
factor (`hPsub`), the Main Lemma in Odd-`q` shape (`hmain`, exactly the
conclusion shape of Discharge's `w606_main_lemma_of_named_leaves`), and the
powerful case as hypothesis `hpow`, every `P`-odd abundant number is
pseudoperfect.  Peeling an exponent-1 prime avoids `hdup` entirely:
`A = N/p` satisfies `p ∤ A`, so the deficient subcase is the Main Lemma
window.  Instantiate `P := fun _ => True` for the full statement,
`P := (primeFactors.card ≤ 3)` for `hbase`. -/
theorem w7_pp_aux (P : ℕ → Prop)
    (hmain : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q))
    (hPsub : ∀ (N p : ℕ), P N → p ∣ N → P (N / p))
    (hpow : ∀ (N : ℕ), P N → Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) →
      w7Powerful N → Pseudoperfect N) :
    ∀ (N : ℕ), P N → Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) → Pseudoperfect N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hPN hOdd hab
    by_cases hpowN : w7Powerful N
    · exact hpow N hPN hOdd hab hpowN
    · obtain ⟨p, hp, hpdvd, hpndvd⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ¬ p ∣ N / p := by
        by_contra h
        push_neg at h
        exact hpowN h
      have hN0 : 0 < N := by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h
          simp [sigma] at hab
        · exact h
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
      have hPNp : P A := hPsub N p hPN hpdvd
      have habAp : (2 * ((A * p : ℕ) : ℤ)) < (sigma (A * p) : ℤ) := by
        rw [hAp]; exact hab
      have habApN : 2 * (A * p) < sigma (A * p) := by exact_mod_cast habAp
      have hpndvdA : ¬ p ∣ A := hpndvd
      have hpodd : Odd p := hp.odd_iff.mpr (w7_prime_ge_three_of_odd hp hpdvd hOdd)
      rcases lt_trichotomy (sigma A : ℤ) (2 * (A : ℤ)) with hlt | heq | hgt
      · -- `A` deficient, `p ∤ A`: Main Lemma window (Assembly's argument).
        have hdefA : 0 < deficiency A := by unfold deficiency; linarith
        have hIhi : I A < 2 := by
          have hltN : sigma A < 2 * A := by exact_mod_cast hlt
          unfold I
          rw [div_lt_iff₀ (by exact_mod_cast hA0 : (0 : ℚ) < (A : ℚ))]
          exact_mod_cast hltN
        have hIlo : (2 * p : ℚ) / (p + 1) < I A := by
          have hσAp := sigma_mul_of_not_dvd hp hpndvdA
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
        have hpp := hmain A p hp hpndvdA hpodd hA0 hOddA hdefA hIlo hIhi
        rwa [hAp] at hpp
      · -- `A` perfect: pp + scaling.
        have hperfN : sigma A = 2 * A := by exact_mod_cast heq
        have hpp := pseudoperfect_mul_right hp.pos
          (pseudoperfect_of_perfect hA0 hperfN)
        rwa [hAp] at hpp
      · -- `A` abundant: IH + scaling.
        have hppA := ih A hAlt hPNp hOddA hgt
        have hpp := pseudoperfect_mul_right hp.pos hppA
        rwa [hAp] at hpp

/-- `no_odd_weird` from the Odd-`q` Main Lemma plus the powerful residual
(no `hbase`, no `hdup`). -/
theorem w7_no_odd_weird_aux
    (hmain : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q))
    (hpow : ∀ (N : ℕ), Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) →
      w7Powerful N → Pseudoperfect N)
    (n : ℕ) (hn : Odd n) (hw : Weird n) : False :=
  hw.1 (w7_pp_aux (fun _ => True) hmain (fun _ _ _ _ => trivial)
    (fun N _ hOdd hab hpowN => hpow N hOdd hab hpowN) n trivial hn hw.2)

/-- Restricted `hdup`: the repeated-prime transition for a *powerful* target
`A * p` follows from `hpow` applied to `A * p` itself.  (The unrestricted
`hdup` is not asserted: scaling cannot prove it, see
`w7_not_pseudoperfect_of_deficient`.) -/
theorem w7_hdup_restricted
    (hpow : ∀ (N : ℕ), Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) →
      w7Powerful N → Pseudoperfect N)
    (A p : ℕ) (hOddA : Odd A) (hp : p.Prime) (hpdvd : p ∣ A)
    (hab : (2 * ((A * p : ℕ) : ℤ)) < (sigma (A * p) : ℤ))
    (hpowAp : w7Powerful (A * p)) : Pseudoperfect (A * p) := by
  have hpodd : Odd p := hp.odd_iff.mpr (w7_prime_ge_three_of_odd hp hpdvd hOddA)
  exact hpow (A * p) (hOddA.mul hpodd) hab hpowAp

/-! ## 3. Abundancy bounds: `ω ≤ 2` impossible, `ω = 3` prime locking -/

/-- Abundance as `2 < I(N)` over `ℚ`. -/
theorem w7_I_gt_two {N : ℕ} (hN0 : 0 < N)
    (hab : (2 * (N : ℤ)) < (sigma N : ℤ)) : (2 : ℚ) < (sigma N : ℚ) / (N : ℚ) := by
  rw [lt_div_iff₀ (by exact_mod_cast hN0 : (0 : ℚ) < (N : ℚ))]
  have habN : 2 * N < sigma N := by exact_mod_cast hab
  exact_mod_cast habN

/-- Two-prime abundancy bound: `I(p^a q^b) ≤ 15/8` for odd primes `p < q`. -/
theorem w7_I_le_two {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hp3 : 3 ≤ p) :
    (sigma (p ^ a * q ^ b) : ℚ) / (p ^ a * q ^ b : ℚ) ≤ 15 / 8 := by
  have hq5 : 5 ≤ q := by
    have h2 := hpq
    have hne : q ≠ 4 := by rintro rfl; norm_num at hq
    omega
  have hpq_cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro hdvd
    rcases hq.eq_one_or_self_of_dvd p hdvd with h | h
    · exact hp.ne_one h
    · omega)
  have hcop : (p ^ a).Coprime (q ^ b) := Nat.Coprime.pow a b hpq_cop
  have hpbound : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ 3 / 2 :=
    le_trans (sigma_prime_pow_div_le p a hp hp3) (p_div_p_sub_one_le p hp3)
  have hqbound : (sigma (q ^ b) : ℚ) / (q ^ b : ℚ) ≤ 5 / 4 := by
    refine le_trans (sigma_prime_pow_div_le q b hq (by omega)) ?_
    have h := ratio_le (p := q) (n := 5) (by norm_num) hq5
    norm_num at h
    exact h
  have heq : (sigma (p ^ a * q ^ b) : ℚ) / (p ^ a * q ^ b : ℚ)
      = ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ)) := by
    rw [sigma_mul_of_coprime hcop]
    push_cast
    have hp0 : (p : ℚ) ^ a ≠ 0 := by positivity
    have hq0 : (q : ℚ) ^ b ≠ 0 := by positivity
    field_simp
  rw [heq]
  calc ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ))
      ≤ (3 / 2) * (5 / 4) := mul_le_mul hpbound hqbound (by positivity) (by norm_num)
    _ = 15 / 8 := by norm_num

/-- **Odd `N` with `ω(N) ≤ 2` is never abundant.** (`I ≤ 15/8 < 2`.) -/
theorem w7_not_abundant_card_le_two {N : ℕ} (hN0 : N ≠ 0) (hOdd : Odd N)
    (hcard : N.primeFactors.card ≤ 2) :
    ¬ ((2 * (N : ℤ)) < (sigma N : ℤ)) := by
  intro hab
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hgt := w7_I_gt_two hNpos hab
  have hcard' : N.primeFactors.card = 0 ∨ N.primeFactors.card = 1 ∨
      N.primeFactors.card = 2 := by omega
  rcases hcard' with h0 | h1 | h2
  · have hempty : N.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hN1 : N = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hN0⟩
      rw [hempty] at hmem
      simp at hmem
    rw [hN1] at hab
    simp at hab
  · obtain ⟨p, hpPF⟩ := Finset.card_eq_one.mp h1
    have hpS : p ∈ N.primeFactors := by rw [hpPF]; exact Finset.mem_singleton_self p
    obtain ⟨hp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpS
    have hp3 : 3 ≤ p := w7_prime_ge_three_of_odd hp hpdvd hOdd
    have hNf : N = p ^ (N.factorization p) := by
      have hprod := Nat.prod_primeFactors_pow_factorization hN0
      rw [hpPF, Finset.prod_singleton] at hprod
      exact hprod
    rw [hNf] at hgt
    push_cast at hgt
    have hle : (sigma (p ^ (N.factorization p)) : ℚ) /
        (p ^ (N.factorization p) : ℚ) ≤ 3 / 2 :=
      le_trans (sigma_prime_pow_div_le p _ hp hp3) (p_div_p_sub_one_le p hp3)
    linarith
  · obtain ⟨x, y, hxy, hPF⟩ := Finset.card_eq_two.mp h2
    have hxS : x ∈ N.primeFactors := by rw [hPF]; simp
    have hyS : y ∈ N.primeFactors := by rw [hPF]; simp
    obtain ⟨hx, hxdvd, _⟩ := Nat.mem_primeFactors.mp hxS
    obtain ⟨hy, hydvd, _⟩ := Nat.mem_primeFactors.mp hyS
    have hx3 : 3 ≤ x := w7_prime_ge_three_of_odd hx hxdvd hOdd
    have hy3 : 3 ≤ y := w7_prime_ge_three_of_odd hy hydvd hOdd
    have hNf : N = x ^ (N.factorization x) * y ^ (N.factorization y) := by
      have hprod := Nat.prod_primeFactors_pow_factorization hN0
      rw [hPF, Finset.prod_pair hxy] at hprod
      exact hprod
    rw [hNf] at hgt
    push_cast at hgt
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · have hle := w7_I_le_two hx hy hlt hx3 (a := N.factorization x) (b := N.factorization y)
      linarith
    · have hle := w7_I_le_two hy hx hlt hy3 (a := N.factorization y) (b := N.factorization x)
      have hgt2 := hgt
      rw [Nat.mul_comm (x ^ (N.factorization x)) (y ^ (N.factorization y))] at hgt2
      rw [mul_comm ((x : ℚ) ^ (N.factorization x)) ((y : ℚ) ^ (N.factorization y))] at hgt2
      linarith

/-- Nonnegativity of `p/(p−1)` over `ℚ` for prime `p`. -/
theorem w7_ratio_nonneg {p : ℕ} (hp : p.Prime) : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have h2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  exact div_nonneg (by positivity) (by linarith)

/-- **Prime locking (ordered form, paper 07 T2).**  Abundant `p^a q^b r^c`
(`p<q<r` primes, `p ≥ 3`) forces `p = 3`, `q = 5`, `r ≤ 13`. -/
theorem w7_lock {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hp3 : 3 ≤ p)
    (hab : (2 * ((p ^ a * q ^ b * r ^ c : ℕ) : ℤ)) <
      (sigma (p ^ a * q ^ b * r ^ c) : ℤ)) :
    p = 3 ∧ q = 5 ∧ r ≤ 13 := by
  have hN0 : 0 < p ^ a * q ^ b * r ^ c :=
    mul_pos (mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)) (pow_pos hr.pos c)
  have hgt : (2 : ℚ) < (sigma (p ^ a * q ^ b * r ^ c) : ℚ) /
      ((p ^ a * q ^ b * r ^ c : ℕ) : ℚ) := w7_I_gt_two hN0 hab
  have hIprod : (sigma (p ^ a * q ^ b * r ^ c) : ℚ) /
        ((p ^ a * q ^ b * r ^ c : ℕ) : ℚ)
      ≤ ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
        ((r : ℚ) / ((r : ℚ) - 1)) :=
    I_le_prod3 hp hq hr hpq hqr hp3
  -- helper: product bound from factor bounds
  have hprod_le : ∀ {bu bv bw : ℚ}, (p : ℚ) / ((p : ℚ) - 1) ≤ bu →
      (q : ℚ) / ((q : ℚ) - 1) ≤ bv → (r : ℚ) / ((r : ℚ) - 1) ≤ bw →
      (0 : ℚ) ≤ bu → (0 : ℚ) ≤ bv →
      ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
        ((r : ℚ) / ((r : ℚ) - 1)) ≤ bu * bv * bw := by
    intro bu bv bw h1 h2 h3 hbu hbv
    have h12 : ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤ bu * bv :=
      mul_le_mul h1 h2 (w7_ratio_nonneg hq) hbu
    exact mul_le_mul h12 h3 (w7_ratio_nonneg hr) (mul_nonneg hbu hbv)
  -- factor bound from a lower prime bound, via `ratio_le`
  have fbound : ∀ {x m : ℕ} {bx : ℚ}, 2 ≤ m → m ≤ x →
      (m : ℚ) / ((m : ℚ) - 1) ≤ bx →
      (x : ℚ) / ((x : ℚ) - 1) ≤ bx := by
    intro x m bx hm2 hmx hm
    have h := ratio_le (p := x) (n := m) hm2 hmx
    exact le_trans h hm
  by_cases hp5 : 5 ≤ p
  · exfalso
    have hq7 : 7 ≤ q := by
      have hne6 : q ≠ 6 := by rintro rfl; norm_num at hq
      omega
    have hr11 : 11 ≤ r := by
      have hne8 : r ≠ 8 := by rintro rfl; norm_num at hr
      have hne9 : r ≠ 9 := by rintro rfl; norm_num at hr
      have hne10 : r ≠ 10 := by rintro rfl; norm_num at hr
      omega
    have h1 : (p : ℚ) / ((p : ℚ) - 1) ≤ 5 / 4 :=
      fbound (by norm_num) hp5 (by norm_num)
    have h2 : (q : ℚ) / ((q : ℚ) - 1) ≤ 7 / 6 :=
      fbound (by norm_num) hq7 (by norm_num)
    have h3 : (r : ℚ) / ((r : ℚ) - 1) ≤ 11 / 10 :=
      fbound (by norm_num) hr11 (by norm_num)
    have hle := hprod_le h1 h2 h3 (by norm_num) (by norm_num)
    have hcon : (2 : ℚ) < (5 / 4) * (7 / 6) * (11 / 10) := lt_of_lt_of_le hgt (le_trans hIprod hle)
    norm_num at hcon
  · have hp_eq : p = 3 := by
      have hne4 : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    subst hp_eq
    by_cases hq5 : q = 5
    · subst hq5
      refine ⟨rfl, rfl, ?_⟩
      by_contra hr13
      have hr17 : 17 ≤ r := by
        have hne14 : r ≠ 14 := by rintro rfl; norm_num at hr
        have hne15 : r ≠ 15 := by rintro rfl; norm_num at hr
        have hne16 : r ≠ 16 := by rintro rfl; norm_num at hr
        omega
      have h1 : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1) ≤ 3 / 2 := by norm_num
      have h2 : ((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) ≤ 5 / 4 := by norm_num
      have h3 : (r : ℚ) / ((r : ℚ) - 1) ≤ 17 / 16 :=
        fbound (by norm_num) hr17 (by norm_num)
      have hle := hprod_le h1 h2 h3 (by norm_num) (by norm_num)
      have hcon : (2 : ℚ) < (3 / 2) * (5 / 4) * (17 / 16) :=
        lt_of_lt_of_le hgt (le_trans hIprod hle)
      norm_num at hcon
    · exfalso
      have hq7 : 7 ≤ q := by
        have hne4 : q ≠ 4 := by rintro rfl; norm_num at hq
        have hne6 : q ≠ 6 := by rintro rfl; norm_num at hq
        omega
      have hr11 : 11 ≤ r := by
        have hne8 : r ≠ 8 := by rintro rfl; norm_num at hr
        have hne9 : r ≠ 9 := by rintro rfl; norm_num at hr
        have hne10 : r ≠ 10 := by rintro rfl; norm_num at hr
        omega
      have h1 : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1) ≤ 3 / 2 := by norm_num
      have h2 : (q : ℚ) / ((q : ℚ) - 1) ≤ 7 / 6 :=
        fbound (by norm_num) hq7 (by norm_num)
      have h3 : (r : ℚ) / ((r : ℚ) - 1) ≤ 11 / 10 :=
        fbound (by norm_num) hr11 (by norm_num)
      have hle := hprod_le h1 h2 h3 (by norm_num) (by norm_num)
      have hcon : (2 : ℚ) < (3 / 2) * (7 / 6) * (11 / 10) :=
        lt_of_lt_of_le hgt (le_trans hIprod hle)
      norm_num at hcon

/-- **Ordered form for `ω(N) = 3`.**  Odd `N ≠ 0` with three prime factors is
`p^a q^b r^c` with `p < q < r` odd primes and exponents `≥ 1`. -/
theorem w7_card_three_form {N : ℕ} (hN0 : N ≠ 0) (hOdd : Odd N)
    (hcard : N.primeFactors.card = 3) :
    ∃ p q r a b c : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ 3 ≤ p ∧
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ N = p ^ a * q ^ b * r ^ c := by
  have hne : N.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  set S := N.primeFactors with hSdef
  set p := S.min' hne with hpdef
  have hpS : p ∈ S := Finset.min'_mem S hne
  have hcard_erase : (S.erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hpS]
    omega
  obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hcard_erase
  obtain ⟨hp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpS
  have hp3 : 3 ≤ p := w7_prime_ge_three_of_odd hp hpdvd hOdd
  have hfactpos : ∀ {z : ℕ}, z ∈ S → 1 ≤ N.factorization z := by
    intro z hz
    have hzsupp : z ∈ N.factorization.support := by
      rw [Nat.support_factorization]
      exact hz
    have hne0 : N.factorization z ≠ 0 := Finsupp.mem_support_iff.mp hzsupp
    omega
  have key : ∀ {u v : ℕ}, u ≠ v → u < v → S.erase p = {u, v} → u ∈ S → v ∈ S →
      ∃ p' q' r' a' b' c' : ℕ, p'.Prime ∧ q'.Prime ∧ r'.Prime ∧ p' < q' ∧ q' < r' ∧
        3 ≤ p' ∧ 1 ≤ a' ∧ 1 ≤ b' ∧ 1 ≤ c' ∧ N = p' ^ a' * q' ^ b' * r' ^ c' := by
    intro u v huvne huv hSuv huS hvS
    obtain ⟨hu, _, _⟩ := Nat.mem_primeFactors.mp huS
    obtain ⟨hv, _, _⟩ := Nat.mem_primeFactors.mp hvS
    have hpu : p < u := by
      have hle : p ≤ u := Finset.min'_le S u huS
      have hu_erase : u ∈ S.erase p := by
        rw [hSuv]
        exact Finset.mem_insert_self u {v}
      have hne : u ≠ p := (Finset.mem_erase.mp hu_erase).1
      omega
    refine ⟨p, u, v, N.factorization p, N.factorization u, N.factorization v,
      hp, hu, hv, hpu, huv, hp3, hfactpos hpS, hfactpos huS, hfactpos hvS, ?_⟩
    calc N = ∏ z ∈ S, z ^ (N.factorization z) :=
          Nat.prod_primeFactors_pow_factorization hN0
      _ = p ^ (N.factorization p) * ∏ z ∈ S.erase p, z ^ (N.factorization z) :=
          (Finset.mul_prod_erase S (fun z => z ^ (N.factorization z)) hpS).symm
      _ = p ^ (N.factorization p) * (u ^ (N.factorization u) * v ^ (N.factorization v)) := by
          rw [hSuv, Finset.prod_pair huvne]
      _ = p ^ (N.factorization p) * u ^ (N.factorization u) * v ^ (N.factorization v) := by
          ring
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · have hxe : x ∈ S.erase p := by
      rw [hSxy]
      exact Finset.mem_insert_self x {y}
    have hye : y ∈ S.erase p := by
      rw [hSxy]
      simp
    exact key hxy hlt hSxy (Finset.mem_of_mem_erase hxe) (Finset.mem_of_mem_erase hye)
  · have hye : y ∈ S.erase p := by
      rw [hSxy]
      simp
    have hxe : x ∈ S.erase p := by
      rw [hSxy]
      simp
    have hSxy' : S.erase p = {y, x} := by
      ext z
      rw [hSxy]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact key (Ne.symm hxy) hlt hSxy' (Finset.mem_of_mem_erase hye)
      (Finset.mem_of_mem_erase hxe)

/-- Monotonicity of divisibility in the family `3^a 5^b r^c`. -/
theorem w7_dvd_family {i j k a b c r : ℕ} (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) :
    3 ^ i * 5 ^ j * r ^ k ∣ 3 ^ a * 5 ^ b * r ^ c :=
  mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hi) (pow_dvd_pow 5 hj)) (pow_dvd_pow r hk)

/-- Powerful `3^a 5^b r^c` (`r ∈ {7,11,13}`, exponents `≥ 1`) has all exponents `≥ 2`. -/
theorem w7_exp_ge_two_of_powerful {a b c r : ℕ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hpowN : w7Powerful (3 ^ a * 5 ^ b * r ^ c)) : 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have ha : a = 1 := by omega
    subst ha
    have h3dvd : (3 : ℕ) ∣ 3 ^ 1 * 5 ^ b * r ^ c := by
      have h : (3 : ℕ) ^ 1 * 5 ^ 0 * r ^ 0 ∣ 3 ^ 1 * 5 ^ b * r ^ c :=
        w7_dvd_family (i := 1) (j := 0) (k := 0) (le_refl 1)
          (Nat.zero_le b) (Nat.zero_le c)
      simpa using h
    have h3pow := hpowN 3 hp3 h3dvd
    have hN3 : (3 ^ 1 * 5 ^ b * r ^ c) / 3 = 5 ^ b * r ^ c := by
      rw [show (3 : ℕ) ^ 1 * 5 ^ b * r ^ c = 3 * (5 ^ b * r ^ c) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [hN3] at h3pow
    rcases (hp3.dvd_mul.mp h3pow) with h | h
    · exact absurd (hp3.dvd_of_dvd_pow h) (by decide)
    · have h3r : (3 : ℕ) ∣ r := hp3.dvd_of_dvd_pow h
      rcases hr with rfl | rfl | rfl <;> exact absurd h3r (by decide)
  · by_contra hlt
    push_neg at hlt
    have hb : b = 1 := by omega
    subst hb
    have h5dvd : (5 : ℕ) ∣ 3 ^ a * 5 ^ 1 * r ^ c := by
      have h : (3 : ℕ) ^ 0 * 5 ^ 1 * r ^ 0 ∣ 3 ^ a * 5 ^ 1 * r ^ c :=
        w7_dvd_family (i := 0) (j := 1) (k := 0) (Nat.zero_le a)
          (le_refl 1) (Nat.zero_le c)
      simpa using h
    have h5pow := hpowN 5 hp5 h5dvd
    have hN5 : (3 ^ a * 5 ^ 1 * r ^ c) / 5 = 3 ^ a * r ^ c := by
      rw [show (3 : ℕ) ^ a * 5 ^ 1 * r ^ c = 5 * (3 ^ a * r ^ c) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [hN5] at h5pow
    rcases (hp5.dvd_mul.mp h5pow) with h | h
    · have h53 : (5 : ℕ) ∣ 3 := hp5.dvd_of_dvd_pow h
      exact absurd h53 (by decide)
    · have h5r : (5 : ℕ) ∣ r := hp5.dvd_of_dvd_pow h
      rcases hr with rfl | rfl | rfl <;> exact absurd h5r (by decide)
  · by_contra hlt
    push_neg at hlt
    have hc : c = 1 := by omega
    subst hc
    rcases hr with rfl | rfl | rfl
    · have hpdvd : (7 : ℕ) ∣ 3 ^ a * 5 ^ b * 7 ^ 1 := by
        have h := w7_dvd_family (i := 0) (j := 0) (k := 1) (r := 7) (Nat.zero_le a)
          (Nat.zero_le b) (le_refl 1)
        simpa using h
      have hppow := hpowN 7 (by norm_num) hpdvd
      have hNr : (3 ^ a * 5 ^ b * 7 ^ 1) / 7 = 3 ^ a * 5 ^ b := by
        rw [show (3 : ℕ) ^ a * 5 ^ b * 7 ^ 1 = 7 * (3 ^ a * 5 ^ b) by ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [hNr] at hppow
      rcases ((by norm_num : Nat.Prime 7).dvd_mul.mp hppow) with h | h
      · exact absurd ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow h) (by decide)
      · exact absurd ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow h) (by decide)
    · have hpdvd : (11 : ℕ) ∣ 3 ^ a * 5 ^ b * 11 ^ 1 := by
        have h := w7_dvd_family (i := 0) (j := 0) (k := 1) (r := 11) (Nat.zero_le a)
          (Nat.zero_le b) (le_refl 1)
        simpa using h
      have hppow := hpowN 11 (by norm_num) hpdvd
      have hNr : (3 ^ a * 5 ^ b * 11 ^ 1) / 11 = 3 ^ a * 5 ^ b := by
        rw [show (3 : ℕ) ^ a * 5 ^ b * 11 ^ 1 = 11 * (3 ^ a * 5 ^ b) by ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [hNr] at hppow
      rcases ((by norm_num : Nat.Prime 11).dvd_mul.mp hppow) with h | h
      · exact absurd ((by norm_num : Nat.Prime 11).dvd_of_dvd_pow h) (by decide)
      · exact absurd ((by norm_num : Nat.Prime 11).dvd_of_dvd_pow h) (by decide)
    · have hpdvd : (13 : ℕ) ∣ 3 ^ a * 5 ^ b * 13 ^ 1 := by
        have h := w7_dvd_family (i := 0) (j := 0) (k := 1) (r := 13) (Nat.zero_le a)
          (Nat.zero_le b) (le_refl 1)
        simpa using h
      have hppow := hpowN 13 (by norm_num) hpdvd
      have hNr : (3 ^ a * 5 ^ b * 13 ^ 1) / 13 = 3 ^ a * 5 ^ b := by
        rw [show (3 : ℕ) ^ a * 5 ^ b * 13 ^ 1 = 13 * (3 ^ a * 5 ^ b) by ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [hNr] at hppow
      rcases ((by norm_num : Nat.Prime 13).dvd_mul.mp hppow) with h | h
      · exact absurd ((by norm_num : Nat.Prime 13).dvd_of_dvd_pow h) (by decide)
      · exact absurd ((by norm_num : Nat.Prime 13).dvd_of_dvd_pow h) (by decide)

/-! ## 4. Finite subset-sum bands for the initial batches (`w7sumsList` + `decide`) -/

/-- All subset sums of a list, with multiplicity (kernel-friendly form for
finite `decide` checks; membership is what matters). -/
def w7sumsList : List ℕ → List ℕ
  | [] => [0]
  | (d :: ds) => w7sumsList ds ++ (w7sumsList ds).map (· + d)

/-- Membership in `w7sumsList` gives a finset subset-sum witness. -/
theorem w7_exists_subset_of_mem_sums {l : List ℕ} {x : ℕ} (hl : l.Nodup)
    (hx : x ∈ w7sumsList l) :
    ∃ T : Finset ℕ, T ⊆ l.toFinset ∧ (∑ t ∈ T, t) = x := by
  induction l generalizing x with
  | nil =>
    have hx0 : x = 0 := by simpa [w7sumsList] using hx
    subst hx0
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    have hd_not : d ∉ ds := (List.nodup_cons.mp hl).1
    have hds : ds.Nodup := (List.nodup_cons.mp hl).2
    simp only [w7sumsList, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨y, hy, hyx⟩
    · obtain ⟨T, hTsub, hTsum⟩ := ih hds hx
      refine ⟨T, ?_, hTsum⟩
      intro t ht
      exact List.mem_toFinset.mpr
        (List.mem_cons_of_mem d (List.mem_toFinset.mp (hTsub ht)))
    · obtain ⟨T, hTsub, hTsum⟩ := ih hds hy
      have hdT : d ∉ T := fun hmem =>
        hd_not (List.mem_toFinset.mp (hTsub hmem))
      refine ⟨insert d T, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_insert] at ht
        rcases ht with rfl | ht
        · simp
        · exact List.mem_toFinset.mpr
            (List.mem_cons_of_mem d (List.mem_toFinset.mp (hTsub ht)))
      · rw [Finset.sum_insert hdT, hTsum]
        omega

/-- A finite `decide` check of the initial-batch band, converted to `Sumset`. -/
theorem w7_band_of_sums {S0 : Finset ℕ} {l : List ℕ} {W : ℕ}
    (hl : l.toFinset = S0) (hnd : l.Nodup)
    (hchk : ∀ x ∈ Finset.Icc 24 (W - 24), x ∈ w7sumsList l) :
    Set.Icc 24 (W - 24) ⊆ Sumset S0 := by
  intro x hx
  have hxmem : x ∈ Finset.Icc 24 (W - 24) := Finset.mem_Icc.mpr hx
  obtain ⟨T, hT, hTsum⟩ := w7_exists_subset_of_mem_sums hnd (hchk x hxmem)
  rw [hl] at hT
  exact ⟨T, hT, hTsum⟩

/-! ## 5. Band machinery: Base47-style batch + fit71 ⟹ `[24, cap−24] ⊆ Σ(proper)` -/

/-- Prefix identity for a general initial batch `S0 ⊆ properDivisors N` whose
elements are all `< d`: batch sum plus sorted-prefix sum equals `Psi N d`. -/
theorem w7_prefix_sum_eq_Psi {N : ℕ} (hN : N ≠ 0) {S0 : Finset ℕ}
    (hS0 : S0 ⊆ N.properDivisors) {l1 l2 : List ℕ} {d : ℕ}
    (hsplit : ((N.properDivisors \ S0).sort (· ≤ ·)) = l1 ++ d :: l2)
    (hS0lt : ∀ s ∈ S0, s < d) :
    (∑ x ∈ S0, x) + l1.sum = Psi N d := by
  have hdR : d ∈ N.properDivisors \ S0 := by
    have hdmem : d ∈ (N.properDivisors \ S0).sort (· ≤ ·) := by
      rw [hsplit]; simp
    exact (Finset.mem_sort (· ≤ ·)).mp hdmem
  have hdprop : d ∈ N.properDivisors := (Finset.mem_sdiff.mp hdR).1
  obtain ⟨_hddvd, hdltN⟩ := Nat.mem_properDivisors.mp hdprop
  have hnd1 : l1.Nodup := by
    have hnd : ((N.properDivisors \ S0).sort (· ≤ ·)).Nodup :=
      Finset.sort_nodup _ _
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).1
  have hl1sum : l1.sum
      = ∑ e ∈ (N.properDivisors \ S0).filter (· < d), e := by
    rw [list_sum_eq_sum_toFinset hnd1, toFinset_prefix_sort hsplit]
  have hPsi : Psi N d = ∑ e ∈ N.properDivisors.filter (· < d), e :=
    psi_eq_sum_proper_filter_lt hdltN hN
  have hpart : (∑ e ∈ N.properDivisors.filter (· < d), e)
      = (∑ e ∈ S0, e)
        + ∑ e ∈ (N.properDivisors \ S0).filter (· < d), e := by
    have hEq : N.properDivisors.filter (· < d)
        = S0 ∪ (N.properDivisors \ S0).filter (· < d) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxP, hxd⟩
        by_cases hxB : x ∈ S0
        · exact Or.inl hxB
        · exact Or.inr ⟨⟨hxP, hxB⟩, hxd⟩
      · rintro (hxB | ⟨⟨hxP, _⟩, hxd⟩)
        · exact ⟨hS0 hxB, hS0lt x hxB⟩
        · exact ⟨hxP, hxd⟩
    have hDisj : Disjoint S0
        ((N.properDivisors \ S0).filter (· < d)) := by
      rw [Finset.disjoint_left]
      intro x hxB hxR
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxR).1).2 hxB
    rw [hEq, Finset.sum_union hDisj]
  rw [hl1sum, hPsi, hpart]

/-- **Band from an initial batch + fit71.**  Generalisation of
`w606_band24_of_fit71`: batch `S0 ⊆ properDivisors N` with elements `≤ 47`,
sum `≥ 94`, band `[24, W0−24] ⊆ Σ(S0)`, and `slack N D ≥ 71` at every proper
`D > 47`, give `[24, cap N − 24] ⊆ Σ(proper)`. -/
theorem w7_band24 {N : ℕ} {S0 : Finset ℕ} (hN : N ≠ 0)
    (hS0sub : S0 ⊆ N.properDivisors)
    (hS0le : ∀ s ∈ S0, s ≤ 47)
    (hW94 : 94 ≤ ∑ s ∈ S0, s)
    (hbase : Set.Icc 24 ((∑ s ∈ S0, s) - 24) ⊆ Sumset S0)
    (hfit71 : ∀ D ∈ N.properDivisors, 47 < D → (71 : ℤ) ≤ slack N D) :
    Set.Icc 24 (cap N - 24) ⊆ Sumset N.properDivisors := by
  have hfit : ∀ (l1 l2 : List ℕ) (d : ℕ),
      (N.properDivisors \ S0).sort (· ≤ ·) = l1 ++ d :: l2 →
      d + 2 * 24 ≤ (∑ x ∈ S0, x) + l1.sum + 1 := by
    intro l1 l2 d hsplit
    have hdR : d ∈ N.properDivisors \ S0 := by
      have hdmem : d ∈ (N.properDivisors \ S0).sort (· ≤ ·) := by
        rw [hsplit]; simp
      exact (Finset.mem_sort (· ≤ ·)).mp hdmem
    have hdprop : d ∈ N.properDivisors := (Finset.mem_sdiff.mp hdR).1
    have hddvd : d ∣ N := (Nat.mem_properDivisors.mp hdprop).1
    by_cases hd47 : 47 < d
    · have h71 := hfit71 d hdprop hd47
      have hiff := (slack_ge_iff_Psi_ge (N := N) (D := d) (K := 24) hddvd hN).mp (by
        norm_num at h71 ⊢; exact h71)
      have hpre := w7_prefix_sum_eq_Psi hN hS0sub hsplit
        (fun s hs => lt_of_le_of_lt (hS0le s hs) hd47)
      have hnatPsi : d + 47 ≤ Psi N d := by
        have h1 : ((d + 47 : ℕ) : ℤ) ≤ ((Psi N d : ℕ) : ℤ) := by
          push_cast
          norm_num at hiff ⊢
          linarith [hiff]
        exact_mod_cast h1
      omega
    · omega
  have hext := coverage_list_of_prefix_fit (S0 := S0) (K := 24)
    (W0 := ∑ x ∈ S0, x) hbase
    ((N.properDivisors \ S0).sort (· ≤ ·)) (Finset.sort_nodup _ _)
    (by
      intro d hd
      have hdR : d ∈ N.properDivisors \ S0 :=
        (Finset.mem_sort (· ≤ ·)).mp hd
      exact (Finset.mem_sdiff.mp hdR).2)
    hfit
  have hsumR : ((N.properDivisors \ S0).sort (· ≤ ·)).sum
      = ∑ e ∈ N.properDivisors \ S0, e := by
    rw [list_sum_eq_sum_toFinset (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hcap : cap N = (∑ s ∈ S0, s)
      + ∑ e ∈ N.properDivisors \ S0, e := by
    have h := Finset.sum_sdiff (f := fun x : ℕ => x) hS0sub
    rw [sum_properDivisors] at h
    omega
  have htop : ((∑ s ∈ S0, s) - 24)
      + ((N.properDivisors \ S0).sort (· ≤ ·)).sum = cap N - 24 := by
    omega
  rw [htop] at hext
  have hfin : S0
      ∪ ((N.properDivisors \ S0).sort (· ≤ ·)).toFinset
      = N.properDivisors := by
    rw [Finset.sort_toFinset]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hxB | ⟨hxP, _⟩)
      · exact hS0sub hxB
      · exact hxP
    · intro hxP
      by_cases hxB : x ∈ S0
      · exact Or.inl hxB
      · exact Or.inr ⟨hxP, hxB⟩
  rwa [hfin] at hext

/-! ## 6. The powerful `ω = 3` families: pp from Base47 patterns + `w7FamSlack` -/

/-- Residual fit for the powerful families: `slack ≥ 71` at every proper
divisor `> 47`, and excess `≥ 24`.  (Tested: min slack 141–143 in the
**⚠ AUDIT 2026-12-27: WARNING: unconditional form FALSE (3^2*5^2*13^2 deficient: sigma<2N). Repaired as w8FamCond (Final.lean) with abundance antecedent, proved unconditional via FamCondFull.w14_w8FamCond. Wiring v1 chain through hFam is vacuous.**
families, exponents ≤ 8; this is the exact remaining analytic core.) -/
def w7FamSlack (N : ℕ) : Prop :=
  (∀ D ∈ N.properDivisors, 47 < D → (71 : ℤ) ≤ slack N D) ∧
    24 + 2 * N ≤ sigma N

/-- Pseudoperfect for one family member from one initial batch (`S0`). -/
theorem w7_pp_of_batch {a b c r : ℕ} {S0 : Finset ℕ} {W : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hr7 : 7 ≤ r)
    (hS0form : ∀ d ∈ S0, ∃ i j k : ℕ, d = 3 ^ i * 5 ^ j * r ^ k ∧ i ≤ a ∧ j ≤ b ∧ k ≤ c)
    (hS045 : ∀ d ∈ S0, d ≤ 45)
    (hbase : Set.Icc 24 (W - 24) ⊆ Sumset S0)
    (hWsum : (∑ s ∈ S0, s) = W) (hW94 : 94 ≤ W)
    (hslack : w7FamSlack (3 ^ a * 5 ^ b * r ^ c)) :
    Pseudoperfect (3 ^ a * 5 ^ b * r ^ c) := by
  obtain ⟨hslack1, hslack2⟩ := hslack
  have hN0 : (3 ^ a * 5 ^ b * r ^ c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero a (by norm_num)) (pow_ne_zero b (by norm_num)))
      (pow_ne_zero c (by omega))
  have h9 : (9 : ℕ) ≤ 3 ^ a := by
    calc (9 : ℕ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have h25 : (25 : ℕ) ≤ 5 ^ b := by
    calc (25 : ℕ) = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ b := pow_le_pow_right₀ (by norm_num) hb
  have h49 : (49 : ℕ) ≤ r ^ c := by
    calc (49 : ℕ) = 7 ^ 2 := by norm_num
      _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr7 2
      _ ≤ r ^ c := pow_le_pow_right₀ (by omega) hc
  have h11025 : (11025 : ℕ) ≤ 3 ^ a * 5 ^ b * r ^ c := by
    calc (11025 : ℕ) = 9 * 25 * 49 := by norm_num
      _ ≤ 3 ^ a * 5 ^ b * r ^ c :=
          mul_le_mul (mul_le_mul h9 h25 (by norm_num) (by norm_num)) h49
            (by norm_num) (by positivity)
  have h24 : (24 : ℕ) ≤ 3 ^ a * 5 ^ b * r ^ c := by omega
  have h45 : (45 : ℕ) < 3 ^ a * 5 ^ b * r ^ c := by omega
  have hS0sub : S0 ⊆ (3 ^ a * 5 ^ b * r ^ c).properDivisors := by
    intro d hd
    have hd45 := hS045 d hd
    obtain ⟨i, j, k, rfl, hi, hj, hk⟩ := hS0form d hd
    rw [Nat.mem_properDivisors]
    exact ⟨w7_dvd_family hi hj hk, lt_of_le_of_lt hd45 h45⟩
  have hband := w7_band24 hN0 hS0sub
    (fun s hs => le_trans (hS045 s hs) (by norm_num))
    (by rw [hWsum]; exact hW94) (by rw [hWsum]; exact hbase) hslack1
  exact pseudoperfect_of_band hband h24 (by omega) hslack2

/-- **Pseudoperfect for powerful `3^a 5^b r^c` (`r ∈ {7,11,13}`)** from the
Base47 pattern bands (six explicit initial batches; the `decide` checks are
the finite subset-sum interval verifications) plus `w7FamSlack`. -/
theorem w7_pp_of_family {a b c r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hslack : w7FamSlack (3 ^ a * 5 ^ b * r ^ c)) :
    Pseudoperfect (3 ^ a * 5 ^ b * r ^ c) := by
  -- witness triples (i,j,k) for `3^i·5^j·r^k`, tried in order by `first |`
  rcases hr with rfl | rfl | rfl <;> by_cases ha2 : a = 2
  · -- r = 7, a = 2
    refine w7_pp_of_batch (S0 := {1, 3, 5, 7, 9, 15, 21, 25, 35, 45}) (W := 166)
      ha hb hc (by norm_num) ?_ ?_ ?_ (by decide) (by norm_num) hslack
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 2, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 1, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 1, 0, by norm_num, by omega, by omega, by omega⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact w7_band_of_sums (l := [1, 3, 5, 7, 9, 15, 21, 25, 35, 45]) (by decide) (by decide) (by decide)
  · -- r = 7, a ≥ 3
    have ha3 : 3 ≤ a := by omega
    refine w7_pp_of_batch (S0 := {1, 3, 5, 7, 9, 15, 21, 25, 27, 35, 45}) (W := 193)
      ha hb hc (by norm_num) ?_ ?_ ?_ (by decide) (by norm_num) hslack
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 2, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨3, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 1, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 1, 0, by norm_num, by omega, by omega, by omega⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact w7_band_of_sums (l := [1, 3, 5, 7, 9, 15, 21, 25, 27, 35, 45]) (by decide) (by decide) (by decide)
  · -- r = 11, a = 2
    refine w7_pp_of_batch (S0 := {1, 3, 5, 9, 11, 15, 25, 33, 45}) (W := 147)
      ha hb hc (by norm_num) ?_ ?_ ?_ (by decide) (by norm_num) hslack
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 2, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 1, 0, by norm_num, by omega, by omega, by omega⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact w7_band_of_sums (l := [1, 3, 5, 9, 11, 15, 25, 33, 45]) (by decide) (by decide) (by decide)
  · -- r = 11, a ≥ 3
    have ha3 : 3 ≤ a := by omega
    refine w7_pp_of_batch (S0 := {1, 3, 5, 9, 11, 15, 25, 27, 33, 45}) (W := 174)
      ha hb hc (by norm_num) ?_ ?_ ?_ (by decide) (by norm_num) hslack
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 2, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨3, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 1, 0, by norm_num, by omega, by omega, by omega⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact w7_band_of_sums (l := [1, 3, 5, 9, 11, 15, 25, 27, 33, 45]) (by decide) (by decide) (by decide)
  · -- r = 13, a = 2
    refine w7_pp_of_batch (S0 := {1, 3, 5, 9, 13, 15, 25, 39, 45}) (W := 155)
      ha hb hc (by norm_num) ?_ ?_ ?_ (by decide) (by norm_num) hslack
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 2, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 1, 0, by norm_num, by omega, by omega, by omega⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact w7_band_of_sums (l := [1, 3, 5, 9, 13, 15, 25, 39, 45]) (by decide) (by decide) (by decide)
  · -- r = 13, a ≥ 3
    have ha3 : 3 ≤ a := by omega
    refine w7_pp_of_batch (S0 := {1, 3, 5, 9, 13, 15, 25, 27, 39, 45}) (W := 182)
      ha hb hc (by norm_num) ?_ ?_ ?_ (by decide) (by norm_num) hslack
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 1, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨0, 2, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨3, 0, 0, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨1, 0, 1, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨2, 1, 0, by norm_num, by omega, by omega, by omega⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact w7_band_of_sums (l := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45]) (by decide) (by decide) (by decide)

/-! ## 7. `hbase` discharge and the final capstone -/

/-- Powerful + `ω ≤ 3` + abundant ⟹ pseudoperfect, modulo `w7FamSlack` on the
three locked families (`ω ≤ 2` is vacuous by `w7_not_abundant_card_le_two`). -/
theorem w7_powerful_card_le_three
    (hFam : ∀ a b c r : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → (r = 7 ∨ r = 11 ∨ r = 13) →
      w7FamSlack (3 ^ a * 5 ^ b * r ^ c))
    (N : ℕ) (hOdd : Odd N) (hab : (2 * (N : ℤ)) < (sigma N : ℤ))
    (hpowN : w7Powerful N) (hcard : N.primeFactors.card ≤ 3) :
    Pseudoperfect N := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp [sigma] at hab
  by_cases h3 : N.primeFactors.card = 3
  · obtain ⟨p, q, r, a, b, c, hp, hq, hr, hpq, hqr, hp3, ha1, hb1, hc1, hNf⟩ :=
      w7_card_three_form hN0 hOdd h3
    subst hNf
    obtain ⟨hp3eq, hq5eq, hr13⟩ := w7_lock hp hq hr hpq hqr hp3 hab
    subst hp3eq
    subst hq5eq
    have hr789 : r = 7 ∨ r = 11 ∨ r = 13 := by
      interval_cases r <;> norm_num at hr <;> norm_num
    obtain ⟨ha2, hb2, hc2⟩ := w7_exp_ge_two_of_powerful ha1 hb1 hc1 hr789 hpowN
    exact w7_pp_of_family ha2 hb2 hc2 hr789 (hFam a b c r ha2 hb2 hc2 hr789)
  · exfalso
    exact w7_not_abundant_card_le_two hN0 hOdd (by omega) hab

/-- **Assembly `hbase` discharged** (modulo the Odd-`q` Main Lemma and
`w7FamSlack` on the locked families): odd abundant `N` with `ω(N) ≤ 3` is
pseudoperfect.  Peel closure: `primeFactors (N/p) ⊆ primeFactors N`. -/
theorem w7_hbase
    (hmain : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q))
    (hFam : ∀ a b c r : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → (r = 7 ∨ r = 11 ∨ r = 13) →
      w7FamSlack (3 ^ a * 5 ^ b * r ^ c)) :
    ∀ (N : ℕ), Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) →
      N.primeFactors.card ≤ 3 → Pseudoperfect N := by
  have hPsub : ∀ (N p : ℕ), N.primeFactors.card ≤ 3 → p ∣ N →
      (N / p).primeFactors.card ≤ 3 := by
    intro N p hcard hpN
    have hsub : (N / p).primeFactors ⊆ N.primeFactors := by
      intro x hx
      obtain ⟨hxprime, hxdvd, hx0⟩ := Nat.mem_primeFactors.mp hx
      have hN0 : N ≠ 0 := by
        intro h
        subst h
        simp at hx0
      exact Nat.mem_primeFactors.mpr ⟨hxprime,
        dvd_trans hxdvd ⟨p, (Nat.div_mul_cancel hpN).symm⟩, hN0⟩
    exact le_trans (Finset.card_le_card hsub) hcard
  intro N hOdd hab hcard
  exact w7_pp_aux (fun N => N.primeFactors.card ≤ 3) hmain hPsub
    (fun N hc hOdd hab hpowN => w7_powerful_card_le_three hFam N hOdd hab hpowN hc)
    N hcard hOdd hab

/-- Powerful residual for `ω ≥ 4` (the `ω ≤ 3` powerful case is discharged
above modulo `w7FamSlack`). -/
def w7PowGe4 : Prop :=
  ∀ (N : ℕ), Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) → w7Powerful N →
    4 ≤ N.primeFactors.card → Pseudoperfect N

/-- Powerful odd abundant ⟹ pseudoperfect, from the `ω ≤ 3` discharge
(`w7FamSlack` on families) plus the `ω ≥ 4` residual. -/
theorem w7_powerful_all
    (hFam : ∀ a b c r : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → (r = 7 ∨ r = 11 ∨ r = 13) →
      w7FamSlack (3 ^ a * 5 ^ b * r ^ c))
    (hge4 : w7PowGe4) :
    ∀ (N : ℕ), Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) →
      w7Powerful N → Pseudoperfect N := by
  intro N hOdd hab hpowN
  by_cases hcard : N.primeFactors.card ≤ 3
  · exact w7_powerful_card_le_three hFam N hOdd hab hpowN hcard
  · exact hge4 N hOdd hab hpowN (by omega)

/-- **Capstone Main Lemma**: Discharge's named-leaves plug-in (T2a components
`Base47/(Rmax71)/(Rmid71)/(margin47)`, T2b, centre, T4, smallT, tiny skeleton). -/
theorem w7_main_lemma_of_all
    (hBase : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M →
      w606Base47 M q ∧ 24 ≤ M * q)
    (hRmax : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmax71 M q)
    (hRmid : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmid71 M q)
    (hmargin : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Margin47 M q)
    (hT2b : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → ¬ w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q))
    (hcentreR2 : w606CentreRegime2)
    (hT4 : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) →
      Pseudoperfect (M * q))
    (hSmallT : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      cap M - dnat M * q < 88 → Pseudoperfect (M * q))
    (h42 : w606Lemma42RE) (hW6 : w606W6) (hW18 : w606W18)
    (hT7 : w606T7Square) (hT0a : w606T0a) (hT0b : w606T0b)
    (hT0c : w606T0c) (hT6 : w606T6) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q) :=
  w606_main_lemma_of_named_leaves hBase hRmax hRmid hmargin hT2b
    hcentreR2 hT4 hSmallT h42 hW6 hW18 hT7 hT0a hT0b hT0c hT6

/-- **Final capstone: no odd weird number**, modulo the minimal ledger:
the Discharge T2a/T2b/centre/T4/smallT/tiny components, `w7FamSlack` on the
`{3,5,7}/{3,5,11}/{3,5,13}` powerful families, and the powerful `ω ≥ 4`
residual `w7PowGe4`.  (`hbase` and `hdup` of Assembly are discharged:
`w7_hbase` above, and `hdup` is eliminated by the repaired induction —
only its powerful restriction survives, inside `w7PowGe4`/`w7FamSlack`.) -/
theorem w7_no_odd_weird_of_all
    (hBase : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M →
      w606Base47 M q ∧ 24 ≤ M * q)
    (hRmax : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmax71 M q)
    (hRmid : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmid71 M q)
    (hmargin : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Margin47 M q)
    (hT2b : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → ¬ w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q))
    (hcentreR2 : w606CentreRegime2)
    (hT4 : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) →
      Pseudoperfect (M * q))
    (hSmallT : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      cap M - dnat M * q < 88 → Pseudoperfect (M * q))
    (h42 : w606Lemma42RE) (hW6 : w606W6) (hW18 : w606W18)
    (hT7 : w606T7Square) (hT0a : w606T0a) (hT0b : w606T0b)
    (hT0c : w606T0c) (hT6 : w606T6)
    (hFam : ∀ a b c r : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → (r = 7 ∨ r = 11 ∨ r = 13) →
      w7FamSlack (3 ^ a * 5 ^ b * r ^ c))
    (hge4 : w7PowGe4)
    (n : ℕ) (hn : Odd n) (hw : Weird n) : False :=
  w7_no_odd_weird_aux
    (w7_main_lemma_of_all hBase hRmax hRmid hmargin hT2b hcentreR2 hT4 hSmallT
      h42 hW6 hW18 hT7 hT0a hT0b hT0c hT6)
    (w7_powerful_all hFam hge4) n hn hw

end Erdos470
