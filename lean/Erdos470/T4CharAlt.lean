import Erdos470.Final
import Erdos470.PresTails
import Erdos470.T4Leaves
import Erdos470.CentreNecessity
import Mathlib.Tactic

/-!
Wave-12 W12-D (H6 `w8T4Char` + H7 `w8SmallTPres` presence discharge), session-B
complementary file (`_alt`: the shared-name `wave12_04_t4char.lean` in scratch
currently holds the parallel worker's refutation/repaired-H6' version; this
file is preserved separately and does not overwrite it).

Exact targets (Final.lean:430,492) restated in wave12_04_t4char_alt.md.
Proved unconditionally (pmin≥29 = RegimeII):
* prime-factor subset sums `<88` are `0`/singleton/pair
  (`w12_primeFactors_sumset_lt88`); presence `<88` iff explicit support form
  `w12Support88` (`w12_pres_iff_support88`);
* presence forces `s=1 ∨ 29≤s`; impossible for `2≤s≤28`;
* even tiny `<60`: presence ↔ `E-1 ∈ primeFactors`;
* centre-cover of `s` (`1≤s<841`, `s<M`) ⇒ prime-presence (`small_char_M`);
* PRES-t wrappers `gcd(M,σ(M)) ∣ t`, `σ(M)(q+1) ≡ t [ZMOD P]` (P∣M)
  via integrated `PresTails.prest_dvd/prest_modEq`;
* mixed bypass: centre covers `M+t-q` ⇒ Pseudoperfect (M*q) via
  `mixed_sumset` with s2=1 (`w12_pp_smallT_of_centre_mixed`; pp, not H7).
Conditional discharges:
* `w12_w8T4Char_of_centre` (H6 from centre-or-range + tiny/d1 presence
  residuals; proves the first three disjuncts of the current integrated
  5-disjunct `w8T4Char` in Final.lean);
* `w12_w8SmallTPres_of_centre` (H7 from centre-or-support residual; the centre
  branch is expected vacuous for t<88 by the A≥88 barrier).
No `sorry`.
-/
namespace Erdos470

open Finset

/-- Centre-cover of a value `E` by `M`: the zone antecedent of H6. -/
def w12CentreCover (M E : ℕ) : Prop :=
  ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
    A ≤ E ∧ E ≤ cap M - A

/-- Explicit support form of prime-presence for values `< 88`. -/
def w12Support88 (M t : ℕ) : Prop :=
  t = 1 ∨ t ∈ M.primeFactors ∨
    (∃ p ∈ M.primeFactors, t = p + 1) ∨
    (∃ p ∈ M.primeFactors, ∃ r ∈ M.primeFactors, p ≠ r ∧ t = p + r) ∨
    (∃ p ∈ M.primeFactors, ∃ r ∈ M.primeFactors, p ≠ r ∧ t = p + r + 1)

/-- H7 residual: centre covers `t`, or `t` has explicit support form. -/
def w12SmallTCentreOrSupport : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M → (M : ℤ) ≤ w8EInt M q →
    cap M - dnat M * q < 88 →
    cap M - dnat M * q = 0 ∨
      (1 ≤ cap M - dnat M * q ∧ cap M - dnat M * q < M ∧
        (w12CentreCover M (cap M - dnat M * q) ∨
          w12Support88 M (cap M - dnat M * q)))

/-- H6 centre residual: zone-cover, or tiny range, or d1top range. -/
def w12T4CentreResid : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M → w8EInt M q < (M : ℤ) →
    w12CentreCover M (w8ENat M q) ∨
    (w8ENat M q < 841 ∧ w8ENat M q < q ∧ w8ENat M q < M) ∨
    (sigma M = 2 * M - 1 ∧ M < q ∧ q < 2 * M - 1 ∧ q - M < 841)

/-- H6 tiny presence residual. -/
def w12TinyPresResid : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M → w8EInt M q < (M : ℤ) →
    w8ENat M q < 841 → w8ENat M q < q → w8ENat M q < M →
    (w8ENat M q ∈ Sumset M.primeFactors ∨
      w8ENat M q - 1 ∈ Sumset M.primeFactors)

/-- H6 d1top presence residual. -/
def w12D1PresResid : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M → w8EInt M q < (M : ℤ) →
    sigma M = 2 * M - 1 → M < q → q < 2 * M - 1 → q - M < 841 →
    ((q - M) ∈ Sumset M.primeFactors ∨
      (q - M) - 1 ∈ Sumset M.primeFactors)

/-- Singleton prime-factor membership gives a prime subset sum. -/
theorem w12_mem_sumset_primeFactors_of_mem {M p : ℕ} (hp : p ∈ M.primeFactors) :
    p ∈ Sumset M.primeFactors :=
  ⟨{p}, Finset.singleton_subset_iff.mpr hp, by simp⟩

/-- Pair of distinct prime factors gives a prime subset sum. -/
theorem w12_mem_sumset_primeFactors_add {M p r : ℕ} (hp : p ∈ M.primeFactors)
    (hr : r ∈ M.primeFactors) (hne : p ≠ r) :
    p + r ∈ Sumset M.primeFactors := by
  refine ⟨{p, r}, ?_, Finset.sum_pair hne⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact hp
  · exact hr

/-- **Taxonomy `<88`.** A subset sum `< 88` of distinct prime divisors
(all `≥ 29`, odd) is `0`, a single prime divisor, or a sum of two distinct
prime divisors.  (Three distinct odd integers `≥ 29` sum to `≥ 93`.) -/
theorem w12_primeFactors_sumset_lt88 {M s : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hs : s ∈ Sumset M.primeFactors) (hs88 : s < 88) :
    s = 0 ∨ s ∈ M.primeFactors ∨
      (∃ p ∈ M.primeFactors, ∃ r ∈ M.primeFactors, p ≠ r ∧ s = p + r) := by
  obtain ⟨U, hU, hsum⟩ := hs
  by_cases hle2 : U.card ≤ 2
  · rcases (by omega : U.card = 0 ∨ U.card = 1 ∨ U.card = 2) with h0 | h1 | h2
    · left
      have hUe : U = ∅ := Finset.card_eq_zero.mp h0
      rw [hUe] at hsum
      simp at hsum
      exact hsum.symm
    · right; left
      obtain ⟨a, haU⟩ := Finset.card_eq_one.mp h1
      rw [haU] at hU hsum
      simp at hsum
      rw [← hsum]
      exact hU (Finset.mem_singleton_self a)
    · right; right
      obtain ⟨a, b, hab, hUeq⟩ := Finset.card_eq_two.mp h2
      have haU : a ∈ U := by rw [hUeq]; simp
      have hbU : b ∈ U := by rw [hUeq]; simp
      refine ⟨a, hU haU, b, hU hbU, hab, ?_⟩
      rw [← hsum, hUeq, Finset.sum_pair hab]
  · exfalso
    have hcard3 : 3 ≤ U.card := by omega
    obtain ⟨a, haU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have h2 : 1 < (U.erase a).card := by
      rw [Finset.card_erase_of_mem haU]; omega
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h2
    have haPF : a ∈ M.primeFactors := hU haU
    have hbU : b ∈ U := (Finset.mem_erase.mp hb).2
    have hcU : c ∈ U := (Finset.mem_erase.mp hc).2
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hca : c ≠ a := (Finset.mem_erase.mp hc).1
    have hbPF : b ∈ M.primeFactors := hU hbU
    have hcPF : c ∈ M.primeFactors := hU hcU
    have haPrime : a.Prime := Nat.prime_of_mem_primeFactors haPF
    have hbPrime : b.Prime := Nat.prime_of_mem_primeFactors hbPF
    have hcPrime : c.Prime := Nat.prime_of_mem_primeFactors hcPF
    have ha29 : 29 ≤ a := hpmin a haPrime (Nat.mem_primeFactors.mp haPF).2.1
    have hb29 : 29 ≤ b := hpmin b hbPrime (Nat.mem_primeFactors.mp hbPF).2.1
    have hc29 : 29 ≤ c := hpmin c hcPrime (Nat.mem_primeFactors.mp hcPF).2.1
    obtain ⟨x, hx⟩ := haPrime.odd_of_ne_two (by omega)
    obtain ⟨y, hy⟩ := hbPrime.odd_of_ne_two (by omega)
    obtain ⟨z, hz⟩ := hcPrime.odd_of_ne_two (by omega)
    have hab : a ≠ b := fun h => hba h.symm
    have hac : a ≠ c := fun h => hca h.symm
    have hsub : ({a, b, c} : Finset ℕ) ⊆ U := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact haU
      · exact hbU
      · exact hcU
    have hsum3 : (∑ t ∈ ({a, b, c} : Finset ℕ), t) = a + b + c := by
      rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hab, hac⟩), Finset.sum_pair hbc]
      ring
    have hle : a + b + c ≤ ∑ t ∈ U, t := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (s := ({a, b, c} : Finset ℕ)) (t := U) (fun i _ _ => Nat.zero_le i)
      rwa [hsum3] at h
    omega

/-- **Presence `<88` iff explicit support form** (plus the `s=0` case). -/
theorem w12_pres_iff_support88 {M s : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) (hs88 : s < 88) :
    (s ∈ Sumset M.primeFactors ∨ s - 1 ∈ Sumset M.primeFactors) ↔
      s = 0 ∨ w12Support88 M s := by
  unfold w12Support88
  constructor
  · rintro (h | h)
    · rcases w12_primeFactors_sumset_lt88 hpmin h hs88 with h0 | hmem | hpair
      · exact Or.inl h0
      · right; right; left; exact hmem
      · obtain ⟨p, hp, r, hr, hne, hs⟩ := hpair
        right; right; right; right; left; exact ⟨p, hp, r, hr, hne, hs⟩
    · rcases w12_primeFactors_sumset_lt88 hpmin h (by omega) with h0 | hmem | hpair
      · by_cases hs0 : s = 0
        · exact Or.inl hs0
        · right; left; omega
      · have hge : 2 ≤ s - 1 :=
          (Nat.prime_of_mem_primeFactors hmem).two_le
        right; right; right; left; exact ⟨s - 1, hmem, by omega⟩
      · obtain ⟨p, hp, r, hr, hne, hs⟩ := hpair
        have hp29 : 29 ≤ p :=
          hpmin p (Nat.prime_of_mem_primeFactors hp)
            (Nat.mem_primeFactors.mp hp).2.1
        have hr29 : 29 ≤ r :=
          hpmin r (Nat.prime_of_mem_primeFactors hr)
            (Nat.mem_primeFactors.mp hr).2.1
        right; right; right; right; right; exact ⟨p, hp, r, hr, hne, by omega⟩
  · rintro (rfl | hsupp)
    · left
      exact ⟨∅, Finset.empty_subset _, by simp⟩
    · rcases hsupp with hs1 | hmem | h1 | hpair | hpair1
      · right
        rw [hs1]
        exact ⟨∅, Finset.empty_subset _, by simp⟩
      · left
        exact w12_mem_sumset_primeFactors_of_mem hmem
      · obtain ⟨p, hp, hs⟩ := h1
        right
        have : s - 1 = p := by omega
        rw [this]
        exact w12_mem_sumset_primeFactors_of_mem hp
      · obtain ⟨p, hp, r, hr, hne, hs⟩ := hpair
        left
        rw [hs]
        exact w12_mem_sumset_primeFactors_add hp hr hne
      · obtain ⟨p, hp, r, hr, hne, hs⟩ := hpair1
        right
        have : s - 1 = p + r := by omega
        rw [this]
        exact w12_mem_sumset_primeFactors_add hp hr hne

/-- Presence at `s ≥ 1` forces `s = 1` or `s ≥ 29`. -/
theorem w12_pres_imp_one_or_ge29 {M s : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) (hs1 : 1 ≤ s)
    (hpres : s ∈ Sumset M.primeFactors ∨ s - 1 ∈ Sumset M.primeFactors) :
    s = 1 ∨ 29 ≤ s := by
  rcases hpres with h | h
  · rcases primeFactors_sumset_zero_or_ge hpmin h with h0 | h29
    · omega
    · exact Or.inr h29
  · rcases primeFactors_sumset_zero_or_ge hpmin h with h0 | h29
    · left; omega
    · right; omega

/-- Presence is impossible for `2 ≤ s ≤ 28` under `pmin ≥ 29`. -/
theorem w12_pres_false_of_two_le_le28 {M s : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hs2 : 2 ≤ s) (hs28 : s ≤ 28) :
    ¬ (s ∈ Sumset M.primeFactors ∨ s - 1 ∈ Sumset M.primeFactors) := by
  intro hpres
  rcases w12_pres_imp_one_or_ge29 hpmin (by omega) hpres with h1 | h29 <;> omega

/-- Even tiny `< 60`: presence iff `E-1` is a prime factor of `M`. -/
theorem w12_tiny_pres_lt60_iff {M E : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hEven : Even E) (hE2 : 2 ≤ E) (hE60 : E < 60) :
    (E ∈ Sumset M.primeFactors ∨ E - 1 ∈ Sumset M.primeFactors) ↔
      E - 1 ∈ M.primeFactors := by
  constructor
  · rintro (h | h)
    · rcases primeFactors_sumset_lt_sixty hpmin h hE60 with h0 | hmem
      · omega
      · have hp : E.Prime := Nat.prime_of_mem_primeFactors hmem
        have hE29 : 29 ≤ E :=
          hpmin E hp (Nat.mem_primeFactors.mp hmem).2.1
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
        obtain ⟨l, hl⟩ := hEven
        omega
    · rcases primeFactors_sumset_lt_sixty hpmin h (by omega : E - 1 < 60) with
        h0 | hmem
      · omega
      · exact hmem
  · intro h
    right
    exact w12_mem_sumset_primeFactors_of_mem h

/-- Centre-cover of `s` implies prime-presence of `s` (via `small_char_M`). -/
theorem w12_pres_of_centreCover {M s : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hcov : w12CentreCover M s) (hs1 : 1 ≤ s) (hs841 : s < 841) (hsM : s < M) :
    s ∈ Sumset M.primeFactors ∨ s - 1 ∈ Sumset M.primeFactors := by
  obtain ⟨A, hc, hA1, hA2⟩ := hcov
  have hs : s ∈ Sumset M.properDivisors := hc ⟨hA1, hA2⟩
  exact (small_char_M (by omega) hs1 hs841 hsM hpmin).mp hs

/-- ℤ form of the small-t leftover: `t = σ - M - d·q` when `d·q ≤ cap`. -/
theorem w12_smallTZ_eq {M q : ℕ} (hdef : 0 < deficiency M)
    (hdq : dnat M * q ≤ cap M) :
    ((cap M - dnat M * q : ℕ) : ℤ) =
      (sigma M : ℤ) - (M : ℤ) - deficiency M * (q : ℤ) := by
  have hcap : ((cap M : ℕ) : ℤ) = (sigma M : ℤ) - (M : ℤ) := by
    unfold cap
    rw [Nat.cast_sub (sigma_ge_self M)]
  rw [Nat.cast_sub hdq, Nat.cast_mul, dnat_cast M hdef, hcap]

/-- **PRES-t gcd forcing (ℕ form)**: `gcd(M,σ(M)) ∣ t`. -/
theorem w12_gcd_dvd_smallT {M q : ℕ} (hdef : 0 < deficiency M)
    (hdq : dnat M * q ≤ cap M) :
    Nat.gcd M (sigma M) ∣ cap M - dnat M * q := by
  have htZ := w12_smallTZ_eq hdef hdq
  have hd : deficiency M = 2 * (M : ℤ) - (sigma M : ℤ) := by
    unfold deficiency
    push_cast
    ring
  have hgM : ((Nat.gcd M (sigma M) : ℕ) : ℤ) ∣ (M : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_left M (sigma M)
  have hgσ : ((Nat.gcd M (sigma M) : ℕ) : ℤ) ∣ (sigma M : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right M (sigma M)
  have hdiv := prest_dvd (g := ((Nat.gcd M (sigma M) : ℕ) : ℤ))
    (M := (M : ℤ)) (σ := (sigma M : ℤ)) (d := deficiency M) (q := (q : ℤ))
    (t := ((cap M - dnat M * q : ℕ) : ℤ)) hd htZ hgM hgσ
  exact_mod_cast hdiv

/-- **PRES-t mod-P congruence**: `P∣M ⟹ σ(M)(q+1) ≡ t [ZMOD P]`. -/
theorem w12_prest_modEq_smallT {M q P : ℕ} (hdef : 0 < deficiency M)
    (hdq : dnat M * q ≤ cap M) (hPM : P ∣ M) :
    (sigma M : ℤ) * ((q : ℤ) + 1) ≡ ((cap M - dnat M * q : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
  have htZ := w12_smallTZ_eq hdef hdq
  have hd : deficiency M = 2 * (M : ℤ) - (sigma M : ℤ) := by
    unfold deficiency
    push_cast
    ring
  have hP : (P : ℤ) ∣ (M : ℤ) := by exact_mod_cast hPM
  exact prest_modEq (P := (P : ℤ)) (M := (M : ℤ)) (σ := (sigma M : ℤ))
    (d := deficiency M) (q := (q : ℤ))
    (t := ((cap M - dnat M * q : ℕ) : ℤ)) hd htZ hP

/-- Mixed-sum wrapper: `ENat = s1 + q*s2` with `s1,s2 ∈ Σ(Prop M)` gives pp. -/
theorem w12_pp_of_mixed {M q s1 s2 : ℕ} (hadm : w606Adm M q)
    (hs1 : s1 ∈ Sumset M.properDivisors) (hs2 : s2 ∈ Sumset M.properDivisors)
    (hE : w8ENat M q = s1 + q * s2) : Pseudoperfect (M * q) := by
  have hadm' := hadm
  obtain ⟨hq, hqn, -, hM0, -, -, -, -⟩ := hadm'
  apply w8_pp_of_ENat_mem hq hqn hadm
  rw [hE]
  exact mixed_sumset hq.pos hqn hM0 hs1 hs2

/-- **Small-t mixed bypass (pp, not presence).** If the centre interval of
`M` covers `M+t-q` (`t=cap-dq`), then `M*q` is pseudoperfect via
`s1 = M+t-q`, `s2 = 1` in `mixed_sumset`. -/
theorem w12_pp_smallT_of_centre_mixed {M q A : ℕ} (hadm : w606Adm M q)
    (hEge : (M : ℤ) ≤ w8EInt M q)
    (hc : Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors)
    (hA1 : A ≤ M + (cap M - dnat M * q) - q)
    (hA2 : M + (cap M - dnat M * q) - q ≤ cap M - A) :
    Pseudoperfect (M * q) := by
  have hadm' := hadm
  obtain ⟨hq, hqn, -, hM0, -, hdef, hIlo, -⟩ := hadm'
  have hdq : dnat M * q ≤ cap M := w8_dq_le_cap_of_EgeM hdef hEge
  have htZ := w12_smallTZ_eq hdef hdq
  have hM1 : 1 < M := one_lt_of_admissible hq hM0 hIlo
  have hqM : q < M := by
    have hd1 : (1 : ℤ) ≤ deficiency M := hdef
    have hprod : ((q : ℤ) + 1) * 1 ≤ ((q : ℤ) + 1) * deficiency M :=
      mul_le_mul_of_nonneg_left hd1 (by positivity)
    unfold w8EInt at hEge
    have hz : (q : ℤ) < (M : ℤ) := by
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by positivity
      nlinarith
    exact_mod_cast hz
  have hs1 : (M + (cap M - dnat M * q) - q) ∈ Sumset M.properDivisors :=
    hc ⟨hA1, hA2⟩
  have hs2 : (1 : ℕ) ∈ Sumset M.properDivisors := by
    refine ⟨{1}, ?_, by simp⟩
    intro t ht
    rw [Finset.mem_singleton] at ht
    rw [ht, Nat.mem_properDivisors]
    exact ⟨one_dvd M, hM1⟩
  apply w12_pp_of_mixed hadm hs1 hs2
  have hEIntEq : w8EInt M q =
      (M : ℤ) + ((cap M - dnat M * q : ℕ) : ℤ) := by
    rw [htZ]
    unfold w8EInt deficiency
    push_cast
    ring
  have hEeqZ : ((w8ENat M q : ℕ) : ℤ) =
      ((M + (cap M - dnat M * q : ℕ) : ℕ) : ℤ) := by
    rw [w8ENat_cast hadm, hEIntEq, Nat.cast_add]
  have hEeq : w8ENat M q = M + (cap M - dnat M * q) := by exact_mod_cast hEeqZ
  rw [hEeq]
  have htq : q ≤ M + (cap M - dnat M * q) := by omega
  omega

/-- **H6 discharge** from centre-coverage-or-range residual plus the two
named presence residuals (tiny and d1top). -/
theorem w12_w8T4Char_of_centre (hC : w12T4CentreResid) (hT : w12TinyPresResid)
    (hD : w12D1PresResid) : w8T4Char := by
  intro M q hadm hRII hElt
  rcases hC M q hadm hRII hElt with hzone | htiny | hd1
  · left
    obtain ⟨A, hc, hA1, hA2⟩ := hzone
    exact ⟨A, hc, hA1, hA2⟩
  · right; left
    obtain ⟨h841, hEq, hEM⟩ := htiny
    exact ⟨h841, hEq, hEM, hT M q hadm hRII hElt h841 hEq hEM⟩
  · right; right; left
    obtain ⟨hσ, hMq, hq1t, hj841⟩ := hd1
    exact ⟨hσ, hMq, hq1t, hj841, hD M q hadm hRII hElt hσ hMq hq1t hj841⟩

/-- **H7 discharge** from the centre-or-support residual. -/
theorem w12_w8SmallTPres_of_centre (hCS : w12SmallTCentreOrSupport) :
    w8SmallTPres := by
  intro M q hadm hRII hEge ht88
  rcases hCS M q hadm hRII hEge ht88 with ht0 | ⟨ht1, htM, hcOrSupp⟩
  · exact Or.inl ht0
  · refine Or.inr ⟨ht1, htM, ?_⟩
    rcases hcOrSupp with hcov | hsupp
    · exact w12_pres_of_centreCover hRII hcov ht1 (by omega) htM
    · exact (w12_pres_iff_support88 hRII ht88).mpr (Or.inr hsupp)

end Erdos470
/- Axiom audit (agent wave12_04_t4char_alt_axioms): standard-3 only. -/
