import Erdos470.Final
import Erdos470.T4Leaves
import Erdos470.PresTails

set_option maxRecDepth 8192

/-!
Scratch (wave12_04, W12-D): H6 `w8T4Char` refutation of the literal statement,
repaired H6′ glue, and H7 `w8SmallTPres` reduction to named PRES-t residuals.

Compiled components:
* `w12_04_H6_disj_false`: under `cap M ≤ E`, `841 ≤ E`, `sigma M + 2 ≤ 2 * M`
  (i.e. `d ≥ 2`), `2 ≤ cap M`, none of the three Final H6 disjuncts can hold.
  Combined with the exact-arithmetic certificate
  `wave12_04_sliver_cert_strong.txt` (157 prime factors `≥ 29`, `101²`,
  `q₀ = 16529 > pmax = 983`, `1 ≤ δ = dq₀ − cap ≤ d`, so `cap ≤ E < M`,
  `E ≥ 841`, `d ≥ 2`, verified by `wave12_04_sliver_verify.py`), this refutes
  `w8T4Char` as stated in Final.lean (missing general-`d` sliver / top-mixed
  disjuncts). See `wave12_04_t4char.md` §2.
* `w12_04_primeFactors_sumset_lt88`, `w12_04_pres_route_of_odd`,
  `w12_04_route_not_bad`: classification of prime-factor subset sums `< 88`
  and the odd-`t` route form of presence (24 bad values have no route).
* `w12_04_t_odd`, `w12_04_t_lt_M`, `w12_04_gcd_dvd_t`: H7 glue
  (parity of `t`, `t < M`, `gcd(M,σ(M)) ∣ t` from `PresTails.prest_dvd`).
* `w12_04_w8SmallTPres_of_residuals`: H7 modulo the two named PRES-t
  residuals (bad-`t` nonexistence + good-`t` support forcing).
* `w12_04_topmixed_witness`, `w12_04_mem_of_gensliver`,
  `w12_04_T4Char'_of_residuals`, `w12_04_pp_of_T4Char'`:
  repaired H6′ (zone1 ∨ tiny ∨ d1top ∨ top-mixed ∨ general sliver)
  conditional discharge and its pseudoperfectness adapter.
-/

namespace Erdos470

open Finset

/-! ## 1. The literal H6 disjunction fails in the general-`d` sliver -/

/-- `2 ∉ Σ(Prop M)` for `pmin(M) ≥ 29` (via `small_char_M`). -/
theorem w12_04_two_notMem {M : ℕ} (hMpos : 0 < M) (hM2 : 2 < M)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) :
    (2 : ℕ) ∉ Sumset M.properDivisors := by
  intro h2
  have hchar := (small_char_M hMpos (by norm_num) (by norm_num) hM2 hpmin).mp h2
  rcases hchar with h | h <;>
    rcases primeFactors_sumset_zero_or_ge hpmin h with h0 | h29 <;> omega

/-- **Generic sliver refutation of the three Final H6 disjuncts.**
If `E = w8ENat M q ≥ cap M`, `E ≥ 841`, and `sigma M + 2 ≤ 2 * M`
(`d = 2M − σ(M) ≥ 2`), then: zone1 forces `A = 0`, hence `2 ∈ Σ(Prop M)`
(false); tiny forces `E < 841` (false); d1top forces `σ = 2M − 1` (false). -/
theorem w12_04_H6_disj_false {M q : ℕ} (hMpos : 0 < M) (hM2 : 2 < M)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hcap2 : 2 ≤ cap M) (hsig : sigma M + 2 ≤ 2 * M)
    (hE841 : 841 ≤ w8ENat M q) (hcapE : cap M ≤ w8ENat M q) :
    ¬ ((∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
        A ≤ w8ENat M q ∧ w8ENat M q ≤ cap M - A) ∨
      (w8ENat M q < 841 ∧ w8ENat M q < q ∧ w8ENat M q < M ∧
        (w8ENat M q ∈ Sumset M.primeFactors ∨
          w8ENat M q - 1 ∈ Sumset M.primeFactors)) ∨
      (sigma M = 2 * M - 1 ∧ M < q ∧ q < 2 * M - 1 ∧ q - M < 841 ∧
        ((q - M) ∈ Sumset M.primeFactors ∨
          (q - M) - 1 ∈ Sumset M.primeFactors))) := by
  rintro (⟨A, hc, hA1, hA2⟩ | ⟨h841, -, -, -⟩ | ⟨hσ, -, -, -, -⟩)
  · have hA0 : A = 0 := by omega
    subst hA0
    have h2mem : (2 : ℕ) ∈ Set.Icc 0 (cap M - 0) := ⟨Nat.zero_le _, by omega⟩
    exact w12_04_two_notMem hMpos hM2 hpmin (hc h2mem)
  · omega
  · omega

/-- Corollary (historical): the hypotheses above are incompatible with the
ORIGINAL literal three-disjunct H6 (now repaired in `Final.lean` to H6′;
the certificate in `wave12_04_sliver_cert_strong.txt` supplies them for an
explicit admissible pair; see md §2). Kept with the old disjunction inlined
as hypothesis `hOld`. -/
theorem w12_04_false_of_oldH6 {M q : ℕ} (hadm : w606Adm M q)
    (hRII : RegimeII M)
    (hM2 : 2 < M) (hcap2 : 2 ≤ cap M) (hsig : sigma M + 2 ≤ 2 * M)
    (hE841 : 841 ≤ w8ENat M q) (hcapE : cap M ≤ w8ENat M q)
    (hOld : (∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
        A ≤ w8ENat M q ∧ w8ENat M q ≤ cap M - A) ∨
      (w8ENat M q < 841 ∧ w8ENat M q < q ∧ w8ENat M q < M ∧
        (w8ENat M q ∈ Sumset M.primeFactors ∨
          w8ENat M q - 1 ∈ Sumset M.primeFactors)) ∨
      (sigma M = 2 * M - 1 ∧ M < q ∧ q < 2 * M - 1 ∧ q - M < 841 ∧
        ((q - M) ∈ Sumset M.primeFactors ∨
          (q - M) - 1 ∈ Sumset M.primeFactors))) : False := by
  have hMpos : 0 < M := hadm.2.2.2.1
  exact w12_04_H6_disj_false hMpos hM2 hRII hcap2 hsig hE841 hcapE hOld

/-! ## 2. Prime-factor subset sums `< 88`: classification and routes -/

/-- Subset sums `< 88` of distinct prime divisors (`≥ 29`) are `0`, a single
prime divisor, or a sum of two distinct prime divisors. (Three distinct such
primes are odd `≥ 29`, distinct, hence `≥ 29 + 31 + 33 = 93 > 87`.) -/
theorem w12_04_primeFactors_sumset_lt88 {M s : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hs : s ∈ Sumset M.primeFactors) (hs88 : s < 88) :
    s = 0 ∨ s ∈ M.primeFactors ∨
      ∃ p r : ℕ, p ∈ M.primeFactors ∧ r ∈ M.primeFactors ∧ p ≠ r ∧ p + r = s := by
  simp only [Sumset, Set.mem_setOf_eq] at hs
  obtain ⟨U, hU, hsum⟩ := hs
  by_cases hcard : U.card ≤ 2
  · have hc012 : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
    rcases hc012 with h | h | h
    · left
      have hUe : U = ∅ := Finset.card_eq_zero.mp h
      rw [hUe] at hsum
      simp at hsum
      exact hsum.symm
    · right; left
      obtain ⟨a, haU⟩ := Finset.card_eq_one.mp h
      rw [haU] at hU hsum
      simp at hsum
      rw [← hsum]
      exact hU (Finset.mem_singleton_self a)
    · right; right
      obtain ⟨a, b, hab, hUeq⟩ := Finset.card_eq_two.mp h
      have haU : a ∈ U := by rw [hUeq]; simp
      have hbU : b ∈ U := by rw [hUeq]; simp
      refine ⟨a, b, hU haU, hU hbU, hab, ?_⟩
      rw [hUeq, Finset.sum_pair hab] at hsum
      exact hsum
  · exfalso
    -- three distinct elements of U
    have haUcard : 0 < U.card := by omega
    obtain ⟨a, haU⟩ := Finset.card_pos.mp haUcard
    have hbcard : 0 < (U.erase a).card := by
      rw [Finset.card_erase_of_mem haU]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hbcard
    have hccard : 0 < ((U.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem haU]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hccard
    have hbU : b ∈ U := (Finset.mem_erase.mp hb).2
    have hcU : c ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have key : ∀ x : ℕ, x ∈ M.primeFactors → x.Prime ∧ 29 ≤ x ∧ Odd x := by
      intro x hx
      have hxP : x.Prime := Nat.prime_of_mem_primeFactors hx
      have hx29 : 29 ≤ x :=
        hpmin x hxP (Nat.mem_primeFactors.mp hx).2.1
      exact ⟨hxP, hx29, hxP.odd_of_ne_two (by omega)⟩
    obtain ⟨-, ha29, haodd⟩ := key a (hU haU)
    obtain ⟨-, hb29, hbodd⟩ := key b (hU hbU)
    obtain ⟨-, hc29, hodd⟩ := key c (hU hcU)
    obtain ⟨i, hi⟩ := haodd
    obtain ⟨j, hj⟩ := hbodd
    obtain ⟨k, hk⟩ := hodd
    have hsub : ({a, b, c} : Finset ℕ) ⊆ U := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact haU
      · exact hbU
      · exact hcU
    have hle : a + b + c ≤ ∑ t ∈ U, t := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (s := ({a, b, c} : Finset ℕ)) (t := U) (fun i _ _ => Nat.zero_le i)
      have hsum3 : ∑ t ∈ ({a, b, c} : Finset ℕ), t = a + b + c := by
        rw [Finset.sum_insert (by simp [Ne.symm hba, Ne.symm hca]),
          Finset.sum_pair (Ne.symm hcb)]
        ring
      rwa [hsum3] at h
    omega

/-- **Route form of presence for odd `t < 88`** (wave9_06 PRES-t routes):
`t` or `t − 1` a prime-factor subset sum implies
`t = 1 ∨ t ∣ M (prime divisor) ∨ t − 1 = p + r` (distinct prime divisors).
Parity kills the `t = p + r` and `t − 1 = p` shapes. -/
theorem w12_04_pres_route_of_odd {M t : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (htodd : Odd t) (ht88 : t < 88)
    (hpres : t ∈ Sumset M.primeFactors ∨ t - 1 ∈ Sumset M.primeFactors) :
    t = 1 ∨ t ∈ M.primeFactors ∨
      ∃ p r : ℕ, p ∈ M.primeFactors ∧ r ∈ M.primeFactors ∧ p ≠ r ∧ p + r = t - 1 := by
  obtain ⟨i, hi⟩ := htodd
  rcases hpres with h | h
  · rcases w12_04_primeFactors_sumset_lt88 hpmin h ht88 with h0 | hmem | hpair
    · omega
    · exact Or.inr (Or.inl hmem)
    · obtain ⟨p, r, hp, hr, -, hsum⟩ := hpair
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hrP : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hp29 : 29 ≤ p := hpmin p hpP (Nat.mem_primeFactors.mp hp).2.1
      have hr29 : 29 ≤ r := hpmin r hrP (Nat.mem_primeFactors.mp hr).2.1
      have hpodd : Odd p := hpP.odd_of_ne_two (by omega)
      have hrodd : Odd r := hrP.odd_of_ne_two (by omega)
      obtain ⟨a, ha⟩ := hpodd
      obtain ⟨b, hb⟩ := hrodd
      omega
  · rcases w12_04_primeFactors_sumset_lt88 hpmin h (by omega) with h0 | hmem | hpair
    · left; omega
    · have hpP : (t - 1).Prime := Nat.prime_of_mem_primeFactors hmem
      have hp29 : 29 ≤ t - 1 :=
        hpmin (t - 1) hpP (Nat.mem_primeFactors.mp hmem).2.1
      have hpodd : Odd (t - 1) := hpP.odd_of_ne_two (by omega)
      obtain ⟨a, ha⟩ := hpodd
      omega
    · exact Or.inr (Or.inr hpair)

/-- The 24 odd `t < 88` with **no abstract route** (wave9_06 §7 list;
verified by `wave12_04_table.py`). For these `t`, presence is impossible
for every `M` with `pmin ≥ 29`. -/
def w12_04_Bad (t : ℕ) : Prop :=
  t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 ∨ t = 11 ∨ t = 13 ∨ t = 15 ∨ t = 17 ∨
  t = 19 ∨ t = 21 ∨ t = 23 ∨ t = 25 ∨ t = 27 ∨ t = 33 ∨ t = 35 ∨ t = 39 ∨
  t = 45 ∨ t = 49 ∨ t = 51 ∨ t = 55 ∨ t = 57 ∨ t = 63 ∨ t = 65 ∨ t = 87

/-- **Bad `t` has no route** (finite check `t < 88`, odd; this is the Lean
counterpart of the python table in `wave12_04_t4char.md` §4). -/
theorem w12_04_route_not_bad {M t : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (ht88 : t < 88) (htodd : Odd t) (hbad : w12_04_Bad t)
    (hroute : t = 1 ∨ t ∈ M.primeFactors ∨
      ∃ p r : ℕ, p ∈ M.primeFactors ∧ r ∈ M.primeFactors ∧ p ≠ r ∧ p + r = t - 1) :
    False := by
  obtain ⟨k, hk⟩ := htodd
  simp only [w12_04_Bad] at hbad
  rcases hroute with h1 | hmem | ⟨p, r, hp, hr, hne, hs⟩
  · rw [h1] at hbad
    norm_num at hbad
  · have hpP : t.Prime := Nat.prime_of_mem_primeFactors hmem
    have ht29 : 29 ≤ t := hpmin t hpP (Nat.mem_primeFactors.mp hmem).2.1
    interval_cases t <;> norm_num at hbad <;> norm_num at hpP <;> norm_num at ht29 <;> omega
  · have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hrP : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hp29 : 29 ≤ p := hpmin p hpP (Nat.mem_primeFactors.mp hp).2.1
    have hr29 : 29 ≤ r := hpmin r hrP (Nat.mem_primeFactors.mp hr).2.1
    have hpup : p ≤ t - 1 - 29 := by omega
    have hr_eq : r = t - 1 - p := by omega
    subst hr_eq
    interval_cases t <;> interval_cases p <;> norm_num at hbad <;> norm_num at hpP <;>
      norm_num at hrP <;> norm_num at hne <;> norm_num at hp29 <;> norm_num at hr29 <;> omega

/-- Odd `t < 88` not in the bad list is one of the 20 good values. -/
theorem w12_04_odd_lt88_not_bad {t : ℕ} (ht88 : t < 88) (htodd : Odd t)
    (hbad : ¬ w12_04_Bad t) :
    t = 1 ∨ t = 29 ∨ t = 31 ∨ t = 37 ∨ t = 41 ∨ t = 43 ∨ t = 47 ∨ t = 53 ∨
    t = 59 ∨ t = 61 ∨ t = 67 ∨ t = 69 ∨ t = 71 ∨ t = 73 ∨ t = 75 ∨ t = 77 ∨
    t = 79 ∨ t = 81 ∨ t = 83 ∨ t = 85 := by
  obtain ⟨k, hk⟩ := htodd
  simp only [w12_04_Bad] at hbad
  interval_cases t <;> norm_num at hbad <;> norm_num <;> omega

/-! ## 3. H7 glue: parity of `t`, `t < M`, `gcd ∣ t` -/

/-- In the `E ≥ M` branch, `t = cap M − d·q` is odd
(`E = M + t` is even, `M` odd). -/
theorem w12_04_t_odd {M q : ℕ} (hadm : w606Adm M q)
    (hEge : (M : ℤ) ≤ w8EInt M q) :
    Odd (cap M - dnat M * q) := by
  have hadm' := hadm
  obtain ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩ := hadm'
  have hdqle : dnat M * q ≤ cap M := w8_dq_le_cap_of_EgeM hdef hEge
  have hcapZ : ((cap M : ℕ) : ℤ) = (M : ℤ) - deficiency M := by
    unfold cap deficiency
    rw [Nat.cast_sub (sigma_ge_self M)]
    push_cast
    ring
  have htZ : ((cap M - dnat M * q : ℕ) : ℤ) = w8EInt M q - (M : ℤ) := by
    have ht1 : ((cap M - dnat M * q : ℕ) : ℤ)
        = (cap M : ℤ) - (dnat M : ℤ) * (q : ℤ) := by
      rw [Nat.cast_sub hdqle]
      push_cast
      ring
    rw [ht1, hcapZ, dnat_cast M hdef]
    unfold w8EInt
    ring
  have heven : Even (w8EInt M q) := by
    unfold w8EInt
    exact even_excessInt hq hqodd hqn
  obtain ⟨ek, hek⟩ := heven
  obtain ⟨mk, hmk⟩ := hM
  have hMZ : ((M : ℕ) : ℤ) = 2 * (mk : ℤ) + 1 := by
    rw [hmk]
    push_cast
    ring
  have htZ2 : ((cap M - dnat M * q : ℕ) : ℤ) = 2 * ((ek : ℤ) - (mk : ℤ)) - 1 := by
    rw [htZ, hek, hMZ]
    ring
  have hoddZ : Odd (((cap M - dnat M * q : ℕ)) : ℤ) :=
    ⟨(ek : ℤ) - (mk : ℤ) - 1, by rw [htZ2]; ring⟩
  obtain ⟨k, hk⟩ := hoddZ
  have hk0 : 0 ≤ k := by
    have hnn := Int.natCast_nonneg (cap M - dnat M * q)
    linarith
  refine ⟨k.toNat, ?_⟩
  have hcast : ((cap M - dnat M * q : ℕ) : ℤ) = ((2 * k.toNat + 1 : ℕ) : ℤ) := by
    rw [hk]
    push_cast
    rw [Int.toNat_of_nonneg hk0]
  exact_mod_cast hcast

/-- In the `E ≥ M` branch with `t < 88`, `t < M` for Regime-II admissible `M`. -/
theorem w12_04_t_lt_M {M q : ℕ} (hadm : w606Adm M q) (hRII : RegimeII M)
    (ht88 : cap M - dnat M * q < 88) :
    cap M - dnat M * q < M := by
  have hadm' := hadm
  obtain ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩ := hadm'
  have hM1 : 1 < M := one_lt_of_admissible hq hM0 hIlo
  obtain ⟨p, hpP, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
  have hp29 : 29 ≤ p := hRII p hpP hpdvd
  have hMne : M ≠ p := by
    intro hMp
    have hσp : sigma M = p + 1 := by rw [hMp]; exact sigma_prime p hpP
    have hIp : I M ≤ (30 : ℚ) / 29 := by
      have h1 : I M = ((p : ℚ) + 1) / (p : ℚ) := by
        unfold I
        rw [hσp, hMp]
        push_cast
        ring
      have hp29q : (29 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp29
      have h2 : (1 : ℚ) / (p : ℚ) ≤ 1 / 29 :=
        one_div_le_one_div_of_le (by norm_num) hp29q
      have h3 : ((p : ℚ) + 1) / (p : ℚ) = 1 + 1 / (p : ℚ) := by
        field_simp
      rw [h1, h3]
      linarith
    have hT := T_ge_three_half (w8_prime_ge_three hq hqodd)
    linarith
  obtain ⟨k, hk⟩ := hpdvd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0] at hk; omega
    · exact h0
  have hkne1 : k ≠ 1 := by
    intro hk1
    apply hMne
    rw [hk, hk1, mul_one]
  have hkodd : Odd k := by
    have hoddMul : Odd (p * k) := hk ▸ hM
    exact (Nat.odd_mul.mp hoddMul).2
  obtain ⟨i, hi⟩ := hkodd
  have hk3 : 3 ≤ k := by omega
  have hM87 : 87 ≤ M := by
    calc (87 : ℕ) = 29 * 3 := rfl
      _ ≤ p * k := Nat.mul_le_mul hp29 hk3
      _ = M := hk.symm
  by_contra hnot
  push_neg at hnot
  have hMeq : M = 87 := by omega
  have h3dvd : (3 : ℕ) ∣ M := ⟨29, by omega⟩
  have h29 := hRII 3 (by norm_num) h3dvd
  norm_num at h29

/-- `gcd(M, σ(M)) ∣ t` in the `E ≥ M` branch (ℕ form of
`PresTails.prest_dvd`). -/
theorem w12_04_gcd_dvd_t {M q : ℕ} (hadm : w606Adm M q)
    (hEge : (M : ℤ) ≤ w8EInt M q) :
    Nat.gcd M (sigma M) ∣ cap M - dnat M * q := by
  have hadm' := hadm
  obtain ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩ := hadm'
  have hdqle : dnat M * q ≤ cap M := w8_dq_le_cap_of_EgeM hdef hEge
  have hcapZ : ((cap M : ℕ) : ℤ) = (sigma M : ℤ) - (M : ℤ) := by
    unfold cap
    rw [Nat.cast_sub (sigma_ge_self M)]
  have htZ : ((cap M - dnat M * q : ℕ) : ℤ)
      = (sigma M : ℤ) - (M : ℤ) - deficiency M * (q : ℤ) := by
    rw [Nat.cast_sub hdqle, hcapZ]
    push_cast
    rw [dnat_cast M hdef]
  have h := prest_dvd (g := ((Nat.gcd M (sigma M) : ℕ) : ℤ)) (M := (M : ℤ))
    (σ := ((sigma M : ℕ) : ℤ)) (d := deficiency M) (q := (q : ℤ))
    (t := ((cap M - dnat M * q : ℕ) : ℤ))
    (by unfold deficiency; ring) htZ
    (by exact_mod_cast Nat.gcd_dvd_left M (sigma M))
    (by exact_mod_cast Nat.gcd_dvd_right M (sigma M))
  exact_mod_cast h

/-! ## 4. H7 modulo named PRES-t residuals -/

/-- **PRES-t(a)**: no admissible Regime-II `E ≥ M` pair has `t` in the
bad list (the 24 odd values `< 88` with no route; presence for them is
impossible by `w12_04_route_not_bad`, so this is pair-nonexistence). -/
def w12_04_PresTBadNonexist : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M → (M : ℤ) ≤ w8EInt M q →
    cap M - dnat M * q < 88 → ¬ w12_04_Bad (cap M - dnat M * q)

/-- **PRES-t(b)**: support forcing at good `t ≥ 1` — `t` or `t − 1` is a
subset sum of distinct prime divisors of `M`. -/
def w12_04_PresTGoodSupport : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M → (M : ℤ) ≤ w8EInt M q →
    cap M - dnat M * q < 88 → 1 ≤ cap M - dnat M * q →
    ¬ w12_04_Bad (cap M - dnat M * q) →
    (cap M - dnat M * q ∈ Sumset M.primeFactors ∨
      cap M - dnat M * q - 1 ∈ Sumset M.primeFactors)

/-- **H7 discharged modulo PRES-t(a)+(b)**: `w8SmallTPres` follows, with
`t` odd, `t < M`, and `gcd(M,σ(M)) ∣ t` from §3. -/
theorem w12_04_w8SmallTPres_of_residuals
    (hBad : w12_04_PresTBadNonexist) (hGood : w12_04_PresTGoodSupport) :
    w8SmallTPres := by
  intro M q hadm hRII hEge ht88
  by_cases ht0 : cap M - dnat M * q = 0
  · exact Or.inl ht0
  · right
    have ht1 : 1 ≤ cap M - dnat M * q := by omega
    exact ⟨ht1, w12_04_t_lt_M hadm hRII ht88,
      hGood M q hadm hRII hEge ht88 ht1 (hBad M q hadm hRII hEge ht88)⟩

/-- Route form of the H7 residual conclusion (wave9_06 §7 equation). -/
theorem w12_04_presT_route_of_residuals
    (hBad : w12_04_PresTBadNonexist) (hGood : w12_04_PresTGoodSupport)
    {M q : ℕ} (hadm : w606Adm M q) (hRII : RegimeII M)
    (hEge : (M : ℤ) ≤ w8EInt M q) (ht88 : cap M - dnat M * q < 88)
    (ht1 : 1 ≤ cap M - dnat M * q) :
    cap M - dnat M * q = 1 ∨ cap M - dnat M * q ∈ M.primeFactors ∨
      ∃ p r : ℕ, p ∈ M.primeFactors ∧ r ∈ M.primeFactors ∧ p ≠ r ∧
        p + r = cap M - dnat M * q - 1 := by
  exact w12_04_pres_route_of_odd hRII (w12_04_t_odd hadm hEge) ht88
    (hGood M q hadm hRII hEge ht88 ht1 (hBad M q hadm hRII hEge ht88))

/-! ## 5. Repaired H6′: top-mixed witness, general sliver, conditional form -/

/-- Top-mixed arithmetic: if `E ≥ A(q+1)`, `A + q ≤ cap − A + 1` and
`E − A < (cap − A + 1)·q`, then `E = s₁ + q·s₂` with `s₁, s₂ ∈ [A, cap − A]`
(take `s₂ = (E − A)/q`, `s₁ = E − q·s₂ ∈ [A, A+q)`). -/
theorem w12_04_topmixed_witness {q E A C : ℕ} (hq : 0 < q) (hAE : A ≤ E)
    (hAge : A * (q + 1) ≤ E) (hAsum : A + q ≤ C - A + 1)
    (hEtop : E - A < (C - A + 1) * q) :
    ∃ s1 s2 : ℕ, s1 ∈ Set.Icc A (C - A) ∧ s2 ∈ Set.Icc A (C - A) ∧
      E = s1 + q * s2 := by
  have hAge' : A * q + A ≤ E := by
    rw [mul_add, mul_one] at hAge
    exact hAge
  refine ⟨E - q * ((E - A) / q), (E - A) / q, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have hle : A * q ≤ E - A := by omega
    have h2 := (Nat.le_div_iff_mul_le hq).mpr hle
    have h3 : q * ((E - A) / q) ≤ E - A := by
      have := Nat.div_add_mod (E - A) q
      omega
    omega
  · have hmodlt : (E - A) % q < q := Nat.mod_lt _ hq
    have hdm := Nat.div_add_mod (E - A) q
    omega
  · have hle : A * q ≤ E - A := by omega
    exact (Nat.le_div_iff_mul_le hq).mpr hle
  · have hlt : (E - A) / q < C - A + 1 := (Nat.div_lt_iff_lt_mul hq).mpr hEtop
    omega
  · have h3 : q * ((E - A) / q) ≤ E - A := by
      have := Nat.div_add_mod (E - A) q
      omega
    omega

/-- General-`d` sliver membership: if `E ≤ cap M`, `j = cap M − E < 841`,
`j < M`, and `j`/`j−1` is a prime-factor subset sum, then
`E ∈ Σ(Prop (M·q))` (complementation in `M`, then monotonicity). -/
theorem w12_04_mem_of_gensliver {M q E : ℕ} (hMpos : 0 < M) (hqpos : 0 < q)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hEcap : E ≤ cap M) (hcapM : cap M < M) (hj841 : cap M - E < 841)
    (hpres : cap M - E ∈ Sumset M.primeFactors ∨
      cap M - E - 1 ∈ Sumset M.primeFactors) :
    E ∈ Sumset (M * q).properDivisors := by
  have hjM : cap M - E < M := by omega
  have hjmem : cap M - E ∈ Sumset M.properDivisors := by
    by_cases hj0 : cap M - E = 0
    · rw [hj0]
      exact Sumset.zero _
    · exact (small_char_M hMpos (by omega) hj841 hjM hpmin).mpr hpres
  have hEmem : E ∈ Sumset M.properDivisors := by
    have hiff := (Sumset.compl_iff (S := M.properDivisors) (t := E)
      (by rw [sum_properDivisors]; exact hEcap))
    apply hiff.mpr
    rwa [sum_properDivisors]
  exact Sumset.mono (properDivisors_subset_mul hqpos) hEmem

/-- **Repaired H6′** (5 disjuncts): Final's zone1 / tiny / d1top, plus
top-mixed (`T4.top_mixed` witness) and the general-`d` sliver
(`cap M − E` prime presence). The literal `w8T4Char` is refuted in §1;
its d1top disjunct is the `d = 1` special case of the sliver. -/
def w12_04_T4Char' : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M → w8EInt M q < (M : ℤ) →
    (∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ w8ENat M q ∧ w8ENat M q ≤ cap M - A) ∨
    (w8ENat M q < 841 ∧ w8ENat M q < q ∧ w8ENat M q < M ∧
      (w8ENat M q ∈ Sumset M.primeFactors ∨
        w8ENat M q - 1 ∈ Sumset M.primeFactors)) ∨
    (sigma M = 2 * M - 1 ∧ M < q ∧ q < 2 * M - 1 ∧ q - M < 841 ∧
      ((q - M) ∈ Sumset M.primeFactors ∨
        (q - M) - 1 ∈ Sumset M.primeFactors)) ∨
    (∃ A s1 s2 : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      s1 ∈ Set.Icc A (cap M - A) ∧ s2 ∈ Set.Icc A (cap M - A) ∧
      w8ENat M q = s1 + q * s2) ∨
    (w8ENat M q ≤ cap M ∧ cap M - w8ENat M q < 841 ∧ w8ENat M q < M ∧
      (cap M - w8ENat M q ∈ Sumset M.primeFactors ∨
        cap M - w8ENat M q - 1 ∈ Sumset M.primeFactors))

/-- **CENTRE-M**: an interval-only centre for `M` with seed `≤ 841`
(no size-vs-`dq` condition; the `E < M` leaf does not need it). -/
def w12_04_CentreM : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M →
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧ A ≤ 841

/-- **PRES-E** (tiny presence below the seed): `E < A` forces `E < q` and
prime presence at `E`. -/
def w12_04_PresEtiny : Prop :=
  ∀ M q A : ℕ, w606Adm M q → RegimeII M → w8EInt M q < (M : ℤ) →
    Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors → A ≤ 841 →
    w8ENat M q < A →
    w8ENat M q < q ∧
    (w8ENat M q ∈ Sumset M.primeFactors ∨
      w8ENat M q - 1 ∈ Sumset M.primeFactors)

/-- **PRES-J** (sliver presence): in the sliver `cap − A < E ≤ cap`,
the complement `j = cap − E` has prime presence. -/
def w12_04_PresJ : Prop :=
  ∀ M q A : ℕ, w606Adm M q → RegimeII M → w8EInt M q < (M : ℤ) →
    Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors → A ≤ 841 →
    w8ENat M q ≤ cap M → cap M - A < w8ENat M q →
    (cap M - w8ENat M q ∈ Sumset M.primeFactors ∨
      cap M - w8ENat M q - 1 ∈ Sumset M.primeFactors)

/-- **PRES-TOP**: in the upper sliver `E > cap`, the top-mixed arithmetic
hypotheses of `w12_04_topmixed_witness` hold at the centre seed `A`. -/
def w12_04_PresTop : Prop :=
  ∀ M q A : ℕ, w606Adm M q → RegimeII M → w8EInt M q < (M : ℤ) →
    Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors → A ≤ 841 →
    cap M < w8ENat M q → cap M - A < w8ENat M q →
    A * (q + 1) ≤ w8ENat M q ∧ A + q ≤ cap M - A + 1 ∧
    w8ENat M q - A < (cap M - A + 1) * q

/-- **Repaired H6′ modulo CENTRE-M + PRES-E + PRES-J + PRES-TOP.**
Case split on `E` against the centre interval `[A, cap − A]`. -/
theorem w12_04_T4Char'_of_residuals (hC : w12_04_CentreM)
    (hE : w12_04_PresEtiny) (hJ : w12_04_PresJ) (hTop : w12_04_PresTop) :
    w12_04_T4Char' := by
  intro M q hadm hRII hElt
  obtain ⟨A, hc, hA841⟩ := hC M q hadm hRII
  have hadm' := hadm
  obtain ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩ := hadm'
  have hEM : w8ENat M q < M := by
    have hcast := w8ENat_cast hadm
    have hlt : ((w8ENat M q : ℕ) : ℤ) < (M : ℤ) := by
      rw [hcast]; exact hElt
    exact_mod_cast hlt
  by_cases hzone : w8ENat M q ∈ Set.Icc A (cap M - A)
  · exact Or.inl ⟨A, hc, hzone.1, hzone.2⟩
  · rw [Set.mem_Icc] at hzone
    have hcases : w8ENat M q < A ∨ cap M - A < w8ENat M q := by omega
    rcases hcases with hlt | hgt
    · obtain ⟨hEq, hpres⟩ := hE M q A hadm hRII hElt hc hA841 hlt
      exact Or.inr (Or.inl ⟨by omega, hEq, hEM, hpres⟩)
    · by_cases hEcap : w8ENat M q ≤ cap M
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hEcap, ?_, hEM, ?_⟩)))
        · have hjA : cap M - w8ENat M q < A := by omega
          omega
        · exact hJ M q A hadm hRII hElt hc hA841 hEcap hgt
      · push_neg at hEcap
        obtain ⟨h1, h2, h3⟩ := hTop M q A hadm hRII hElt hc hA841 hEcap hgt
        obtain ⟨s1, s2, hs1, hs2, hEeq⟩ :=
          w12_04_topmixed_witness hq.pos (by omega) h1 h2 h3
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨A, s1, s2, hc, hs1, hs2, hEeq⟩)))

/-- **Adapter**: repaired H6′ `w12_04_T4Char'` ⟹ Assembly `hT4` shape
(pseudoperfect in the `E < M` leaf), via `zone1`, `tiny_char`,
`d1top_prime_char`, `top_mixed`, and `w12_04_mem_of_gensliver`. -/
theorem w12_04_pp_of_T4Char' (hT4 : w12_04_T4Char') :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) →
      Pseudoperfect (M * q) := by
  intro M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRII hElt
  have hadm : w606Adm M q := ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩
  have hEge1 : 1 ≤ w8ENat M q := by
    have hpos := w606_excess_pos_of_adm hadm
    have hcast := w8ENat_cast hadm
    have h1 : (1 : ℤ) ≤ ((w8ENat M q : ℕ) : ℤ) := by
      rw [hcast]; unfold w8EInt at hpos ⊢; omega
    exact_mod_cast h1
  have hElt' : w8EInt M q < (M : ℤ) := hElt
  rcases hT4 M q hadm hRII hElt' with hzone | htiny | hd1 | htop | hsliver
  · obtain ⟨A, hc, hA1, hA2⟩ := hzone
    exact w8_pp_of_ENat_mem hq hqn hadm (zone1 hq.pos hc ⟨hA1, hA2⟩)
  · obtain ⟨h841, hEq, hEM, hpres⟩ := htiny
    exact w8_pp_of_ENat_mem hq hqn hadm
      ((tiny_char hM0 hq hEge1 h841 hEq hEM hRII).mpr hpres)
  · obtain ⟨hσ, hMq, hq1t, hj841, hpres⟩ := hd1
    have hmem : (2 * M - q - 1) ∈ Sumset (M * q).properDivisors :=
      (d1top_prime_char hM0 hσ hq hqn hMq hq1t hj841 hRII).mpr hpres
    have hEeq : w8ENat M q = 2 * M - q - 1 := by
      have hdef1 : deficiency M = 1 := by
        unfold deficiency
        have hσZ : ((sigma M : ℕ) : ℤ) = 2 * (M : ℤ) - 1 := by
          rw [hσ]
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        linarith
      have hcast := w8ENat_cast hadm
      have hright : ((2 * M - q - 1 : ℕ) : ℤ) = w8EInt M q := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        unfold w8EInt
        rw [hdef1]
        ring
      have h2 : ((w8ENat M q : ℕ) : ℤ) = ((2 * M - q - 1 : ℕ) : ℤ) := by
        rw [hcast, hright]
      exact_mod_cast h2
    rw [← hEeq] at hmem
    exact w8_pp_of_ENat_mem hq hqn hadm hmem
  · obtain ⟨A, s1, s2, hc, hs1, hs2, hEeq⟩ := htop
    exact w8_pp_of_ENat_mem hq hqn hadm
      (top_mixed hq.pos hqn hM0 hc hs1 hs2 hEeq)
  · obtain ⟨hEcap, hj841, hEM, hpres⟩ := hsliver
    have hcapM : cap M < M := by
      have hσlt : sigma M < 2 * M := by
        have h1 : (sigma M : ℤ) < 2 * (M : ℤ) := by
          have hd := hdef
          unfold deficiency at hd
          linarith
        exact_mod_cast h1
      unfold cap
      omega
    exact w8_pp_of_ENat_mem hq hqn hadm
      (w12_04_mem_of_gensliver hM0 hq.pos hRII hEcap hcapM hj841 hpres)

/-- **Coordinator alias (wave12)**: Final's `w8T4Char` was repaired to the
H6′ 5-disjunct form (identical body to `w12_04_T4Char'`), so the residuals
theorem discharges the Final hypothesis directly. -/
theorem w12_04_w8T4Char_of_residuals (hC : w12_04_CentreM)
    (hE : w12_04_PresEtiny) (hJ : w12_04_PresJ) (hTop : w12_04_PresTop) :
    w8T4Char :=
  w12_04_T4Char'_of_residuals hC hE hJ hTop

end Erdos470
