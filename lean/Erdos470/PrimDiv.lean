import Erdos470.Sigma
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq

/-!
# W6-B2: elementary prime-index primitive divisor lemma

Mathlib (pinned v4.33.0-rc1) has **no** Zsigmondy theorem
(`grep -ri zsigmondy` on the whole tree: no hits; only
`orderOf_dvd_card_sub_one` and Fermat basics in
`Mathlib/FieldTheory/Finite/Basic.lean`).  The prime-index case is,
however, elementary and is proved here from scratch.

For primes `p, ℓ`, let `Φ ℓ p = 1 + p + … + p^(ℓ-1) = (p^ℓ-1)/(p-1)`
(the file writes `Phi p ℓ`).  Any prime divisor `q` of `Φ` with
`q ≠ ℓ` has `orderOf (p : ZMod q) = ℓ` (order divides the prime `ℓ`,
and order `1` forces `q ∣ ℓ`), hence `ℓ ∣ q - 1`.

Exact exception classification:
* `ℓ` odd: **no exceptions**.  If `ℓ ∤ Φ`, any prime divisor works.
  If `ℓ ∣ Φ`, then `p ≡ 1 [MOD ℓ]` (Fermat in `ZMod ℓ`), and a
  binomial expansion mod `ℓ²` gives `Φ ≡ ℓ [MOD ℓ²]`, i.e.
  `ℓ² ∤ Φ` (the needed case of LTE, `v_ℓ(Φ) = 1`).  Since
  `Φ > ℓ`, the cofactor `Φ/ℓ > 1` has a prime divisor `q ≠ ℓ`.
* `ℓ = 2`: `Φ = p + 1`.  A suitable `q` exists iff `p + 1` is not a
  power of `2` (then `p+1` has an odd prime divisor, and every odd
  prime is `≡ 1 [MOD 2]`).  If `p + 1 = 2^k`, every prime divisor
  of `Φ` is `2 ≢ 1 [MOD 2]`: sharp exception.
  (Also note `ℓ = 2, p = 2`: `Φ = 3`, works.)

Corollary for `σ`: if prime `ℓ ∣ α + 1` then `Φ p ℓ ∣ σ(p^α)`
(polynomial/geometric divisibility `(p^ℓ-1) ∣ (p^(α+1)-1)`, cancel
`p-1`), hence `σ(p^α)` has a prime divisor `q ≡ 1 [MOD ℓ]`, with the
same single exception pattern (`ℓ = 2` and `p + 1` a power of `2`).
-/

namespace Erdos470

open Finset

/-- `Φ_ℓ(p) = 1 + p + … + p^(ℓ-1)`. Arguments are `(p, ℓ)`. -/
def Phi (p ℓ : ℕ) : ℕ := ∑ i ∈ Finset.range ℓ, p ^ i

/-- `ℓ ∣ q - 1` (with `1 ≤ q`) gives `q ≡ 1 [MOD ℓ]`. -/
theorem modEq_one_of_dvd_sub_one {ℓ q : ℕ} (hq : 1 ≤ q) (h : ℓ ∣ q - 1) :
    q ≡ 1 [MOD ℓ] :=
  ((Nat.modEq_iff_dvd' hq).mpr h).symm

/-- Cast of `Φ` into `ZMod q` as a sum of powers. -/
theorem cast_phi_eq_sum (p ℓ q : ℕ) :
    ((Phi p ℓ : ℕ) : ZMod q) = ∑ i ∈ Finset.range ℓ, (p : ZMod q) ^ i := by
  simp [Phi, Nat.cast_sum]

/-- **Key lemma.**  A prime divisor `q ≠ ℓ` of `Φ p ℓ` satisfies
`ℓ ∣ q - 1`, for prime `ℓ`.  No primality of `p` is needed. -/
theorem dvd_sub_one_of_prime_dvd_phi {p ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime)
    (h : q ∣ Phi p ℓ) (hne : q ≠ ℓ) : ℓ ∣ q - 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  set a : ZMod q := (p : ZMod q) with ha_def
  have hsum : ∑ i ∈ Finset.range ℓ, a ^ i = 0 := by
    have h0 : ((Phi p ℓ : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [cast_phi_eq_sum] at h0
    exact h0
  have ha0 : a ≠ 0 := by
    intro ha0
    obtain ⟨ℓ', hℓ'⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne_zero
    rw [hℓ', Finset.sum_range_succ'] at hsum
    simp [ha0] at hsum
  have hpow : a ^ ℓ = 1 := by
    have hg := geom_sum_mul a ℓ
    rw [hsum, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  have hord_dvd : orderOf a ∣ ℓ := orderOf_dvd_iff_pow_eq_one.mpr hpow
  rcases (Nat.dvd_prime hℓ).mp hord_dvd with h1 | hℓord
  · -- order 1: a = 1, sum = ℓ = 0 in ZMod q, so q ∣ ℓ, so q = ℓ: contradiction.
    have ha1 : a = 1 := orderOf_eq_one_iff.mp h1
    rw [ha1] at hsum
    simp at hsum
    have hqℓ : q ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ q).mp (by exact_mod_cast hsum)
    rcases (Nat.dvd_prime hℓ).mp hqℓ with hq1 | hqℓ'
    · exact absurd hq1 hq.ne_one
    · exact absurd hqℓ' hne
  · have h2 := ZMod.orderOf_dvd_card_sub_one (p := q) (a := a) ha0
    rwa [hℓord] at h2

/-- `Φ p ℓ > ℓ` for `p, ℓ ≥ 2`: compare with the constant sum `ℓ`,
strict at the index `1 ∈ range ℓ`. -/
theorem lt_phi {p ℓ : ℕ} (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) : ℓ < Phi p ℓ := by
  have h := Finset.sum_lt_sum (s := Finset.range ℓ) (f := fun _ : ℕ => (1 : ℕ))
    (g := fun i : ℕ => p ^ i)
    (by intro i _; exact Nat.one_le_pow i p (by omega))
    (by
      refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      show (1 : ℕ) < p ^ 1
      rw [pow_one]; omega)
  simpa [Phi] using h

/-- If prime `ℓ ∣ Φ p ℓ` then `p ≡ 1 [MOD ℓ]`.
In `ZMod ℓ`: `(a-1) * ∑ a^i = a^ℓ - 1 = a - 1` (Fermat), and the sum
is `0`, so `a = 1`. -/
theorem one_modEq_of_dvd_phi {p ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ Phi p ℓ) :
    p ≡ 1 [MOD ℓ] := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hsum : ∑ i ∈ Finset.range ℓ, (p : ZMod ℓ) ^ i = 0 := by
    have h0 : ((Phi p ℓ : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rwa [cast_phi_eq_sum] at h0
  have hg := geom_sum_mul (p : ZMod ℓ) ℓ
  rw [hsum, ZMod.pow_card] at hg
  have ha1 : (p : ZMod ℓ) = 1 := by
    have : (p : ZMod ℓ) - 1 = 0 := by simpa using hg.symm
    exact sub_eq_zero.mp this
  exact (ZMod.natCast_eq_natCast_iff p 1 ℓ).mp (by exact_mod_cast ha1)

/-- The LTE step for odd prime index: if `ℓ ∣ Φ p ℓ` with `ℓ` odd
prime, then `ℓ² ∤ Φ p ℓ`.  Indeed writing `p = 1 + ℓt`, each
`p^i ≡ 1 + iℓt [MOD ℓ²]`, so `Φ ≡ ℓ + ℓt·(∑_{i<ℓ} i) ≡ ℓ [MOD ℓ²]`
because `ℓ ∣ ∑_{i<ℓ} i` (Gauss sum, `ℓ` odd). -/
theorem not_sq_dvd_phi {p ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (h : ℓ ∣ Phi p ℓ) : ¬ ℓ ^ 2 ∣ Phi p ℓ := by
  intro hsq
  have hp1 : p ≡ 1 [MOD ℓ] := one_modEq_of_dvd_phi hℓ h
  have hppos : 0 < p := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · subst hp0
      have hd : ℓ ∣ 1 := by
        have hdd := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp hp1
        simpa using hdd
      exact absurd (Nat.dvd_one.mp hd) hℓ.ne_one
    · exact hp0
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hppos).mp hp1.symm
  -- ht : p - 1 = ℓ * t
  have hp_eq : p = 1 + ℓ * t := by omega
  -- ℓ ∣ ∑_{i<ℓ} i
  have hℓS : ℓ ∣ ∑ i ∈ Finset.range ℓ, i := by
    have h2 := Finset.sum_range_id_mul_two ℓ
    have hdvd : ℓ ∣ (∑ i ∈ Finset.range ℓ, i) * 2 := by
      rw [h2]; exact dvd_mul_right ℓ (ℓ - 1)
    rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with hcase | hcase
    · exact hcase
    · rcases (Nat.dvd_prime Nat.prime_two).mp hcase with h1 | h1
      · exact absurd h1 hℓ.ne_one
      · exact absurd h1 hℓ2
  -- Work in ZMod (ℓ^2).
  haveI : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
  set c : ZMod (ℓ ^ 2) := (ℓ : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) with hc_def
  have hpz : (p : ZMod (ℓ ^ 2)) = 1 + c := by
    rw [hp_eq]; push_cast [hc_def]; ring
  have hc2 : c * c = 0 := by
    have hℓz : ((ℓ : ZMod (ℓ ^ 2))) ^ 2 = 0 := by
      have hcast : (((ℓ ^ 2 : ℕ)) : ZMod (ℓ ^ 2)) = 0 := ZMod.natCast_self _
      push_cast at hcast
      exact hcast
    calc c * c = ((ℓ : ZMod (ℓ ^ 2))) ^ 2 * (t : ZMod (ℓ ^ 2)) ^ 2 := by
          rw [hc_def]; ring
      _ = 0 := by rw [hℓz]; simp
  have hpow : ∀ i : ℕ, (p : ZMod (ℓ ^ 2)) ^ i = 1 + (i : ZMod (ℓ ^ 2)) * c := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hexpand : (1 + (i : ZMod (ℓ ^ 2)) * c) * (1 + c)
          = 1 + ((i + 1 : ℕ) : ZMod (ℓ ^ 2)) * c + (i : ZMod (ℓ ^ 2)) * (c * c) := by
        push_cast; ring
      calc (p : ZMod (ℓ ^ 2)) ^ (i + 1)
          = (1 + (i : ZMod (ℓ ^ 2)) * c) * (1 + c) := by
            have ih' : (1 + c : ZMod (ℓ ^ 2)) ^ i = 1 + (i : ZMod (ℓ ^ 2)) * c := by
              rw [← hpz]; exact ih
            simp only [pow_succ, hpz, ih']
        _ = 1 + ((i + 1 : ℕ) : ZMod (ℓ ^ 2)) * c := by
            rw [hexpand, hc2]; simp
  have hcastΦ : ((Phi p ℓ : ℕ) : ZMod (ℓ ^ 2))
      = ∑ i ∈ Finset.range ℓ, (p : ZMod (ℓ ^ 2)) ^ i := cast_phi_eq_sum p ℓ (ℓ ^ 2)
  have hSc : ((∑ i ∈ Finset.range ℓ, i : ℕ) : ZMod (ℓ ^ 2)) * c = 0 := by
    obtain ⟨s, hs⟩ := hℓS
    have heq : ((∑ i ∈ Finset.range ℓ, i : ℕ) : ZMod (ℓ ^ 2)) * c
        = (((ℓ ^ 2) * (s * t) : ℕ) : ZMod (ℓ ^ 2)) := by
      rw [hs]; push_cast [hc_def]; ring
    rw [heq]
    simp [Nat.cast_mul]
  have hsum_eq : ∑ i ∈ Finset.range ℓ, (p : ZMod (ℓ ^ 2)) ^ i
      = (ℓ : ZMod (ℓ ^ 2)) := by
    rw [Finset.sum_congr rfl (fun i _ => hpow i), Finset.sum_add_distrib]
    have hconst : ∑ _i ∈ Finset.range ℓ, (1 : ZMod (ℓ ^ 2)) = (ℓ : ZMod (ℓ ^ 2)) := by
      simp
    rw [hconst, ← Finset.sum_mul, ← Nat.cast_sum, hSc, add_zero]
  have hcast0 : ((Phi p ℓ : ℕ) : ZMod (ℓ ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hsq
  rw [hcastΦ, hsum_eq] at hcast0
  have hdvd : ℓ ^ 2 ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ (ℓ ^ 2)).mp hcast0
  have hle : ℓ ^ 2 ≤ ℓ := Nat.le_of_dvd hℓ.pos hdvd
  have hlt : ℓ < ℓ ^ 2 := by
    rw [pow_two]
    calc ℓ = ℓ * 1 := (mul_one ℓ).symm
      _ < ℓ * ℓ := mul_lt_mul_of_pos_left hℓ.one_lt hℓ.pos
  omega

/-- Odd prime index: `Φ p ℓ` is **not** a power of `ℓ`. -/
theorem phi_ne_pow_of_odd {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (k : ℕ) : Phi p ℓ ≠ ℓ ^ k := by
  intro h
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exfalso; subst hk; simp at h
      have hlt := lt_phi hp.two_le hℓ.two_le
      have h2ℓ := hℓ.two_le; omega
    · omega⟩
  have hdvd : ℓ ∣ Phi p ℓ := by
    rw [h]; exact ⟨ℓ ^ k', by rw [pow_succ']⟩
  rcases Nat.eq_zero_or_pos k' with hk' | hk'
  · subst hk'; simp at h
    have hlt := lt_phi hp.two_le hℓ.two_le
    have h2ℓ := hℓ.two_le; omega
  · obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    apply not_sq_dvd_phi hℓ hℓ2 hdvd
    rw [h]
    refine ⟨ℓ ^ k'', ?_⟩
    rw [pow_succ', pow_succ']
    ring

/-- Auxiliary: a positive integer that is not a power of `2` has an
odd prime divisor. -/
theorem exists_odd_prime_dvd_of_not_pow_two {n : ℕ} (hn : n ≠ 0)
    (h : ¬ ∃ k : ℕ, n = 2 ^ k) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨m, hm⟩ := heven
      -- hm : n = m + m
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn hm
      have hmlt : m < n := by omega
      have hmnot : ¬ ∃ k : ℕ, m = 2 ^ k := by
        rintro ⟨k, hk⟩
        apply h
        refine ⟨k + 1, ?_⟩
        rw [hm, hk, pow_succ]; ring
      obtain ⟨q, hq, hqodd, hqm⟩ := ih m hmlt hm0 hmnot
      exact ⟨q, hq, hqodd, dvd_trans hqm ⟨2, by rw [hm]; ring⟩⟩
    · have hn1 : n ≠ 1 := by
        rintro rfl; exact h ⟨0, by simp⟩
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hn1
      have hq2 : q ≠ 2 := by
        rintro rfl
        have hev : Even n := even_iff_two_dvd.mpr hqdvd
        obtain ⟨m, hm⟩ := hev
        obtain ⟨m', hm'⟩ := hodd
        omega
      exact ⟨q, hq, hq.odd_of_ne_two hq2, hqdvd⟩

/-- `Φ p 2 = p + 1`. -/
theorem phi_two (p : ℕ) : Phi p 2 = p + 1 := by
  simp only [Phi, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    zero_add]
  ring

/-- **Main theorem, odd prime index `ℓ ≠ 2` (no exceptions).** -/
theorem exists_prime_modEq_one_of_odd {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Phi p ℓ ∧ q ≡ 1 [MOD ℓ] := by
  have hlt := lt_phi hp.two_le hℓ.two_le
  have h2ℓ := hℓ.two_le
  have hne1 : Phi p ℓ ≠ 1 := by omega
  by_cases hdvd : ℓ ∣ Phi p ℓ
  · -- cofactor Φ/ℓ > 1, its prime divisors are ≠ ℓ since ℓ² ∤ Φ
    have hMne1 : Phi p ℓ / ℓ ≠ 1 := by
      intro hM
      have heq : Phi p ℓ = ℓ * (Phi p ℓ / ℓ) := (Nat.mul_div_cancel' hdvd).symm
      rw [hM] at heq; simp at heq; omega
    obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd hMne1
    have hqPhi : q ∣ Phi p ℓ := by
      refine dvd_trans hqM ⟨ℓ, ?_⟩
      rw [mul_comm]
      exact (Nat.mul_div_cancel' hdvd).symm
    have hqne : q ≠ ℓ := by
      intro hqeq
      apply not_sq_dvd_phi hℓ hℓ2 hdvd
      have hqM' : ℓ ∣ Phi p ℓ / ℓ := hqeq ▸ hqM
      obtain ⟨s, hs⟩ := hqM'
      refine ⟨s, ?_⟩
      have heq : Phi p ℓ = ℓ * (Phi p ℓ / ℓ) := (Nat.mul_div_cancel' hdvd).symm
      rw [heq, hs]; ring
    exact ⟨q, hq, hqPhi,
      modEq_one_of_dvd_sub_one hq.one_le
        (dvd_sub_one_of_prime_dvd_phi hℓ hq hqPhi hqne)⟩
  · obtain ⟨q, hq, hqPhi⟩ := Nat.exists_prime_and_dvd hne1
    have hqne : q ≠ ℓ := fun hqq => hdvd (hqq ▸ hqPhi)
    exact ⟨q, hq, hqPhi,
      modEq_one_of_dvd_sub_one hq.one_le
        (dvd_sub_one_of_prime_dvd_phi hℓ hq hqPhi hqne)⟩

/-- **Main theorem, index `ℓ = 2`, assuming `p + 1` is not a power of 2.** -/
theorem exists_prime_modEq_one_two {p : ℕ} (_hp : p.Prime)
    (h : ¬ ∃ k : ℕ, p + 1 = 2 ^ k) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Phi p 2 ∧ q ≡ 1 [MOD 2] := by
  obtain ⟨q, hq, hqodd, hqdvd⟩ :=
    exists_odd_prime_dvd_of_not_pow_two (n := p + 1) (by omega) h
  refine ⟨q, hq, ?_, ?_⟩
  · rwa [phi_two]
  · have hmod : q % 2 = 1 := Nat.odd_iff.mp hqodd
    show q ≡ 1 [MOD 2]
    unfold Nat.ModEq
    rw [hmod]

/-- Sharpness at `ℓ = 2`: if `p + 1 = 2^k` then **no** prime divisor
of `Φ p 2` is `≡ 1 [MOD 2]` (the only prime divisor is `2`). -/
theorem no_prime_modEq_one_two_of_pow {p k : ℕ} (h : p + 1 = 2 ^ k) :
    ¬ ∃ q : ℕ, q.Prime ∧ q ∣ Phi p 2 ∧ q ≡ 1 [MOD 2] := by
  rintro ⟨q, hq, hqdvd, hmod⟩
  rw [phi_two, h] at hqdvd
  have hq2 : q ∣ 2 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp at hqdvd; exact absurd hqdvd hq.ne_one
    · exact hq.dvd_of_dvd_pow hqdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hq2 with hq1 | hq2'
  · exact absurd hq1 hq.ne_one
  · rw [hq2'] at hmod
    exact absurd hmod (by decide)

/-- **Unified target lemma.**  For primes `p, ℓ`, there is a prime
`q ∣ Φ p ℓ` with `q ≡ 1 [MOD ℓ]`, except exactly when `ℓ = 2` and
`p + 1` is a power of `2`. -/
theorem exists_prime_modEq_one {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hnot : ¬ (ℓ = 2 ∧ ∃ k : ℕ, p + 1 = 2 ^ k)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Phi p ℓ ∧ q ≡ 1 [MOD ℓ] := by
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    exact exists_prime_modEq_one_two hp (fun hpow => hnot ⟨rfl, hpow⟩)
  · exact exists_prime_modEq_one_of_odd hp hℓ hℓ2

/-- `Φ p ℓ ∣ σ(p^α)` when `ℓ ∣ α + 1`: from
`(p^ℓ - 1) ∣ (p^(α+1) - 1)` by cancelling `p - 1` in the two
geometric-sum identities. -/
theorem phi_dvd_sigma {p α ℓ : ℕ} (hp : p.Prime) (hdvd : ℓ ∣ α + 1) :
    Phi p ℓ ∣ Erdos470.sigma (p ^ α) := by
  rw [Erdos470.sigma_prime_pow_sum hp]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := hp.one_le
  have h1 : (∑ i ∈ Finset.range ℓ, p ^ i) * (p - 1) = p ^ ℓ - 1 :=
    geom_sum_mul_of_one_le hp1 ℓ
  have h2 : (∑ i ∈ Finset.range (α + 1), p ^ i) * (p - 1) = p ^ (α + 1) - 1 :=
    geom_sum_mul_of_one_le hp1 (α + 1)
  have hdvdpow : p ^ ℓ - 1 ∣ p ^ (α + 1) - 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h3 : p ^ (α + 1) - 1 = (p ^ ℓ) ^ m - 1 := by
      rw [hm, ← pow_mul]
    rw [h3]
    have h4 := geom_sum_mul_of_one_le (x := p ^ ℓ)
      (Nat.one_le_pow ℓ p hp.pos) m
    exact ⟨∑ j ∈ Finset.range m, (p ^ ℓ) ^ j, by rw [mul_comm]; exact h4.symm⟩
  have hmul : Phi p ℓ * (p - 1)
      ∣ (∑ i ∈ Finset.range (α + 1), p ^ i) * (p - 1) := by
    rw [← h1, ← h2] at hdvdpow
    exact hdvdpow
  rw [mul_comm (Phi p ℓ) (p - 1), mul_comm _ (p - 1)] at hmul
  exact (Nat.mul_dvd_mul_iff_left (show 0 < p - 1 by omega)).mp hmul

/-- **Corollary for `σ`, odd prime index (no exceptions).**
Prime `ℓ ∣ α + 1` forces a prime divisor `q ≡ 1 [MOD ℓ]` of
`σ(p^α)`. -/
theorem exists_prime_modEq_one_dvd_sigma_of_odd {p α ℓ : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hdvd : ℓ ∣ α + 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Erdos470.sigma (p ^ α) ∧ q ≡ 1 [MOD ℓ] := by
  obtain ⟨q, hq, hqPhi, hqmod⟩ := exists_prime_modEq_one_of_odd hp hℓ hℓ2
  exact ⟨q, hq, dvd_trans hqPhi (phi_dvd_sigma hp hdvd), hqmod⟩

/-- **Corollary for `σ`, unified**, with the single exception
`ℓ = 2` and `p + 1` a power of `2`. -/
theorem exists_prime_modEq_one_dvd_sigma {p α ℓ : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hdvd : ℓ ∣ α + 1)
    (hnot : ¬ (ℓ = 2 ∧ ∃ k : ℕ, p + 1 = 2 ^ k)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Erdos470.sigma (p ^ α) ∧ q ≡ 1 [MOD ℓ] := by
  obtain ⟨q, hq, hqPhi, hqmod⟩ := exists_prime_modEq_one hp hℓ hnot
  exact ⟨q, hq, dvd_trans hqPhi (phi_dvd_sigma hp hdvd), hqmod⟩

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 8 printed theorems standard-3 only. -/
