import Erdos470.T4

/-!
Scratch (wave3_07, W3-F T4 micro-leaves). Compile from project `lean/`:
`lake env lean /tmp/opencode/wave3_07_T4tiny.lean`

Proved components:
* `gcd_dvd_residue` — for a quasi-miss `m·σ(M) = (2m-1)M + r`, `gcd(M,σ(M)) ∣ r`.
  Hence T4-tiny (`r = E/2 < 421`) forces `gcd(M,σ(M)) ≤ 420`.
* `small_divisor` — a divisor `d ≤ E < 841` of `Mq` (all prime factors of `M` ≥ 29,
  `q > E` prime) is `1` or a prime factor of `M`.
* `tiny_char` — under those bounds, `E ∈ Σ(Prop(Mq))` iff `E` or `E-1` is a subset
  sum of distinct prime divisors of `M` (the wave2_07 §4 characterisation).
* `tiny_E_le_28` — for `2 ≤ E ≤ 28` such an `E` is never represented (so the
  `r = 1` tiny subleaf, and any tiny pair with `E ≤ 28`, would refute the Main
  Lemma; excluding the pair itself is the residual statement).
* `mem_PropMq_iff_mem_PropM_of_lt_q` — if `E < q` (and `E < M`), representation in
  `Mq` is equivalent to representation in `M` (all summands must avoid `q`).
* `d1top_equiv` — for `σ(M) = 2M-1` (d=1) and `M < q < 2M-1`, with
  `E = 2M-q-1` and `j = q-M`: `E ∈ Σ(Prop(Mq)) ↔ j ∈ Σ(Prop M)`.
  The d1top leaf is exactly the representability of the small gap `j = q-M`.
-/

namespace Erdos470

open Finset

/-- **GCD obstruction (T4-tiny).** In a quasi-miss `m·σ(M) = (2m-1)M + r`,
`gcd(M, σ(M))` divides `r`.  In particular a tiny pair (`r < 421`) can only occur
when `gcd(M, σ(M)) ≤ r ≤ 420`. -/
theorem gcd_dvd_residue {M r m : ℕ} (h : QuasiMiss M r m) :
    Nat.gcd M (sigma M) ∣ r := by
  obtain ⟨_, heq⟩ := h
  have h1 : Nat.gcd M (sigma M) ∣ m * sigma M :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right M (sigma M)) m
  have h2 : Nat.gcd M (sigma M) ∣ (2 * m - 1) * M :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left M (sigma M)) _
  rw [heq] at h1
  exact (Nat.dvd_add_iff_right h2).mpr h1

/-- **Small-divisor classification.** A positive divisor `d ≤ E` of `M*q` with
`E < 841 = 29²`, `E < q`, `q` prime, and every prime factor of `M` at least `29`,
is either `1` or a prime factor of `M`. -/
theorem small_divisor {M q E d : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (hE841 : E < 841) (hqE : E < q)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hdpos : 0 < d) (hdvd : d ∣ M * q) (hdle : d ≤ E) (hd1 : d ≠ 1) :
    d ∈ M.primeFactors := by
  -- every prime divisor of `d` divides `M` (it cannot be `q`, since `q ∣ d ≤ E < q`)
  have key : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ M := by
    intro p hp hpd
    have hpMq : p ∣ M * q := dvd_trans hpd hdvd
    rcases (hp.dvd_mul).mp hpMq with h | h
    · exact h
    · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
      rw [hpq] at hpd
      have hqd : q ≤ d := Nat.le_of_dvd hdpos hpd
      omega
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hd1
  have hpM : p ∣ M := key p hpprime hpdvd
  have hp29 : 29 ≤ p := hpmin p hpprime hpM
  by_cases hpeq : d = p
  · subst hpeq
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpM, hM⟩
  · obtain ⟨k, hk⟩ := hpdvd
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0] at hk; omega
      · exact h0
    have hk1 : k ≠ 1 := by
      intro hk1; apply hpeq; rw [hk, hk1, mul_one]
    have hk2 : 2 ≤ k := by omega
    obtain ⟨s, hsprime, hsdvd⟩ := Nat.exists_prime_and_dvd hk1
    have hsd : s ∣ d := by
      rw [hk]
      exact dvd_mul_of_dvd_right hsdvd p
    have hsM : s ∣ M := key s hsprime hsd
    have hs29 : 29 ≤ s := hpmin s hsprime hsM
    have hpsdvd : p * s ∣ d := by
      rw [hk]
      exact Nat.mul_dvd_mul_left p hsdvd
    have hle : p * s ≤ d := Nat.le_of_dvd hdpos hpsdvd
    have hge : 841 ≤ p * s := by
      calc (841 : ℕ) = 29 * 29 := rfl
        _ ≤ p * s := Nat.mul_le_mul hp29 hs29
    omega

/-- Subset sums of the prime factors of `M` (all `≥ 29`) are `0` or `≥ 29`. -/
theorem primeFactors_sumset_zero_or_ge {M s : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hs : s ∈ Sumset M.primeFactors) : s = 0 ∨ 29 ≤ s := by
  simp only [Sumset, Set.mem_setOf_eq] at hs
  obtain ⟨U, hU, hsum⟩ := hs
  by_cases hUe : U = ∅
  · left; simp [hUe] at hsum; exact hsum.symm
  · right
    obtain ⟨p, hpU⟩ := Finset.nonempty_of_ne_empty hUe
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (hU hpU)
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp (hU hpU)).2.1
    have hp29 : 29 ≤ p := hpmin p hpprime hpdvd
    have hple : p ≤ ∑ t ∈ U, t :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i) hpU
    omega

/-- **T4-tiny characterisation.** Under `E < 841`, `E < q`, `E < M`, `pmin(M) ≥ 29`,
`E ∈ Σ(Prop(Mq))` iff `E` or `E-1` is a subset sum of distinct prime divisors of `M`. -/
theorem tiny_char {M q E : ℕ} (hMpos : 0 < M) (hq : q.Prime)
    (hEpos : 1 ≤ E) (hE841 : E < 841) (hqE : E < q) (hEM : E < M)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) :
    E ∈ Sumset (M * q).properDivisors ↔
      E ∈ Sumset M.primeFactors ∨ E - 1 ∈ Sumset M.primeFactors := by
  have hqpos : 0 < q := hq.pos
  have hMqpos : 0 < M * q := Nat.mul_pos hMpos hqpos
  -- prime divisors of `M` that appear in a sum `≤ E` are `< M`, hence proper in `Mq`
  have prime_proper : ∀ p ∈ M.primeFactors, p ≤ E → p ∈ (M * q).properDivisors := by
    intro p hp hpE
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hMMq : M < M * q := by
      have h := (Nat.mul_lt_mul_left hMpos).mpr hq.one_lt
      simpa using h
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hpdvd (Nat.dvd_mul_right M q),
      lt_of_le_of_lt (le_trans hpE (le_of_lt hEM)) hMMq⟩
  constructor
  · intro hE
    simp only [Sumset, Set.mem_setOf_eq] at hE
    obtain ⟨T, hT, hsum⟩ := hE
    have hT' : T.erase 1 ⊆ M.primeFactors := by
      intro t ht
      rw [Finset.mem_erase] at ht
      have htT := ht.2
      have htpos : 0 < t := by
        have hdvd := (Nat.mem_properDivisors.mp (hT htT)).1
        exact Nat.pos_of_dvd_of_pos hdvd hMqpos
      have htE : t ≤ E := by
        have hle : t ≤ ∑ x ∈ T, x :=
          Finset.single_le_sum (fun i _ => Nat.zero_le i) htT
        omega
      have hdvd : t ∣ M * q := (Nat.mem_properDivisors.mp (hT htT)).1
      exact small_divisor (ne_of_gt hMpos) hq hE841 hqE hpmin htpos hdvd htE ht.1
    by_cases h1 : (1 : ℕ) ∈ T
    · right
      refine ⟨T.erase 1, hT', ?_⟩
      have h := Finset.add_sum_erase T (fun t : ℕ => t) h1
      omega
    · left
      have herase : T.erase 1 = T := Finset.erase_eq_of_notMem h1
      exact ⟨T.erase 1, hT', by rw [herase]; exact hsum⟩
  · rintro (hE | hE)
    · simp only [Sumset, Set.mem_setOf_eq] at hE ⊢
      obtain ⟨U, hU, hsum⟩ := hE
      refine ⟨U, ?_, hsum⟩
      intro p hpU
      apply prime_proper p (hU hpU)
      have hle : p ≤ ∑ t ∈ U, t :=
        Finset.single_le_sum (fun i _ => Nat.zero_le i) hpU
      omega
    · -- use the divisor `1` together with a prime-divisor subset sum for `E-1`
      simp only [Sumset, Set.mem_setOf_eq] at hE ⊢
      obtain ⟨U, hU, hsum⟩ := hE
      have h1U : (1 : ℕ) ∉ U := by
        intro h1mem
        have := (Nat.prime_of_mem_primeFactors (hU h1mem)).one_lt
        omega
      refine ⟨insert 1 U, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_insert] at ht
        rcases ht with rfl | htU
        · rw [Nat.mem_properDivisors]
          refine ⟨one_dvd _, ?_⟩
          have hM2 : 2 ≤ M := by omega
          have hq2 : 2 ≤ q := hq.two_le
          calc (1 : ℕ) < 2 * 2 := by norm_num
            _ ≤ M * q := Nat.mul_le_mul hM2 hq2
        · apply prime_proper t (hU htU)
          have hle : t ≤ ∑ x ∈ U, x :=
            Finset.single_le_sum (fun i _ => Nat.zero_le i) htU
          omega
      · rw [Finset.sum_insert h1U, hsum]
        omega

/-- For `2 ≤ E ≤ 28` (in particular `E = 2`, `r = 1`) the tiny value is **not**
represented: the residual tiny statement must exclude such pairs arithmetically. -/
theorem tiny_E_le_28 {M q E : ℕ} (hMpos : 0 < M) (hq : q.Prime)
    (hE2 : 2 ≤ E) (hE28 : E ≤ 28) (hqE : E < q) (hEM : E < M)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) :
    E ∉ Sumset (M * q).properDivisors := by
  intro hE
  have h841 : E < 841 := by omega
  have hchar := (tiny_char hMpos hq (by omega) h841 hqE hEM hpmin).mp hE
  rcases hchar with h | h
  · rcases primeFactors_sumset_zero_or_ge hpmin h with h0 | h29 <;> omega
  · rcases primeFactors_sumset_zero_or_ge hpmin h with h0 | h29 <;> omega

/-- **No-`q` lemma.** If `t ∣ M*q`, `t ≤ E < q`, `q` prime, `q ∤ M`, then `t ∣ M`.
(Write `t = gcd(t,M)·t₂` with `t₂` coprime to `M/gcd`; then `t₂ ∣ q`, so
`t₂ ∈ {1, q}`, and `t₂ = q` would force `q ≤ t ≤ E < q`.) -/
theorem dvd_M_of_dvd_Mq_le {M q t E : ℕ} (_hM : 0 < M) (ht : 0 < t)
    (hq : q.Prime) (_hqM : ¬ q ∣ M) (hdvd : t ∣ M * q) (htE : t ≤ E) (hEq : E < q) :
    t ∣ M := by
  set a := Nat.gcd t M with ha
  have hapos : 0 < a := Nat.gcd_pos_of_pos_left M ht
  obtain ⟨t₂, ht2'⟩ := Nat.gcd_dvd_left t M
  obtain ⟨M₂, hM2'⟩ := Nat.gcd_dvd_right t M
  have ht2 : t = a * t₂ := ht2'
  have hM2 : M = a * M₂ := hM2'
  have hteq : t / a = t₂ := by
    rw [ht2]; exact Nat.mul_div_cancel_left t₂ hapos
  have hMeq : M / a = M₂ := by
    rw [hM2]; exact Nat.mul_div_cancel_left M₂ hapos
  have hcop : Nat.Coprime t₂ M₂ := by
    have h := Nat.coprime_div_gcd_div_gcd (m := t) (n := M) hapos
    rwa [hteq, hMeq] at h
  have ht2dvd : t₂ ∣ M₂ * q := by
    have h : a * t₂ ∣ a * (M₂ * q) := by
      have hh := hdvd
      rw [ht2, hM2] at hh
      rwa [mul_assoc] at hh
    exact (Nat.mul_dvd_mul_iff_left hapos).mp h
  have ht2q : t₂ ∣ q := hcop.dvd_of_dvd_mul_left ht2dvd
  rcases (Nat.dvd_prime hq).mp ht2q with h1 | hqeq
  · rw [ht2, h1, mul_one]
    exact ⟨M₂, hM2⟩
  · have hqdvd : q ∣ t := by
      rw [ht2, hqeq]
      exact dvd_mul_left q a
    have hqle : q ≤ t := Nat.le_of_dvd ht hqdvd
    omega

/-- **Representation below `q` lives in `M`.** If `E < q` and `E < M`, then
`E ∈ Σ(Prop(Mq)) ↔ E ∈ Σ(Prop M)` (no summand can be a multiple of `q`). -/
theorem mem_PropMq_iff_mem_PropM_of_lt_q {M q E : ℕ} (hM : 0 < M)
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hEq : E < q) (hEM : E < M) :
    E ∈ Sumset (M * q).properDivisors ↔ E ∈ Sumset M.properDivisors := by
  have hqpos : 0 < q := hq.pos
  constructor
  · intro hE
    simp only [Sumset, Set.mem_setOf_eq] at hE ⊢
    obtain ⟨T, hT, hsum⟩ := hE
    refine ⟨T, ?_, hsum⟩
    intro t htT
    have htdvd : t ∣ M * q := (Nat.mem_properDivisors.mp (hT htT)).1
    have htpos : 0 < t :=
      Nat.pos_of_dvd_of_pos htdvd (Nat.mul_pos hM hqpos)
    have htE : t ≤ E := by
      have hle : t ≤ ∑ x ∈ T, x :=
        Finset.single_le_sum (fun i _ => Nat.zero_le i) htT
      omega
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_M_of_dvd_Mq_le hM htpos hq hqM htdvd htE hEq, lt_of_le_of_lt htE hEM⟩
  · intro hE
    exact Sumset.mono (properDivisors_subset_mul hqpos) hE

/-- **D1-top reduction (exact).** For `σ(M) = 2M-1` and a prime `q` with
`M < q < 2M-1`, writing `E = 2M-q-1` and `j = q-M`:
`E ∈ Σ(Prop(Mq)) ↔ j ∈ Σ(Prop M)`.
(Here `E < q` and `E < M`, so by the previous lemma the `q`-side collapses to
`M`; then complementation in `Σ(Prop M)`, whose total is `cap M = M-1`,
sends `E` to `cap M - E = j`.) -/
theorem d1top_equiv {M q : ℕ} (hM : 0 < M) (hσ : sigma M = 2 * M - 1)
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hqgt : M < q) (hq1t : q < 2 * M - 1) :
    (2 * M - q - 1) ∈ Sumset (M * q).properDivisors ↔
      (q - M) ∈ Sumset M.properDivisors := by
  have hEq : 2 * M - q - 1 < q := by omega
  have hEM : 2 * M - q - 1 < M := by omega
  have hcap : cap M = M - 1 := by
    unfold cap
    rw [hσ]
    omega
  have hElecap : 2 * M - q - 1 ≤ cap M := by rw [hcap]; omega
  calc (2 * M - q - 1) ∈ Sumset (M * q).properDivisors
      ↔ (2 * M - q - 1) ∈ Sumset M.properDivisors :=
        mem_PropMq_iff_mem_PropM_of_lt_q hM hq hqM hEq hEM
    _ ↔ (∑ s ∈ M.properDivisors, s) - (2 * M - q - 1) ∈ Sumset M.properDivisors := by
        have hle2 : 2 * M - q - 1 ≤ ∑ s ∈ M.properDivisors, s := by
          rw [sum_properDivisors]; exact hElecap
        exact Sumset.compl_iff hle2
    _ ↔ (q - M) ∈ Sumset M.properDivisors := by
        have heq : (∑ s ∈ M.properDivisors, s) - (2 * M - q - 1) = q - M := by
          rw [sum_properDivisors, hcap]; omega
        rw [heq]

/-- **D1-top, small gap subcase is impossible.** If moreover the gap
`j = q - M` satisfies `2 ≤ j ≤ 28` and every prime factor of `M` is `≥ 29`,
then `j ∉ Σ(Prop M)` (the only divisors of `M` below `29` are `1`), hence
`E ∉ Σ(Prop(Mq))`.  So for such a gap the d1top statement is equivalent to the
non-existence of the pair `(M,q)` itself (odd almost-perfect `M` with a prime
within `28` above it) — strictly weaker than non-existence of `M`, but not
proved by anything here. -/
theorem d1top_small_gap_impossible {M q : ℕ} (hM : 0 < M) (hσ : sigma M = 2 * M - 1)
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hqgt : M < q) (hq1t : q < 2 * M - 1)
    (hj2 : 2 ≤ q - M) (hj28 : q - M ≤ 28)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) :
    (2 * M - q - 1) ∉ Sumset (M * q).properDivisors := by
  intro hE
  have hj : (q - M) ∈ Sumset M.properDivisors :=
    (d1top_equiv hM hσ hq hqM hqgt hq1t).mp hE
  simp only [Sumset, Set.mem_setOf_eq] at hj
  obtain ⟨U, hU, hsum⟩ := hj
  -- every element of U is a proper divisor of M, hence is 1 or ≥ 29
  have hsmall : ∀ t ∈ U, t = 1 ∨ 29 ≤ t := by
    intro t htU
    have htdvd : t ∣ M := (Nat.mem_properDivisors.mp (hU htU)).1
    have htpos : 0 < t := Nat.pos_of_dvd_of_pos htdvd hM
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 from hcon.1)
    have hpM : p ∣ M := dvd_trans hpdvd htdvd
    have hp29 : 29 ≤ p := hpmin p hpprime hpM
    have hple : p ≤ t := Nat.le_of_dvd htpos hpdvd
    omega
  -- the sum of U is q-M with 2 ≤ q-M ≤ 28; elements are 1 or ≥29
  have hsumle : ∑ t ∈ U, t ≤ 28 := by omega
  by_cases hUe : U = ∅
  · simp [hUe] at hsum; omega
  · obtain ⟨t, htU⟩ := Finset.nonempty_of_ne_empty hUe
    have htE : t ≤ ∑ x ∈ U, x :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i) htU
    rcases hsmall t htU with rfl | ht29
    · -- U ⊆ {1} as a finset sum ≤ 28 with each element =1 forces sum = card;
      -- instead: erase the 1's — all remaining elements are ≥29, but sum ≤ 28
      -- so U.erase 1 must be empty, giving sum ≤ 1, contradicting hj2.
      have herase : U.erase 1 = ∅ := by
        by_contra hne
        obtain ⟨u, hu⟩ := Finset.nonempty_of_ne_empty hne
        rw [Finset.mem_erase] at hu
        rcases hsmall u hu.2 with hu1 | hu29
        · exact hu.1 hu1
        · have hule : u ≤ ∑ x ∈ U, x :=
            Finset.single_le_sum (fun i _ => Nat.zero_le i) hu.2
          omega
      have hsum1 : ∑ x ∈ U, x ≤ 1 := by
        have h := Finset.add_sum_erase U (fun t : ℕ => t) htU
        rw [herase] at h
        simp only [Finset.sum_empty] at h
        omega
      omega
    · omega

/-- `gcd(M,σ(M)) ≤ r` in a quasi-miss with `r > 0` (immediate from `gcd_dvd_residue`). -/
theorem gcd_le_residue {M r m : ℕ} (h : QuasiMiss M r m) (hr : 0 < r) :
    Nat.gcd M (sigma M) ≤ r :=
  Nat.le_of_dvd hr (gcd_dvd_residue h)

/-- Small-divisor classification for `M` alone: a positive divisor `d ≤ j < 841`
of `M` (all prime factors of `M` at least `29`) is `1` or a prime factor of `M`. -/
theorem small_divisor_M {M j d : ℕ} (hM : M ≠ 0)
    (hj841 : j < 841)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hdpos : 0 < d) (hdvd : d ∣ M) (hdle : d ≤ j) (hd1 : d ≠ 1) :
    d ∈ M.primeFactors := by
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hd1
  have hpM : p ∣ M := dvd_trans hpdvd hdvd
  have hp29 : 29 ≤ p := hpmin p hpprime hpM
  by_cases hpeq : d = p
  · subst hpeq
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpM, hM⟩
  · obtain ⟨k, hk⟩ := hpdvd
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0] at hk; omega
      · exact h0
    have hk1 : k ≠ 1 := by
      intro hk1; apply hpeq; rw [hk, hk1, mul_one]
    obtain ⟨s, hsprime, hsdvd⟩ := Nat.exists_prime_and_dvd hk1
    have hsd : s ∣ d := by
      rw [hk]
      exact dvd_mul_of_dvd_right hsdvd p
    have hsM : s ∣ M := dvd_trans hsd hdvd
    have hs29 : 29 ≤ s := hpmin s hsprime hsM
    have hpsdvd : p * s ∣ d := by
      rw [hk]
      exact Nat.mul_dvd_mul_left p hsdvd
    have hle : p * s ≤ d := Nat.le_of_dvd hdpos hpsdvd
    have hge : 841 ≤ p * s := by
      calc (841 : ℕ) = 29 * 29 := rfl
        _ ≤ p * s := Nat.mul_le_mul hp29 hs29
    omega

/-- **Small characterisation for `M` alone.** For `j < 841`, `j < M`, `pmin(M) ≥ 29`:
`j ∈ Σ(Prop M)` iff `j` or `j-1` is a subset sum of distinct prime divisors of `M`. -/
theorem small_char_M {M j : ℕ} (hMpos : 0 < M)
    (hjpos : 1 ≤ j) (hj841 : j < 841) (hjM : j < M)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) :
    j ∈ Sumset M.properDivisors ↔
      j ∈ Sumset M.primeFactors ∨ j - 1 ∈ Sumset M.primeFactors := by
  have prime_proper : ∀ p ∈ M.primeFactors, p ≤ j → p ∈ M.properDivisors := by
    intro p hp hpj
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    rw [Nat.mem_properDivisors]
    exact ⟨hpdvd, lt_of_le_of_lt hpj hjM⟩
  constructor
  · intro hj
    simp only [Sumset, Set.mem_setOf_eq] at hj
    obtain ⟨T, hT, hsum⟩ := hj
    have hT' : T.erase 1 ⊆ M.primeFactors := by
      intro t ht
      rw [Finset.mem_erase] at ht
      have htT := ht.2
      have htdvd : t ∣ M := (Nat.mem_properDivisors.mp (hT htT)).1
      have htpos : 0 < t := Nat.pos_of_dvd_of_pos htdvd hMpos
      have htj : t ≤ j := by
        have hle : t ≤ ∑ x ∈ T, x :=
          Finset.single_le_sum (fun i _ => Nat.zero_le i) htT
        omega
      exact small_divisor_M (ne_of_gt hMpos) hj841 hpmin htpos htdvd htj ht.1
    by_cases h1 : (1 : ℕ) ∈ T
    · right
      refine ⟨T.erase 1, hT', ?_⟩
      have h := Finset.add_sum_erase T (fun t : ℕ => t) h1
      omega
    · left
      have herase : T.erase 1 = T := Finset.erase_eq_of_notMem h1
      exact ⟨T.erase 1, hT', by rw [herase]; exact hsum⟩
  · rintro (hj | hj)
    · simp only [Sumset, Set.mem_setOf_eq] at hj ⊢
      obtain ⟨U, hU, hsum⟩ := hj
      refine ⟨U, ?_, hsum⟩
      intro p hpU
      apply prime_proper p (hU hpU)
      have hle : p ≤ ∑ t ∈ U, t :=
        Finset.single_le_sum (fun i _ => Nat.zero_le i) hpU
      omega
    · simp only [Sumset, Set.mem_setOf_eq] at hj ⊢
      obtain ⟨U, hU, hsum⟩ := hj
      have h1U : (1 : ℕ) ∉ U := by
        intro h1mem
        have := (Nat.prime_of_mem_primeFactors (hU h1mem)).one_lt
        omega
      refine ⟨insert 1 U, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_insert] at ht
        rcases ht with rfl | htU
        · rw [Nat.mem_properDivisors]
          exact ⟨one_dvd _, by omega⟩
        · apply prime_proper t (hU htU)
          have hle : t ≤ ∑ x ∈ U, x :=
            Finset.single_le_sum (fun i _ => Nat.zero_le i) htU
          omega
      · rw [Finset.sum_insert h1U, hsum]
        omega

/-- **D1-top in prime subset sums.** For `σ(M) = 2M-1`, prime `q` with
`M < q < 2M-1`, gap `j = q-M < 841`, `pmin(M) ≥ 29`:
`E = 2M-q-1 ∈ Σ(Prop(Mq))` iff `j` or `j-1` is a subset sum of distinct prime
divisors of `M`.  (Compose `d1top_equiv` with `small_char_M`; note `j < M`.) -/
theorem d1top_prime_char {M q : ℕ} (hM : 0 < M) (hσ : sigma M = 2 * M - 1)
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hqgt : M < q) (hq1t : q < 2 * M - 1)
    (hj841 : q - M < 841)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) :
    (2 * M - q - 1) ∈ Sumset (M * q).properDivisors ↔
      (q - M) ∈ Sumset M.primeFactors ∨ (q - M) - 1 ∈ Sumset M.primeFactors := by
  have hjM : q - M < M := by omega
  calc (2 * M - q - 1) ∈ Sumset (M * q).properDivisors
      ↔ (q - M) ∈ Sumset M.properDivisors :=
        d1top_equiv hM hσ hq hqM hqgt hq1t
    _ ↔ (q - M) ∈ Sumset M.primeFactors ∨ (q - M) - 1 ∈ Sumset M.primeFactors :=
        small_char_M hM (by omega) hj841 hjM hpmin

end Erdos470
