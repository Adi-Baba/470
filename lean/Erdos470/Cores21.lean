import Erdos470.Cores0
import Erdos470.Cores20
import Mathlib.Tactic

namespace Erdos470


/-!
# Wave19_03 BMID generic lemmas

Family-excess route for the B-MID components (`w18BMIDPrimeA/B`,
CheckerPrimeFull §11): for residual `D∣N` with support threshold
`t ≤ I(D)` (per-shape `L_p` bounds), missing-prime family over
`R0 = ∏_{r∈PV∖supp} r ∣ N/D` gives
`Ψ'_N − σ(D) ≥ D·Σ_{s∈A} s·(t − B(SD,s))` over an active finset `A`,
and the per-shape cert `Σ ≥ (2−t) + K/Dmin` with `D ≥ Dmin` closes
`Ψ' ≥ 2D + K`, i.e. `slack ≥ K+24`. Math: wave18_14 §5 (B-MID),
with the family sum replacing the cert `G`-bound (positive-part
terms; verified per shape by exact rationals in the generator).
-/


open Finset

/-- κ-capping hypothesis for `w20_sum_inv_le` with a general cap set
`C`: primes in `C` have exponent ≤ 1 in `D`. -/
theorem w19_kappa_hyp_gen {D r : ℕ} {C : Finset ℕ} (hD0 : 0 < D)
    (hC : ∀ p ∈ C, D.factorization p ≤ 1) :
    ∀ p ∈ D.primeFactors, ∀ e ∈ D.divisors, e < r →
      e.factorization p ≤ w20Kappa r C p := by
  intro p hpS e heD her
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0
  by_cases hpC : p ∈ C
  · have hle1 : e.factorization p ≤ 1 :=
      le_trans ((Nat.factorization_le_iff_dvd (by omega : e ≠ 0) (by omega : D ≠ 0)).mpr
        (Nat.mem_divisors.mp heD).1 p) (hC p hpC)
    by_cases hpr : p < r
    · have hlog1 : 1 ≤ Nat.log p (r - 1) :=
        (Nat.le_log_iff_pow_le hpp.one_lt (show r - 1 ≠ 0 by omega)).mpr
          (by rw [pow_one]; omega)
      unfold w20Kappa
      rw [if_pos hpC]
      omega
    · have hpr' : r ≤ p := by omega
      have hv0 : e.factorization p = 0 := by
        by_contra hne
        have hpos : 0 < e.factorization p := Nat.pos_of_ne_zero hne
        have hdvd : p ^ e.factorization p ∣ e := Nat.ordProj_dvd e p
        have hle : p ^ e.factorization p ≤ e := Nat.le_of_dvd hepos hdvd
        have hple : p ≤ p ^ e.factorization p :=
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ e.factorization p :=
                Nat.pow_le_pow_right hpp.pos hpos
        omega
      rw [hv0]
      exact Nat.zero_le _
  · unfold w20Kappa
    rw [if_neg hpC]
    exact w20_exp_le_log hpp hepos her

/-- Slack from `Ψ' ≥ 2D + K`. -/
theorem w19_bmid_slack_of_psi_ge {N D K : ℕ} (hσ2 : sigma D + 2 ≤ 2 * D)
    (h : 2 * D + K ≤ Psi N (D + 1)) : ((K : ℤ) + 24) ≤ slack N D := by
  have hZ : ((2 * D + K : ℕ) : ℤ) ≤ ((Psi N (D + 1) : ℕ) : ℤ) := by exact_mod_cast h
  unfold slack
  push_cast at hZ ⊢
  linarith [hZ]

/-- Family excess over an active finset `A` of divisors of `R0`:
`σ(D) + D·Σ_{s∈A} s·Σ_{e∣D, e≥s} 1/e ≤ Ψ'_N(D+1)`. -/
theorem w19_family_excess {N D R0 : ℕ} {A : Finset ℕ}
    (hN : N ≠ 0) (hD : D ≠ 0) (hDN : D ∣ N) (hR0 : R0 ∣ N / D) (hR0pos : 0 < R0)
    (hdisj : ∀ p : ℕ, p.Prime → p ∣ R0 → ¬ p ∣ D)
    (hA : A ⊆ R0.divisors.erase 1) :
    (sigma D : ℚ) + (D : ℚ) * ∑ s ∈ A, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) ≤
      (Psi N (D + 1) : ℚ) := by
  have hD0 : 0 < D := Nat.pos_of_ne_zero hD
  have hfam := w20_Psi_ge_family (N := N) (D := D) (R0 := R0) (X := D)
    hN hD hDN hR0 hR0pos hdisj
  have hpair : ∀ s : ℕ, (∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
      (D : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
    fun s => w20_pairing_eq hD0
  have step1 : (∑ s ∈ R0.divisors, (s : ℚ) * ((D : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)))) ≤
      (Psi N (D + 1) : ℚ) := by
    refine le_trans ?_ hfam
    apply Finset.sum_le_sum
    intro s _
    rw [hpair s]
  have hσeq : ((1 : ℚ) * ((D : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => 1 ≤ e), (1 : ℚ) / (e : ℚ)))) =
      (sigma D : ℚ) := by
    have hf1 : D.divisors.filter (fun e => 1 ≤ e) = D.divisors := by
      apply Finset.filter_true_of_mem
      intro e he
      exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hD0
    rw [hf1, w20_sum_inv_eq_I hD0, one_mul]
    exact (w20_sigma_eq hD0).symm
  have hsplit := Finset.add_sum_erase R0.divisors
    (fun s => (s : ℚ) * ((D : ℚ) *
      (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))))
    (Nat.mem_divisors.mpr ⟨one_dvd _, hR0pos.ne'⟩)
  have hsub : (∑ s ∈ A, (s : ℚ) * ((D : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)))) ≤
      ∑ s ∈ R0.divisors.erase 1, (s : ℚ) * ((D : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hA
    intro s _ _
    apply mul_nonneg (Nat.cast_nonneg s)
    apply mul_nonneg (Nat.cast_nonneg D)
    apply Finset.sum_nonneg
    intro e _
    positivity
  have hAeq : (∑ s ∈ A, (s : ℚ) * ((D : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)))) =
      (D : ℚ) * ∑ s ∈ A, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  linarith [step1, hsplit, hσeq, hsub, hAeq]

/-- One family term lower bound: `Σ_{e∣D, e≥s} 1/e ≥ t − Bnd s`. -/
theorem w19_sum_ge_of_threshold {D s : ℕ} {C : Finset ℕ} {t Bnd : ℚ}
    (hD0 : 0 < D) (hs : 1 < s) (ht : t ≤ I D)
    (hκ : ∀ p ∈ D.primeFactors, ∀ e ∈ D.divisors, e < s →
      e.factorization p ≤ w20Kappa s C p)
    (hB : w20Fprod D.primeFactors (w20Kappa s C) - w20Cross2 D.primeFactors s ≤ Bnd) :
    t - Bnd ≤ ∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ) := by
  have hsumle : (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ Bnd :=
    le_trans (w20_sum_inv_le (by omega : D ≠ 0) hs hκ) hB
  have hsplit := w20_sum_inv_split hD0 s
  linarith [hsplit, hsumle, ht]

/-- BMID slack from the family bound + per-shape cert + `D ≥ Dmin`. -/
theorem w19_family_bmid {N D R0 : ℕ} {A : Finset ℕ} {C : Finset ℕ}
    {Bnd : ℕ → ℚ} {t : ℚ} {Dmin K : ℕ}
    (hN : N ≠ 0) (hD : D ≠ 0) (hDN : D ∣ N) (hR0 : R0 ∣ N / D) (hR0pos : 0 < R0)
    (hdisj : ∀ p : ℕ, p.Prime → p ∣ R0 → ¬ p ∣ D)
    (hA : A ⊆ R0.divisors.erase 1)
    (ht : t ≤ I D) (hDmin0 : 0 < Dmin) (hDmin : Dmin ≤ D)
    (hσ2 : sigma D + 2 ≤ 2 * D)
    (hκ : ∀ s ∈ A, ∀ p ∈ D.primeFactors, ∀ e ∈ D.divisors, e < s →
      e.factorization p ≤ w20Kappa s C p)
    (hB : ∀ s ∈ A, w20Fprod D.primeFactors (w20Kappa s C) -
      w20Cross2 D.primeFactors s ≤ Bnd s)
    (hcert : (2 - t) + (K : ℚ) / (Dmin : ℚ) ≤ ∑ s ∈ A, (s : ℚ) * (t - Bnd s)) :
    2 * D + K ≤ Psi N (D + 1) := by
  have hD0 : 0 < D := Nat.pos_of_ne_zero hD
  have hexc := w19_family_excess hN hD hDN hR0 hR0pos hdisj hA
  have hterm : ∀ s ∈ A, (s : ℚ) * (t - Bnd s) ≤ (s : ℚ) *
      (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
    intro s hs
    have hs1 : 1 < s := by
      have hmem : s ∈ R0.divisors.erase 1 := hA hs
      rw [Finset.mem_erase] at hmem
      have hspos : 0 < s := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hmem.2).1 hR0pos
      omega
    exact mul_le_mul_of_nonneg_left
      (w19_sum_ge_of_threshold hD0 hs1 ht (hκ s hs) (hB s hs)) (Nat.cast_nonneg s)
  have hsumle : (∑ s ∈ A, (s : ℚ) * (t - Bnd s)) ≤
      ∑ s ∈ A, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
    Finset.sum_le_sum hterm
  have hσge : (D : ℚ) * t ≤ (sigma D : ℚ) := by
    rw [w20_sigma_eq hD0]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg D)
  have hKD : (K : ℚ) ≤ (D : ℚ) * ((K : ℚ) / (Dmin : ℚ)) := by
    have hpos : (0 : ℚ) < (Dmin : ℚ) := by exact_mod_cast hDmin0
    have h1 : (K : ℚ) * (Dmin : ℚ) ≤ (D : ℚ) * (K : ℚ) := by
      have h2 : K * Dmin ≤ D * K := by
        have htmp := Nat.mul_le_mul_right K hDmin
        rwa [Nat.mul_comm Dmin K] at htmp
      have h3 : ((K * Dmin : ℕ) : ℚ) ≤ ((D * K : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at h3
      exact h3
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    linarith [h1]
  have hPsiQ : ((2 * D + K : ℕ) : ℚ) ≤ ((Psi N (D + 1) : ℕ) : ℚ) := by
    push_cast
    push_cast at hexc
    have hDnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    have hmul := mul_le_mul_of_nonneg_left hsumle hDnn
    have hmul2 := mul_le_mul_of_nonneg_left hcert hDnn
    linarith [hexc, hmul, hmul2, hσge, hKD]
  have hPsiN : 2 * D + K ≤ Psi N (D + 1) := by exact_mod_cast hPsiQ
  exact hPsiN

/-- BMID Ψ bound from a single excess term (excess-at-`q` for nq-full,
excess-at-`p*` for qd-full): `Ψ' ≥ σ + p·D·Σ_E ≥ 2D + K`. -/
theorem w19_excess_bmid {N D E p : ℕ} {t tE Bnd : ℚ} {Dmin K : ℕ}
    (hexc : (sigma D : ℚ) + (p : ℚ) * (D : ℚ) *
        (∑ e ∈ E.divisors.filter (fun e => p ≤ e), (1 : ℚ) / (e : ℚ)) ≤
      (Psi N (D + 1) : ℚ))
    (ht : t ≤ I D) (hsum : tE - Bnd ≤
      ∑ e ∈ E.divisors.filter (fun e => p ≤ e), (1 : ℚ) / (e : ℚ))
    (hcert : (2 - t) + (K : ℚ) / (Dmin : ℚ) ≤ (p : ℚ) * (tE - Bnd))
    (hDmin0 : 0 < Dmin) (hDmin : Dmin ≤ D) (hD0 : 0 < D) :
    2 * D + K ≤ Psi N (D + 1) := by
  have hσge : (D : ℚ) * t ≤ (sigma D : ℚ) := by
    rw [w20_sigma_eq hD0]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg D)
  have hKD : (K : ℚ) ≤ (D : ℚ) * ((K : ℚ) / (Dmin : ℚ)) := by
    have hpos : (0 : ℚ) < (Dmin : ℚ) := by exact_mod_cast hDmin0
    have h1 : (K : ℚ) * (Dmin : ℚ) ≤ (D : ℚ) * (K : ℚ) := by
      have h2 : K * Dmin ≤ D * K := by
        have htmp := Nat.mul_le_mul_right K hDmin
        rwa [Nat.mul_comm Dmin K] at htmp
      have h3 : ((K * Dmin : ℕ) : ℚ) ≤ ((D * K : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at h3
      exact h3
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    linarith [h1]
  have hPsiQ : ((2 * D + K : ℕ) : ℚ) ≤ ((Psi N (D + 1) : ℕ) : ℚ) := by
    push_cast
    push_cast at hexc
    have hDnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    have hnn : (0 : ℚ) ≤ (p : ℚ) * (D : ℚ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum hnn
    have hmul2 := mul_le_mul_of_nonneg_left hcert hDnn
    linarith [hexc, hmul, hmul2, hσge, hKD]
  exact_mod_cast hPsiQ

/-- Product of missing primes divides `Mc / X`. -/
theorem w19_prod_missing_dvd {Mc X : ℕ} {S : Finset ℕ}
    (hXdvdMc : X ∣ Mc) (hMc0 : Mc ≠ 0) (hX0 : X ≠ 0)
    (hprime : ∀ r ∈ S, r.Prime) (h1 : ∀ r ∈ S, 1 ≤ Mc.factorization r)
    (h0 : ∀ r ∈ S, X.factorization r = 0) :
    (∏ r ∈ S, r) ∣ Mc / X := by
  have hprodne : (∏ r ∈ S, r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => (hprime r hr).ne_zero)
  have hquotne : Mc / X ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hMc0) hXdvdMc)
      (Nat.pos_of_ne_zero hX0)).ne'
  rw [← Nat.factorization_le_iff_dvd hprodne hquotne]
  intro s
  have hfact : (∏ r ∈ S, r).factorization s =
      ∑ r ∈ S, r.factorization s := by
    rw [Nat.factorization_prod (fun r hr => (hprime r hr).ne_zero), Finsupp.finset_sum_apply]
  rw [hfact]
  simp only [Nat.factorization_div hXdvdMc, Finsupp.tsub_apply]
  by_cases hs : s ∈ S
  · have hsum1 : (∑ r ∈ S, r.factorization s) = 1 := by
      rw [Finset.sum_eq_single s]
      · rw [(hprime s hs).factorization]
        simp
      · intro r hr hrs
        rw [(hprime r hr).factorization, Finsupp.single_apply]
        simp [hrs]
      · simp [hs]
    rw [hsum1, h0 s hs]
    have := h1 s hs
    omega
  · have hsum0 : (∑ r ∈ S, r.factorization s) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [(hprime r hr).factorization, Finsupp.single_apply]
      exact if_neg (fun h : r = s => hs (h ▸ hr))
    rw [hsum0]
    exact Nat.zero_le _

/-- Missing-prime coprimality: a prime dividing `∏_{r∈Missing} r`
(with all factors prime, none dividing `D`) does not divide `D`. -/
theorem w19_not_dvd_of_dvd_prod_missing {D p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hprime : ∀ r ∈ S, r.Prime) (hmiss : ∀ r ∈ S, ¬ r ∣ D)
    (h : p ∣ ∏ r ∈ S, r) : ¬ p ∣ D := by
  obtain ⟨r, hr, hrp⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp h
  have hpr : p = r := w18_eq_of_prime_dvd_prime_f hp (hprime r hr) hrp
  exact fun hpD => hmiss r hr (hpr ▸ hpD)

/-- `(Mc·q)/(q·D') = Mc/D'`. -/
theorem w19_div_eq_qd {Mc q D' : ℕ} (hq : q.Prime) :
    (Mc * q) / (q * D') = Mc / D' := by
  rw [Nat.mul_comm q D']
  exact Nat.mul_div_mul_right Mc D' hq.pos

/-- `Ψ'_{M·q} ≥ Ψ'_M` (the `q·Ψ'` summand is nonnegative). -/
theorem w19_Psi_le_Psi_mul {M q D : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M) (hM : M ≠ 0) :
    Psi M (D + 1) ≤ Psi (M * q) (D + 1) := by
  have h := w20_Psi_mul_prime hq hqn hM (D := D)
  have hnn : (0 : ℚ) ≤ (q : ℚ) * (Psi M (D / q + 1) : ℚ) := by positivity
  have hQ : ((Psi M (D + 1) : ℕ) : ℚ) ≤ ((Psi (M * q) (D + 1) : ℕ) : ℚ) := by
    push_cast
    push_cast at h
    linarith [h, hnn]
  exact_mod_cast hQ



/-!
# Wave19_03 GAP-REPLAY at tuples (`w18Gap1000PrimeA/B`)

Specialization of the replayed generic dispatch `w19StepGapA/B`
(`wave19_03_gapdispatch.lean`, mechanical transform of integrated
`StepCost53h26:w20StepGapA/B` over the replayed leaves
`wave19_03_replay_h7–h25d`) at the β-tuple `Mc`. The generic form
drops `w606Adm` (prime/odd/¬dvd/`0<M`/odd/pmax/β/`q∈Qs` supplied
directly), `100000000 < D` (only used via `w20_sqrt_small`, replaced
by the conclusion `D/1000`), and properDivisors membership
(supplied `D ∣ Mc·q` and `D < Mc·q`; the latter replaces `hIlow`
in the PV leaves, excluding `M = D'`).
-/


open Finset

theorem w19Gap1000PrimeA_proved : w18Gap1000PrimeA := by
  intro a b c d q D ha hb hc hdd hqmem hDdvd h276 _hle1e8 hDlt hres hσ2
  exact w19StepGapA _ _ (w18_prime_of_mem_QsA_f hqmem)
    (w18_not_dvd_tupleA_of_mem_f hqmem) (w18_odd_of_mem_QsA_f hqmem)
    (by positivity) (w19_odd_tupleA a b c d)
    (w19_pmax_tupleA (w19_mem_range'_ge ha) (w19_mem_range'_ge hb)
      (w19_mem_range'_ge hc) (w19_mem_range'_ge hdd))
    (w19_betaA_tuple (w19_mem_range'_ge ha) (w19_mem_range'_ge hb)
      (w19_mem_range'_ge hc) (w19_mem_range'_ge hdd))
    hqmem D hDdvd hDlt h276 hres hσ2

theorem w19Gap1000PrimeB_proved : w18Gap1000PrimeB := by
  intro a b c d e q D ha hb hc hdd he hqmem hDdvd h276 _hle1e8 hDlt hres hσ2
  exact w19StepGapB _ _ (w18_prime_of_mem_QsB_f hqmem)
    (w18_not_dvd_tupleB_of_mem_f hqmem) (w18_odd_of_mem_QsB_f hqmem)
    (by positivity) (w19_odd_tupleB a b c d e)
    (w19_pmax_tupleB (w19_mem_range'_ge ha) (w19_mem_range'_ge hb)
      (w19_mem_range'_ge hc) (w19_mem_range'_ge hdd) (w19_mem_range'_ge he))
    (w19_betaB_tuple (w19_mem_range'_ge ha) (w19_mem_range'_ge hb)
      (w19_mem_range'_ge hc) (w19_mem_range'_ge hdd) (w19_mem_range'_ge he))
    hqmem D hDdvd hDlt h276 hres hσ2




open Finset

theorem w19B_A_0001 : w20Fprod (insert 5 (∅ : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 (∅ : Finset ℕ)) 17 ≤ ((6 : ℚ) / 5) := by
  have hF : w20Fprod (insert 5 (∅ : Finset ℕ)) (w20Kappa 17 {5}) = ((6 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 (∅ : Finset ℕ))) ×ˢ ((insert 5 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0002 : w20Fprod (insert 19 (∅ : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 19 (∅ : Finset ℕ)) (w20Kappa 17 {19}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 (∅ : Finset ℕ))) ×ˢ ((insert 19 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0003 : w20Fprod (insert 23 (∅ : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 23 (∅ : Finset ℕ)) (w20Kappa 17 {23}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 (∅ : Finset ℕ))) ×ˢ ((insert 23 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0004 : w20Fprod (insert 29 (∅ : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 (∅ : Finset ℕ)) (w20Kappa 17 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 (∅ : Finset ℕ))) ×ˢ ((insert 29 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0005 : w20Fprod (insert 31 (∅ : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 31 (∅ : Finset ℕ)) (w20Kappa 17 {31}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 (∅ : Finset ℕ))) ×ˢ ((insert 31 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0006 : w20Fprod (insert 37 (∅ : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 37 (∅ : Finset ℕ)) (w20Kappa 17 {37}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 (∅ : Finset ℕ))) ×ˢ ((insert 37 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0007 : w20Fprod (insert 41 (∅ : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 41 (∅ : Finset ℕ)) (w20Kappa 17 {41}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 (∅ : Finset ℕ))) ×ˢ ((insert 41 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0008 : w20Fprod (insert 43 (∅ : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 43 (∅ : Finset ℕ)) (w20Kappa 17 {43}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 (∅ : Finset ℕ))) ×ˢ ((insert 43 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0009 : w20Fprod (insert 47 (∅ : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 47 (∅ : Finset ℕ)) (w20Kappa 17 {47}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 (∅ : Finset ℕ))) ×ˢ ((insert 47 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0010 : w20Fprod (insert 53 (∅ : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 53 (∅ : Finset ℕ)) (w20Kappa 17 {53}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 (∅ : Finset ℕ))) ×ˢ ((insert 53 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0011 : w20Fprod (insert 59 (∅ : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 59 (∅ : Finset ℕ)) (w20Kappa 17 {59}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 (∅ : Finset ℕ))) ×ˢ ((insert 59 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0012 : w20Fprod (insert 61 (∅ : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 (∅ : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 61 (∅ : Finset ℕ)) (w20Kappa 17 {61}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 (∅ : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 (∅ : Finset ℕ))) ×ˢ ((insert 61 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0013 : w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({3} : Finset ℕ)) 17 ≤ ((26 : ℚ) / 15) := by
  have hF : w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa 17 {5}) = ((26 : ℚ) / 15) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3} : Finset ℕ))) ×ˢ ((insert 5 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0014 : w20Fprod (insert 19 ({3} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 19 ({3} : Finset ℕ)) (w20Kappa 17 {19}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3} : Finset ℕ))) ×ˢ ((insert 19 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0015 : w20Fprod (insert 23 ({3} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 23 ({3} : Finset ℕ)) (w20Kappa 17 {23}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3} : Finset ℕ))) ×ˢ ((insert 23 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0016 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 17 {29}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0017 : w20Fprod (insert 31 ({3} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 31 ({3} : Finset ℕ)) (w20Kappa 17 {31}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3} : Finset ℕ))) ×ˢ ((insert 31 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0018 : w20Fprod (insert 37 ({3} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 37 ({3} : Finset ℕ)) (w20Kappa 17 {37}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3} : Finset ℕ))) ×ˢ ((insert 37 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0019 : w20Fprod (insert 41 ({3} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 41 ({3} : Finset ℕ)) (w20Kappa 17 {41}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3} : Finset ℕ))) ×ˢ ((insert 41 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0020 : w20Fprod (insert 43 ({3} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 43 ({3} : Finset ℕ)) (w20Kappa 17 {43}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3} : Finset ℕ))) ×ˢ ((insert 43 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0021 : w20Fprod (insert 47 ({3} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 47 ({3} : Finset ℕ)) (w20Kappa 17 {47}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3} : Finset ℕ))) ×ˢ ((insert 47 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0022 : w20Fprod (insert 53 ({3} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 53 ({3} : Finset ℕ)) (w20Kappa 17 {53}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3} : Finset ℕ))) ×ˢ ((insert 53 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0023 : w20Fprod (insert 59 ({3} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 59 ({3} : Finset ℕ)) (w20Kappa 17 {59}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3} : Finset ℕ))) ×ˢ ((insert 59 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0024 : w20Fprod (insert 61 ({3} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({3} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 61 ({3} : Finset ℕ)) (w20Kappa 17 {61}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3} : Finset ℕ))) ×ˢ ((insert 61 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0025 : w20Fprod (insert 5 ({3, 7} : Finset ℕ)) (w20Kappa 13 {5}) - w20Cross2 (insert 5 ({3, 7} : Finset ℕ)) 13 ≤ ((193 : ℚ) / 105) := by
  have hF : w20Fprod (insert 5 ({3, 7} : Finset ℕ)) (w20Kappa 13 {5}) = ((208 : ℚ) / 105) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 7} : Finset ℕ)) 13 = ((1 : ℚ) / 7) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 7} : Finset ℕ))) ×ˢ ((insert 5 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 5), (5, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0026 : w20Fprod (insert 19 ({3, 7} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 19 ({3, 7} : Finset ℕ)) (w20Kappa 17 {19}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 7} : Finset ℕ))) ×ˢ ((insert 19 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0027 : w20Fprod (insert 23 ({3, 7} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 23 ({3, 7} : Finset ℕ)) (w20Kappa 17 {23}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 7} : Finset ℕ))) ×ˢ ((insert 23 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0028 : w20Fprod (insert 29 ({3, 7} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 29 ({3, 7} : Finset ℕ)) (w20Kappa 17 {29}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 7} : Finset ℕ))) ×ˢ ((insert 29 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0029 : w20Fprod (insert 31 ({3, 7} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 31 ({3, 7} : Finset ℕ)) (w20Kappa 17 {31}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 7} : Finset ℕ))) ×ˢ ((insert 31 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0030 : w20Fprod (insert 37 ({3, 7} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 37 ({3, 7} : Finset ℕ)) (w20Kappa 17 {37}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 7} : Finset ℕ))) ×ˢ ((insert 37 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0031 : w20Fprod (insert 41 ({3, 7} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 41 ({3, 7} : Finset ℕ)) (w20Kappa 17 {41}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 7} : Finset ℕ))) ×ˢ ((insert 41 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0032 : w20Fprod (insert 43 ({3, 7} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 43 ({3, 7} : Finset ℕ)) (w20Kappa 17 {43}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 7} : Finset ℕ))) ×ˢ ((insert 43 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0033 : w20Fprod (insert 47 ({3, 7} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 47 ({3, 7} : Finset ℕ)) (w20Kappa 17 {47}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 7} : Finset ℕ))) ×ˢ ((insert 47 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0034 : w20Fprod (insert 53 ({3, 7} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 53 ({3, 7} : Finset ℕ)) (w20Kappa 17 {53}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 7} : Finset ℕ))) ×ˢ ((insert 53 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0035 : w20Fprod (insert 59 ({3, 7} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 59 ({3, 7} : Finset ℕ)) (w20Kappa 17 {59}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 7} : Finset ℕ))) ×ˢ ((insert 59 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0036 : w20Fprod (insert 61 ({3, 7} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({3, 7} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 61 ({3, 7} : Finset ℕ)) (w20Kappa 17 {61}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 7} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 7} : Finset ℕ))) ×ˢ ((insert 61 ({3, 7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0037 : w20Fprod (insert 5 ({3, 7, 11} : Finset ℕ)) (w20Kappa 13 {5}) - w20Cross2 (insert 5 ({3, 7, 11} : Finset ℕ)) 13 ≤ ((452 : ℚ) / 231) := by
  have hF : w20Fprod (insert 5 ({3, 7, 11} : Finset ℕ)) (w20Kappa 13 {5}) = ((832 : ℚ) / 385) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 7, 11} : Finset ℕ)) 13 = ((236 : ℚ) / 1155) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 5 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (3, 5), (7, 11), (5, 7), (5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0038 : w20Fprod (insert 19 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 19 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {19}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 19 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0039 : w20Fprod (insert 23 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 23 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {23}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 23 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0040 : w20Fprod (insert 29 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 29 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {29}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 29 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0041 : w20Fprod (insert 31 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 31 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {31}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 31 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0042 : w20Fprod (insert 37 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 37 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {37}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 37 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0043 : w20Fprod (insert 41 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 41 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {41}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 41 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0044 : w20Fprod (insert 43 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 43 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {43}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 43 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0045 : w20Fprod (insert 47 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 47 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {47}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 47 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0046 : w20Fprod (insert 53 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 53 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {53}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 53 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0047 : w20Fprod (insert 59 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 59 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {59}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 59 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0048 : w20Fprod (insert 61 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({3, 7, 11} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 61 ({3, 7, 11} : Finset ℕ)) (w20Kappa 17 {61}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 7, 11} : Finset ℕ))) ×ˢ ((insert 61 ({3, 7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0049 : w20Fprod (insert 19 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 19 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {19}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 19 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0050 : w20Fprod (insert 23 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 23 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {23}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 23 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0051 : w20Fprod (insert 29 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 29 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {29}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 29 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0052 : w20Fprod (insert 31 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 31 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {31}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 31 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0053 : w20Fprod (insert 37 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 37 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {37}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 37 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0054 : w20Fprod (insert 41 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 41 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {41}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 41 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0055 : w20Fprod (insert 43 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 43 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {43}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 43 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0056 : w20Fprod (insert 47 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 47 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {47}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 47 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0057 : w20Fprod (insert 53 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 53 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {53}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 53 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0058 : w20Fprod (insert 59 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 59 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {59}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 59 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0059 : w20Fprod (insert 61 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({3, 7, 11, 13} : Finset ℕ)) 17 ≤ ((5420 : ℚ) / 3003) := by
  have hF : w20Fprod (insert 61 ({3, 7, 11, 13} : Finset ℕ)) (w20Kappa 17 {61}) = ((64 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 7, 11, 13} : Finset ℕ)) 17 = ((404 : ℚ) / 3003) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 7, 11, 13} : Finset ℕ))) ×ˢ ((insert 61 ({3, 7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 11), (3, 13), (7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0060 : w20Fprod (insert 5 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {5}) - w20Cross2 (insert 5 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((452 : ℚ) / 231) := by
  have hF : w20Fprod (insert 5 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {5}) = ((832 : ℚ) / 385) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((236 : ℚ) / 1155) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (3, 5), (7, 11), (5, 7), (5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0061 : w20Fprod (insert 19 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {19}) - w20Cross2 (insert 19 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 19 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {19}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 19 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0062 : w20Fprod (insert 23 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {23}) - w20Cross2 (insert 23 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 23 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {23}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 23 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0063 : w20Fprod (insert 29 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {29}) - w20Cross2 (insert 29 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 29 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {29}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0064 : w20Fprod (insert 31 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {31}) - w20Cross2 (insert 31 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 31 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {31}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 31 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0065 : w20Fprod (insert 37 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {37}) - w20Cross2 (insert 37 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 37 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {37}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 37 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0066 : w20Fprod (insert 41 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {41}) - w20Cross2 (insert 41 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 41 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {41}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 41 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0067 : w20Fprod (insert 43 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {43}) - w20Cross2 (insert 43 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 43 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {43}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 43 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0068 : w20Fprod (insert 47 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {47}) - w20Cross2 (insert 47 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 47 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {47}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 47 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0069 : w20Fprod (insert 53 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {53}) - w20Cross2 (insert 53 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 53 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {53}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 53 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0070 : w20Fprod (insert 59 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {59}) - w20Cross2 (insert 59 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 59 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {59}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 59 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0071 : w20Fprod (insert 61 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {61}) - w20Cross2 (insert 61 ({3, 7, 11, 17} : Finset ℕ)) 13 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 61 ({3, 7, 11, 17} : Finset ℕ)) (w20Kappa 13 {61}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 7, 11, 17} : Finset ℕ))) ×ˢ ((insert 61 ({3, 7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0072 : w20Fprod (insert 5 ({3, 7, 13} : Finset ℕ)) (w20Kappa 11 {5}) - w20Cross2 (insert 5 ({3, 7, 13} : Finset ℕ)) 11 ≤ ((193 : ℚ) / 105) := by
  have hF : w20Fprod (insert 5 ({3, 7, 13} : Finset ℕ)) (w20Kappa 11 {5}) = ((208 : ℚ) / 105) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 7, 13} : Finset ℕ)) 11 = ((1 : ℚ) / 7) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 5 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7), (3, 5), (5, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0073 : w20Fprod (insert 19 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 19 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {19}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 19 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0074 : w20Fprod (insert 23 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 23 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {23}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 23 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0075 : w20Fprod (insert 29 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 29 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {29}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 29 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0076 : w20Fprod (insert 31 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 31 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {31}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 31 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0077 : w20Fprod (insert 37 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 37 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {37}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 37 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0078 : w20Fprod (insert 41 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 41 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {41}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 41 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0079 : w20Fprod (insert 43 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 43 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {43}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 43 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0080 : w20Fprod (insert 47 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 47 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {47}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 47 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0081 : w20Fprod (insert 53 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 53 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {53}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 53 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0082 : w20Fprod (insert 59 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 59 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {59}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 59 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0083 : w20Fprod (insert 61 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({3, 7, 13} : Finset ℕ)) 17 ≤ ((1387 : ℚ) / 819) := by
  have hF : w20Fprod (insert 61 ({3, 7, 13} : Finset ℕ)) (w20Kappa 17 {61}) = ((16 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 7, 13} : Finset ℕ)) 17 = ((23 : ℚ) / 273) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 7, 13} : Finset ℕ))) ×ˢ ((insert 61 ({3, 7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7), (3, 13), (7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0084 : w20Fprod (insert 5 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {5}) - w20Cross2 (insert 5 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((193 : ℚ) / 105) := by
  have hF : w20Fprod (insert 5 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {5}) = ((208 : ℚ) / 105) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 7) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7), (3, 5), (5, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0085 : w20Fprod (insert 19 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {19}) - w20Cross2 (insert 19 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 19 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {19}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0086 : w20Fprod (insert 23 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {23}) - w20Cross2 (insert 23 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 23 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {23}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0087 : w20Fprod (insert 29 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {29}) - w20Cross2 (insert 29 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 29 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {29}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0088 : w20Fprod (insert 31 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {31}) - w20Cross2 (insert 31 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 31 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {31}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0089 : w20Fprod (insert 37 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {37}) - w20Cross2 (insert 37 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 37 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {37}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0090 : w20Fprod (insert 41 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {41}) - w20Cross2 (insert 41 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 41 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {41}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0091 : w20Fprod (insert 43 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {43}) - w20Cross2 (insert 43 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 43 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {43}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0092 : w20Fprod (insert 47 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {47}) - w20Cross2 (insert 47 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 47 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {47}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0093 : w20Fprod (insert 53 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {53}) - w20Cross2 (insert 53 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 53 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {53}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0094 : w20Fprod (insert 59 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {59}) - w20Cross2 (insert 59 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 59 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {59}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0095 : w20Fprod (insert 61 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {61}) - w20Cross2 (insert 61 ({3, 7, 13, 17} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 61 ({3, 7, 13, 17} : Finset ℕ)) (w20Kappa 11 {61}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 7, 13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({3, 7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0096 : w20Fprod (insert 5 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {5}) - w20Cross2 (insert 5 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((193 : ℚ) / 105) := by
  have hF : w20Fprod (insert 5 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {5}) = ((208 : ℚ) / 105) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 7) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7), (3, 5), (5, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0097 : w20Fprod (insert 19 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {19}) - w20Cross2 (insert 19 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 19 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {19}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 19 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0098 : w20Fprod (insert 23 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {23}) - w20Cross2 (insert 23 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 23 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {23}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 23 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0099 : w20Fprod (insert 29 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {29}) - w20Cross2 (insert 29 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 29 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {29}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0100 : w20Fprod (insert 31 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {31}) - w20Cross2 (insert 31 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 31 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {31}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 31 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0101 : w20Fprod (insert 37 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {37}) - w20Cross2 (insert 37 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 37 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {37}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 37 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0102 : w20Fprod (insert 41 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {41}) - w20Cross2 (insert 41 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 41 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {41}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 41 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0103 : w20Fprod (insert 43 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {43}) - w20Cross2 (insert 43 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 43 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {43}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 43 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0104 : w20Fprod (insert 47 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {47}) - w20Cross2 (insert 47 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 47 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {47}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 47 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0105 : w20Fprod (insert 53 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {53}) - w20Cross2 (insert 53 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 53 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {53}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 53 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0106 : w20Fprod (insert 59 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {59}) - w20Cross2 (insert 59 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 59 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {59}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 59 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0107 : w20Fprod (insert 61 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {61}) - w20Cross2 (insert 61 ({3, 7, 17} : Finset ℕ)) 13 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 61 ({3, 7, 17} : Finset ℕ)) (w20Kappa 13 {61}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 7, 17} : Finset ℕ))) ×ˢ ((insert 61 ({3, 7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0108 : w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa 7 {5}) - w20Cross2 (insert 5 ({3, 11} : Finset ℕ)) 7 ≤ ((23 : ℚ) / 15) := by
  have hF : w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa 7 {5}) = ((8 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11} : Finset ℕ)) 7 = ((1 : ℚ) / 15) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = {(3, 5)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0109 : w20Fprod (insert 19 ({3, 11} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 19 ({3, 11} : Finset ℕ)) (w20Kappa 17 {19}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 11} : Finset ℕ))) ×ˢ ((insert 19 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0110 : w20Fprod (insert 23 ({3, 11} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 23 ({3, 11} : Finset ℕ)) (w20Kappa 17 {23}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 11} : Finset ℕ))) ×ˢ ((insert 23 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0111 : w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa 17 {29}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0112 : w20Fprod (insert 31 ({3, 11} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 31 ({3, 11} : Finset ℕ)) (w20Kappa 17 {31}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 11} : Finset ℕ))) ×ˢ ((insert 31 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0113 : w20Fprod (insert 37 ({3, 11} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 37 ({3, 11} : Finset ℕ)) (w20Kappa 17 {37}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 11} : Finset ℕ))) ×ˢ ((insert 37 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0114 : w20Fprod (insert 41 ({3, 11} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 41 ({3, 11} : Finset ℕ)) (w20Kappa 17 {41}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 11} : Finset ℕ))) ×ˢ ((insert 41 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0115 : w20Fprod (insert 43 ({3, 11} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 43 ({3, 11} : Finset ℕ)) (w20Kappa 17 {43}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 11} : Finset ℕ))) ×ˢ ((insert 43 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0116 : w20Fprod (insert 47 ({3, 11} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 47 ({3, 11} : Finset ℕ)) (w20Kappa 17 {47}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 11} : Finset ℕ))) ×ˢ ((insert 47 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0117 : w20Fprod (insert 53 ({3, 11} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 53 ({3, 11} : Finset ℕ)) (w20Kappa 17 {53}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 11} : Finset ℕ))) ×ˢ ((insert 53 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0118 : w20Fprod (insert 59 ({3, 11} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 59 ({3, 11} : Finset ℕ)) (w20Kappa 17 {59}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 11} : Finset ℕ))) ×ˢ ((insert 59 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0119 : w20Fprod (insert 61 ({3, 11} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({3, 11} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 61 ({3, 11} : Finset ℕ)) (w20Kappa 17 {61}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 11} : Finset ℕ))) ×ˢ ((insert 61 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0120 : w20Fprod (insert 5 ({3, 11, 13} : Finset ℕ)) (w20Kappa 7 {5}) - w20Cross2 (insert 5 ({3, 11, 13} : Finset ℕ)) 7 ≤ ((23 : ℚ) / 15) := by
  have hF : w20Fprod (insert 5 ({3, 11, 13} : Finset ℕ)) (w20Kappa 7 {5}) = ((8 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11, 13} : Finset ℕ)) 7 = ((1 : ℚ) / 15) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = {(3, 5)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0121 : w20Fprod (insert 19 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 19 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {19}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 19 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0122 : w20Fprod (insert 23 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 23 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {23}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 23 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0123 : w20Fprod (insert 29 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 29 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {29}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0124 : w20Fprod (insert 31 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 31 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {31}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 31 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0125 : w20Fprod (insert 37 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 37 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {37}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 37 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0126 : w20Fprod (insert 41 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 41 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {41}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 41 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0127 : w20Fprod (insert 43 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 43 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {43}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 43 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0128 : w20Fprod (insert 47 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 47 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {47}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 47 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0129 : w20Fprod (insert 53 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 53 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {53}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 53 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0130 : w20Fprod (insert 59 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 59 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {59}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 59 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0131 : w20Fprod (insert 61 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({3, 11, 13} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 61 ({3, 11, 13} : Finset ℕ)) (w20Kappa 17 {61}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 11, 13} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 11, 13} : Finset ℕ))) ×ˢ ((insert 61 ({3, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0132 : w20Fprod (insert 5 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {5}) - w20Cross2 (insert 5 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((23 : ℚ) / 15) := by
  have hF : w20Fprod (insert 5 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {5}) = ((8 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11, 13, 17} : Finset ℕ)) 7 = ((1 : ℚ) / 15) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = {(3, 5)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0133 : w20Fprod (insert 19 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {19}) - w20Cross2 (insert 19 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 19 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {19}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0134 : w20Fprod (insert 23 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {23}) - w20Cross2 (insert 23 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 23 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {23}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0135 : w20Fprod (insert 29 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {29}) - w20Cross2 (insert 29 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 29 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {29}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0136 : w20Fprod (insert 31 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {31}) - w20Cross2 (insert 31 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 31 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {31}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0137 : w20Fprod (insert 37 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {37}) - w20Cross2 (insert 37 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 37 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {37}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0138 : w20Fprod (insert 41 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {41}) - w20Cross2 (insert 41 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 41 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {41}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0139 : w20Fprod (insert 43 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {43}) - w20Cross2 (insert 43 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 43 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {43}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0140 : w20Fprod (insert 47 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {47}) - w20Cross2 (insert 47 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 47 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {47}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0141 : w20Fprod (insert 53 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {53}) - w20Cross2 (insert 53 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 53 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {53}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0142 : w20Fprod (insert 59 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {59}) - w20Cross2 (insert 59 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 59 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {59}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0143 : w20Fprod (insert 61 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {61}) - w20Cross2 (insert 61 ({3, 11, 13, 17} : Finset ℕ)) 7 ≤ ((4 : ℚ) / 3) := by
  have hF : w20Fprod (insert 61 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa 7 {61}) = ((4 : ℚ) / 3) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({3, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0144 : w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa 7 {5}) - w20Cross2 (insert 5 ({3, 11, 17} : Finset ℕ)) 7 ≤ ((23 : ℚ) / 15) := by
  have hF : w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa 7 {5}) = ((8 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11, 17} : Finset ℕ)) 7 = ((1 : ℚ) / 15) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = {(3, 5)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0145 : w20Fprod (insert 19 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {19}) - w20Cross2 (insert 19 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 19 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {19}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 19 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0146 : w20Fprod (insert 23 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {23}) - w20Cross2 (insert 23 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 23 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {23}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 23 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0147 : w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {29}) - w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {29}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0148 : w20Fprod (insert 31 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {31}) - w20Cross2 (insert 31 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 31 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {31}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 31 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0149 : w20Fprod (insert 37 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {37}) - w20Cross2 (insert 37 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 37 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {37}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 37 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0150 : w20Fprod (insert 41 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {41}) - w20Cross2 (insert 41 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 41 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {41}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 41 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0151 : w20Fprod (insert 43 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {43}) - w20Cross2 (insert 43 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 43 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {43}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 43 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0152 : w20Fprod (insert 47 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {47}) - w20Cross2 (insert 47 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 47 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {47}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 47 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0153 : w20Fprod (insert 53 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {53}) - w20Cross2 (insert 53 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 53 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {53}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 53 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0154 : w20Fprod (insert 59 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {59}) - w20Cross2 (insert 59 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 59 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {59}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 59 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0155 : w20Fprod (insert 61 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {61}) - w20Cross2 (insert 61 ({3, 11, 17} : Finset ℕ)) 13 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 61 ({3, 11, 17} : Finset ℕ)) (w20Kappa 13 {61}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 61 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0156 : w20Fprod (insert 5 ({3, 13} : Finset ℕ)) (w20Kappa 11 {5}) - w20Cross2 (insert 5 ({3, 13} : Finset ℕ)) 11 ≤ ((5 : ℚ) / 3) := by
  have hF : w20Fprod (insert 5 ({3, 13} : Finset ℕ)) (w20Kappa 11 {5}) = ((26 : ℚ) / 15) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 13} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 13} : Finset ℕ))) ×ˢ ((insert 5 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0157 : w20Fprod (insert 19 ({3, 13} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 19 ({3, 13} : Finset ℕ)) (w20Kappa 17 {19}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 13} : Finset ℕ))) ×ˢ ((insert 19 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0158 : w20Fprod (insert 23 ({3, 13} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 23 ({3, 13} : Finset ℕ)) (w20Kappa 17 {23}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 13} : Finset ℕ))) ×ˢ ((insert 23 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0159 : w20Fprod (insert 29 ({3, 13} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 29 ({3, 13} : Finset ℕ)) (w20Kappa 17 {29}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 13} : Finset ℕ))) ×ˢ ((insert 29 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0160 : w20Fprod (insert 31 ({3, 13} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 31 ({3, 13} : Finset ℕ)) (w20Kappa 17 {31}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 13} : Finset ℕ))) ×ˢ ((insert 31 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0161 : w20Fprod (insert 37 ({3, 13} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 37 ({3, 13} : Finset ℕ)) (w20Kappa 17 {37}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 13} : Finset ℕ))) ×ˢ ((insert 37 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0162 : w20Fprod (insert 41 ({3, 13} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 41 ({3, 13} : Finset ℕ)) (w20Kappa 17 {41}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 13} : Finset ℕ))) ×ˢ ((insert 41 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0163 : w20Fprod (insert 43 ({3, 13} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 43 ({3, 13} : Finset ℕ)) (w20Kappa 17 {43}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 13} : Finset ℕ))) ×ˢ ((insert 43 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0164 : w20Fprod (insert 47 ({3, 13} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 47 ({3, 13} : Finset ℕ)) (w20Kappa 17 {47}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 13} : Finset ℕ))) ×ˢ ((insert 47 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0165 : w20Fprod (insert 53 ({3, 13} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 53 ({3, 13} : Finset ℕ)) (w20Kappa 17 {53}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 13} : Finset ℕ))) ×ˢ ((insert 53 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0166 : w20Fprod (insert 59 ({3, 13} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 59 ({3, 13} : Finset ℕ)) (w20Kappa 17 {59}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 13} : Finset ℕ))) ×ˢ ((insert 59 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0167 : w20Fprod (insert 61 ({3, 13} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({3, 13} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 61 ({3, 13} : Finset ℕ)) (w20Kappa 17 {61}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 13} : Finset ℕ))) ×ˢ ((insert 61 ({3, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0168 : w20Fprod (insert 5 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {5}) - w20Cross2 (insert 5 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((5 : ℚ) / 3) := by
  have hF : w20Fprod (insert 5 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {5}) = ((26 : ℚ) / 15) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0169 : w20Fprod (insert 19 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {19}) - w20Cross2 (insert 19 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 19 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {19}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0170 : w20Fprod (insert 23 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {23}) - w20Cross2 (insert 23 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 23 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {23}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0171 : w20Fprod (insert 29 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {29}) - w20Cross2 (insert 29 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 29 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {29}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0172 : w20Fprod (insert 31 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {31}) - w20Cross2 (insert 31 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 31 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {31}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0173 : w20Fprod (insert 37 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {37}) - w20Cross2 (insert 37 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 37 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {37}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0174 : w20Fprod (insert 41 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {41}) - w20Cross2 (insert 41 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 41 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {41}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0175 : w20Fprod (insert 43 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {43}) - w20Cross2 (insert 43 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 43 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {43}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0176 : w20Fprod (insert 47 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {47}) - w20Cross2 (insert 47 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 47 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {47}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0177 : w20Fprod (insert 53 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {53}) - w20Cross2 (insert 53 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 53 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {53}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0178 : w20Fprod (insert 59 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {59}) - w20Cross2 (insert 59 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 59 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {59}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0179 : w20Fprod (insert 61 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {61}) - w20Cross2 (insert 61 ({3, 13, 17} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 61 ({3, 13, 17} : Finset ℕ)) (w20Kappa 11 {61}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({3, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0180 : w20Fprod (insert 5 ({3, 17} : Finset ℕ)) (w20Kappa 13 {5}) - w20Cross2 (insert 5 ({3, 17} : Finset ℕ)) 13 ≤ ((5 : ℚ) / 3) := by
  have hF : w20Fprod (insert 5 ({3, 17} : Finset ℕ)) (w20Kappa 13 {5}) = ((26 : ℚ) / 15) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 15) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 5)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0181 : w20Fprod (insert 19 ({3, 17} : Finset ℕ)) (w20Kappa 13 {19}) - w20Cross2 (insert 19 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 19 ({3, 17} : Finset ℕ)) (w20Kappa 13 {19}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({3, 17} : Finset ℕ))) ×ˢ ((insert 19 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0182 : w20Fprod (insert 23 ({3, 17} : Finset ℕ)) (w20Kappa 13 {23}) - w20Cross2 (insert 23 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 23 ({3, 17} : Finset ℕ)) (w20Kappa 13 {23}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({3, 17} : Finset ℕ))) ×ˢ ((insert 23 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0183 : w20Fprod (insert 29 ({3, 17} : Finset ℕ)) (w20Kappa 13 {29}) - w20Cross2 (insert 29 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 29 ({3, 17} : Finset ℕ)) (w20Kappa 13 {29}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0184 : w20Fprod (insert 31 ({3, 17} : Finset ℕ)) (w20Kappa 13 {31}) - w20Cross2 (insert 31 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 31 ({3, 17} : Finset ℕ)) (w20Kappa 13 {31}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({3, 17} : Finset ℕ))) ×ˢ ((insert 31 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0185 : w20Fprod (insert 37 ({3, 17} : Finset ℕ)) (w20Kappa 13 {37}) - w20Cross2 (insert 37 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 37 ({3, 17} : Finset ℕ)) (w20Kappa 13 {37}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({3, 17} : Finset ℕ))) ×ˢ ((insert 37 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0186 : w20Fprod (insert 41 ({3, 17} : Finset ℕ)) (w20Kappa 13 {41}) - w20Cross2 (insert 41 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 41 ({3, 17} : Finset ℕ)) (w20Kappa 13 {41}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({3, 17} : Finset ℕ))) ×ˢ ((insert 41 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0187 : w20Fprod (insert 43 ({3, 17} : Finset ℕ)) (w20Kappa 13 {43}) - w20Cross2 (insert 43 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 43 ({3, 17} : Finset ℕ)) (w20Kappa 13 {43}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({3, 17} : Finset ℕ))) ×ˢ ((insert 43 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0188 : w20Fprod (insert 47 ({3, 17} : Finset ℕ)) (w20Kappa 13 {47}) - w20Cross2 (insert 47 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 47 ({3, 17} : Finset ℕ)) (w20Kappa 13 {47}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({3, 17} : Finset ℕ))) ×ˢ ((insert 47 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0189 : w20Fprod (insert 53 ({3, 17} : Finset ℕ)) (w20Kappa 13 {53}) - w20Cross2 (insert 53 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 53 ({3, 17} : Finset ℕ)) (w20Kappa 13 {53}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({3, 17} : Finset ℕ))) ×ˢ ((insert 53 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0190 : w20Fprod (insert 59 ({3, 17} : Finset ℕ)) (w20Kappa 13 {59}) - w20Cross2 (insert 59 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 59 ({3, 17} : Finset ℕ)) (w20Kappa 13 {59}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({3, 17} : Finset ℕ))) ×ˢ ((insert 59 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0191 : w20Fprod (insert 61 ({3, 17} : Finset ℕ)) (w20Kappa 13 {61}) - w20Cross2 (insert 61 ({3, 17} : Finset ℕ)) 13 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 61 ({3, 17} : Finset ℕ)) (w20Kappa 13 {61}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({3, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({3, 17} : Finset ℕ))) ×ˢ ((insert 61 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0192 : w20Fprod (insert 5 ({7} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({7} : Finset ℕ)) 17 ≤ ((47 : ℚ) / 35) := by
  have hF : w20Fprod (insert 5 ({7} : Finset ℕ)) (w20Kappa 17 {5}) = ((48 : ℚ) / 35) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({7} : Finset ℕ)) 17 = ((1 : ℚ) / 35) := by
    unfold w20Cross2
    rw [show (((insert 5 ({7} : Finset ℕ))) ×ˢ ((insert 5 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0193 : w20Fprod (insert 19 ({7} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 19 ({7} : Finset ℕ)) (w20Kappa 17 {19}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({7} : Finset ℕ))) ×ˢ ((insert 19 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0194 : w20Fprod (insert 23 ({7} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 23 ({7} : Finset ℕ)) (w20Kappa 17 {23}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({7} : Finset ℕ))) ×ˢ ((insert 23 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0195 : w20Fprod (insert 29 ({7} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 29 ({7} : Finset ℕ)) (w20Kappa 17 {29}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({7} : Finset ℕ))) ×ˢ ((insert 29 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0196 : w20Fprod (insert 31 ({7} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 31 ({7} : Finset ℕ)) (w20Kappa 17 {31}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({7} : Finset ℕ))) ×ˢ ((insert 31 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0197 : w20Fprod (insert 37 ({7} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 37 ({7} : Finset ℕ)) (w20Kappa 17 {37}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({7} : Finset ℕ))) ×ˢ ((insert 37 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0198 : w20Fprod (insert 41 ({7} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 41 ({7} : Finset ℕ)) (w20Kappa 17 {41}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({7} : Finset ℕ))) ×ˢ ((insert 41 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0199 : w20Fprod (insert 43 ({7} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 43 ({7} : Finset ℕ)) (w20Kappa 17 {43}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({7} : Finset ℕ))) ×ˢ ((insert 43 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0200 : w20Fprod (insert 47 ({7} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 47 ({7} : Finset ℕ)) (w20Kappa 17 {47}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({7} : Finset ℕ))) ×ˢ ((insert 47 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0201 : w20Fprod (insert 53 ({7} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 53 ({7} : Finset ℕ)) (w20Kappa 17 {53}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({7} : Finset ℕ))) ×ˢ ((insert 53 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0202 : w20Fprod (insert 59 ({7} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 59 ({7} : Finset ℕ)) (w20Kappa 17 {59}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({7} : Finset ℕ))) ×ˢ ((insert 59 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0203 : w20Fprod (insert 61 ({7} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({7} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 61 ({7} : Finset ℕ)) (w20Kappa 17 {61}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({7} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({7} : Finset ℕ))) ×ˢ ((insert 61 ({7} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0204 : w20Fprod (insert 5 ({7, 11} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({7, 11} : Finset ℕ)) 17 ≤ ((79 : ℚ) / 55) := by
  have hF : w20Fprod (insert 5 ({7, 11} : Finset ℕ)) (w20Kappa 17 {5}) = ((576 : ℚ) / 385) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({7, 11} : Finset ℕ)) 17 = ((23 : ℚ) / 385) := by
    unfold w20Cross2
    rw [show (((insert 5 ({7, 11} : Finset ℕ))) ×ˢ ((insert 5 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (5, 7), (5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0205 : w20Fprod (insert 19 ({7, 11} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 19 ({7, 11} : Finset ℕ)) (w20Kappa 17 {19}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 19 ({7, 11} : Finset ℕ))) ×ˢ ((insert 19 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0206 : w20Fprod (insert 23 ({7, 11} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 23 ({7, 11} : Finset ℕ)) (w20Kappa 17 {23}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 23 ({7, 11} : Finset ℕ))) ×ˢ ((insert 23 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0207 : w20Fprod (insert 29 ({7, 11} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 29 ({7, 11} : Finset ℕ)) (w20Kappa 17 {29}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 29 ({7, 11} : Finset ℕ))) ×ˢ ((insert 29 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0208 : w20Fprod (insert 31 ({7, 11} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 31 ({7, 11} : Finset ℕ)) (w20Kappa 17 {31}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 31 ({7, 11} : Finset ℕ))) ×ˢ ((insert 31 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0209 : w20Fprod (insert 37 ({7, 11} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 37 ({7, 11} : Finset ℕ)) (w20Kappa 17 {37}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 37 ({7, 11} : Finset ℕ))) ×ˢ ((insert 37 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0210 : w20Fprod (insert 41 ({7, 11} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 41 ({7, 11} : Finset ℕ)) (w20Kappa 17 {41}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 41 ({7, 11} : Finset ℕ))) ×ˢ ((insert 41 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0211 : w20Fprod (insert 43 ({7, 11} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 43 ({7, 11} : Finset ℕ)) (w20Kappa 17 {43}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 43 ({7, 11} : Finset ℕ))) ×ˢ ((insert 43 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0212 : w20Fprod (insert 47 ({7, 11} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 47 ({7, 11} : Finset ℕ)) (w20Kappa 17 {47}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 47 ({7, 11} : Finset ℕ))) ×ˢ ((insert 47 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0213 : w20Fprod (insert 53 ({7, 11} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 53 ({7, 11} : Finset ℕ)) (w20Kappa 17 {53}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 53 ({7, 11} : Finset ℕ))) ×ˢ ((insert 53 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0214 : w20Fprod (insert 59 ({7, 11} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 59 ({7, 11} : Finset ℕ)) (w20Kappa 17 {59}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 59 ({7, 11} : Finset ℕ))) ×ˢ ((insert 59 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0215 : w20Fprod (insert 61 ({7, 11} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({7, 11} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 61 ({7, 11} : Finset ℕ)) (w20Kappa 17 {61}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({7, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 61 ({7, 11} : Finset ℕ))) ×ˢ ((insert 61 ({7, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0216 : w20Fprod (insert 5 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((7598 : ℚ) / 5005) := by
  have hF : w20Fprod (insert 5 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {5}) = ((1152 : ℚ) / 715) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({7, 11, 13} : Finset ℕ)) 17 = ((466 : ℚ) / 5005) := by
    unfold w20Cross2
    rw [show (((insert 5 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 5 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13), (5, 7), (5, 11), (5, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0217 : w20Fprod (insert 19 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 19 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {19}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 19 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 19 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0218 : w20Fprod (insert 23 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 23 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {23}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 23 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 23 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0219 : w20Fprod (insert 29 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 29 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {29}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 29 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 29 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0220 : w20Fprod (insert 31 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 31 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {31}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 31 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 31 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0221 : w20Fprod (insert 37 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 37 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {37}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 37 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 37 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0222 : w20Fprod (insert 41 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 41 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {41}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 41 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 41 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0223 : w20Fprod (insert 43 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 43 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {43}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 43 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 43 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0224 : w20Fprod (insert 47 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 47 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {47}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 47 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 47 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0225 : w20Fprod (insert 53 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 53 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {53}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 53 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 53 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0226 : w20Fprod (insert 59 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 59 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {59}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 59 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 59 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0227 : w20Fprod (insert 61 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({7, 11, 13} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 77) := by
  have hF : w20Fprod (insert 61 ({7, 11, 13} : Finset ℕ)) (w20Kappa 17 {61}) = ((192 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({7, 11, 13} : Finset ℕ)) 17 = ((31 : ℚ) / 1001) := by
    unfold w20Cross2
    rw [show (((insert 61 ({7, 11, 13} : Finset ℕ))) ×ˢ ((insert 61 ({7, 11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11), (7, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0228 : w20Fprod (insert 5 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {5}) - w20Cross2 (insert 5 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 5 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {5}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0229 : w20Fprod (insert 19 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {19}) - w20Cross2 (insert 19 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 19 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {19}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0230 : w20Fprod (insert 23 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {23}) - w20Cross2 (insert 23 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 23 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {23}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0231 : w20Fprod (insert 29 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {29}) - w20Cross2 (insert 29 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0232 : w20Fprod (insert 31 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {31}) - w20Cross2 (insert 31 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 31 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {31}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0233 : w20Fprod (insert 37 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {37}) - w20Cross2 (insert 37 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 37 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {37}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0234 : w20Fprod (insert 41 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {41}) - w20Cross2 (insert 41 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 41 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {41}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0235 : w20Fprod (insert 43 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {43}) - w20Cross2 (insert 43 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 43 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {43}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0236 : w20Fprod (insert 47 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {47}) - w20Cross2 (insert 47 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 47 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {47}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0237 : w20Fprod (insert 53 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {53}) - w20Cross2 (insert 53 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 53 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {53}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0238 : w20Fprod (insert 59 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {59}) - w20Cross2 (insert 59 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 59 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {59}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0239 : w20Fprod (insert 61 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {61}) - w20Cross2 (insert 61 ({7, 11, 13, 17} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 61 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa 3 {61}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({7, 11, 13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({7, 11, 13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({7, 11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0240 : w20Fprod (insert 5 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {5}) - w20Cross2 (insert 5 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((79 : ℚ) / 55) := by
  have hF : w20Fprod (insert 5 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {5}) = ((576 : ℚ) / 385) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({7, 11, 17} : Finset ℕ)) 13 = ((23 : ℚ) / 385) := by
    unfold w20Cross2
    rw [show (((insert 5 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11), (5, 7), (5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0241 : w20Fprod (insert 19 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {19}) - w20Cross2 (insert 19 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 19 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {19}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 19 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 19 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0242 : w20Fprod (insert 23 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {23}) - w20Cross2 (insert 23 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 23 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {23}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 23 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 23 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0243 : w20Fprod (insert 29 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {29}) - w20Cross2 (insert 29 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 29 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {29}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 29 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0244 : w20Fprod (insert 31 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {31}) - w20Cross2 (insert 31 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 31 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {31}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 31 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 31 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0245 : w20Fprod (insert 37 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {37}) - w20Cross2 (insert 37 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 37 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {37}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 37 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 37 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0246 : w20Fprod (insert 41 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {41}) - w20Cross2 (insert 41 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 41 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {41}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 41 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 41 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0247 : w20Fprod (insert 43 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {43}) - w20Cross2 (insert 43 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 43 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {43}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 43 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 43 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0248 : w20Fprod (insert 47 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {47}) - w20Cross2 (insert 47 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 47 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {47}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 47 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 47 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0249 : w20Fprod (insert 53 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {53}) - w20Cross2 (insert 53 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 53 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {53}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 53 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 53 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0250 : w20Fprod (insert 59 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {59}) - w20Cross2 (insert 59 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 59 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {59}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 59 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 59 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0251 : w20Fprod (insert 61 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {61}) - w20Cross2 (insert 61 ({7, 11, 17} : Finset ℕ)) 13 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 61 ({7, 11, 17} : Finset ℕ)) (w20Kappa 13 {61}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({7, 11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 61 ({7, 11, 17} : Finset ℕ))) ×ˢ ((insert 61 ({7, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0252 : w20Fprod (insert 5 ({7, 13} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({7, 13} : Finset ℕ)) 17 ≤ ((647 : ℚ) / 455) := by
  have hF : w20Fprod (insert 5 ({7, 13} : Finset ℕ)) (w20Kappa 17 {5}) = ((96 : ℚ) / 65) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({7, 13} : Finset ℕ)) 17 = ((5 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 5 ({7, 13} : Finset ℕ))) ×ˢ ((insert 5 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13), (5, 7), (5, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0253 : w20Fprod (insert 19 ({7, 13} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 19 ({7, 13} : Finset ℕ)) (w20Kappa 17 {19}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 19 ({7, 13} : Finset ℕ))) ×ˢ ((insert 19 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0254 : w20Fprod (insert 23 ({7, 13} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 23 ({7, 13} : Finset ℕ)) (w20Kappa 17 {23}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 23 ({7, 13} : Finset ℕ))) ×ˢ ((insert 23 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0255 : w20Fprod (insert 29 ({7, 13} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 29 ({7, 13} : Finset ℕ)) (w20Kappa 17 {29}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 29 ({7, 13} : Finset ℕ))) ×ˢ ((insert 29 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0256 : w20Fprod (insert 31 ({7, 13} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 31 ({7, 13} : Finset ℕ)) (w20Kappa 17 {31}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 31 ({7, 13} : Finset ℕ))) ×ˢ ((insert 31 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0257 : w20Fprod (insert 37 ({7, 13} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 37 ({7, 13} : Finset ℕ)) (w20Kappa 17 {37}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 37 ({7, 13} : Finset ℕ))) ×ˢ ((insert 37 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0258 : w20Fprod (insert 41 ({7, 13} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 41 ({7, 13} : Finset ℕ)) (w20Kappa 17 {41}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 41 ({7, 13} : Finset ℕ))) ×ˢ ((insert 41 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0259 : w20Fprod (insert 43 ({7, 13} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 43 ({7, 13} : Finset ℕ)) (w20Kappa 17 {43}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 43 ({7, 13} : Finset ℕ))) ×ˢ ((insert 43 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0260 : w20Fprod (insert 47 ({7, 13} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 47 ({7, 13} : Finset ℕ)) (w20Kappa 17 {47}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 47 ({7, 13} : Finset ℕ))) ×ˢ ((insert 47 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0261 : w20Fprod (insert 53 ({7, 13} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 53 ({7, 13} : Finset ℕ)) (w20Kappa 17 {53}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 53 ({7, 13} : Finset ℕ))) ×ˢ ((insert 53 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0262 : w20Fprod (insert 59 ({7, 13} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 59 ({7, 13} : Finset ℕ)) (w20Kappa 17 {59}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 59 ({7, 13} : Finset ℕ))) ×ˢ ((insert 59 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0263 : w20Fprod (insert 61 ({7, 13} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({7, 13} : Finset ℕ)) 17 ≤ ((111 : ℚ) / 91) := by
  have hF : w20Fprod (insert 61 ({7, 13} : Finset ℕ)) (w20Kappa 17 {61}) = ((16 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({7, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 91) := by
    unfold w20Cross2
    rw [show (((insert 61 ({7, 13} : Finset ℕ))) ×ˢ ((insert 61 ({7, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0264 : w20Fprod (insert 5 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {5}) - w20Cross2 (insert 5 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((47 : ℚ) / 35) := by
  have hF : w20Fprod (insert 5 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {5}) = ((48 : ℚ) / 35) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({7, 13, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 35) := by
    unfold w20Cross2
    rw [show (((insert 5 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(5, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0265 : w20Fprod (insert 19 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {19}) - w20Cross2 (insert 19 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 19 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {19}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0266 : w20Fprod (insert 23 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {23}) - w20Cross2 (insert 23 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 23 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {23}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0267 : w20Fprod (insert 29 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {29}) - w20Cross2 (insert 29 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 29 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {29}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0268 : w20Fprod (insert 31 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {31}) - w20Cross2 (insert 31 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 31 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {31}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0269 : w20Fprod (insert 37 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {37}) - w20Cross2 (insert 37 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 37 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {37}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0270 : w20Fprod (insert 41 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {41}) - w20Cross2 (insert 41 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 41 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {41}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0271 : w20Fprod (insert 43 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {43}) - w20Cross2 (insert 43 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 43 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {43}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0272 : w20Fprod (insert 47 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {47}) - w20Cross2 (insert 47 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 47 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {47}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0273 : w20Fprod (insert 53 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {53}) - w20Cross2 (insert 53 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 53 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {53}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0274 : w20Fprod (insert 59 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {59}) - w20Cross2 (insert 59 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 59 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {59}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0275 : w20Fprod (insert 61 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {61}) - w20Cross2 (insert 61 ({7, 13, 17} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 61 ({7, 13, 17} : Finset ℕ)) (w20Kappa 11 {61}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({7, 13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({7, 13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({7, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0276 : w20Fprod (insert 5 ({7, 17} : Finset ℕ)) (w20Kappa 13 {5}) - w20Cross2 (insert 5 ({7, 17} : Finset ℕ)) 13 ≤ ((47 : ℚ) / 35) := by
  have hF : w20Fprod (insert 5 ({7, 17} : Finset ℕ)) (w20Kappa 13 {5}) = ((48 : ℚ) / 35) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({7, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 35) := by
    unfold w20Cross2
    rw [show (((insert 5 ({7, 17} : Finset ℕ))) ×ˢ ((insert 5 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(5, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0277 : w20Fprod (insert 19 ({7, 17} : Finset ℕ)) (w20Kappa 13 {19}) - w20Cross2 (insert 19 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 19 ({7, 17} : Finset ℕ)) (w20Kappa 13 {19}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({7, 17} : Finset ℕ))) ×ˢ ((insert 19 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0278 : w20Fprod (insert 23 ({7, 17} : Finset ℕ)) (w20Kappa 13 {23}) - w20Cross2 (insert 23 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 23 ({7, 17} : Finset ℕ)) (w20Kappa 13 {23}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({7, 17} : Finset ℕ))) ×ˢ ((insert 23 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0279 : w20Fprod (insert 29 ({7, 17} : Finset ℕ)) (w20Kappa 13 {29}) - w20Cross2 (insert 29 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 29 ({7, 17} : Finset ℕ)) (w20Kappa 13 {29}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({7, 17} : Finset ℕ))) ×ˢ ((insert 29 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0280 : w20Fprod (insert 31 ({7, 17} : Finset ℕ)) (w20Kappa 13 {31}) - w20Cross2 (insert 31 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 31 ({7, 17} : Finset ℕ)) (w20Kappa 13 {31}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({7, 17} : Finset ℕ))) ×ˢ ((insert 31 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0281 : w20Fprod (insert 37 ({7, 17} : Finset ℕ)) (w20Kappa 13 {37}) - w20Cross2 (insert 37 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 37 ({7, 17} : Finset ℕ)) (w20Kappa 13 {37}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({7, 17} : Finset ℕ))) ×ˢ ((insert 37 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0282 : w20Fprod (insert 41 ({7, 17} : Finset ℕ)) (w20Kappa 13 {41}) - w20Cross2 (insert 41 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 41 ({7, 17} : Finset ℕ)) (w20Kappa 13 {41}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({7, 17} : Finset ℕ))) ×ˢ ((insert 41 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0283 : w20Fprod (insert 43 ({7, 17} : Finset ℕ)) (w20Kappa 13 {43}) - w20Cross2 (insert 43 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 43 ({7, 17} : Finset ℕ)) (w20Kappa 13 {43}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({7, 17} : Finset ℕ))) ×ˢ ((insert 43 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0284 : w20Fprod (insert 47 ({7, 17} : Finset ℕ)) (w20Kappa 13 {47}) - w20Cross2 (insert 47 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 47 ({7, 17} : Finset ℕ)) (w20Kappa 13 {47}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({7, 17} : Finset ℕ))) ×ˢ ((insert 47 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0285 : w20Fprod (insert 53 ({7, 17} : Finset ℕ)) (w20Kappa 13 {53}) - w20Cross2 (insert 53 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 53 ({7, 17} : Finset ℕ)) (w20Kappa 13 {53}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({7, 17} : Finset ℕ))) ×ˢ ((insert 53 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0286 : w20Fprod (insert 59 ({7, 17} : Finset ℕ)) (w20Kappa 13 {59}) - w20Cross2 (insert 59 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 59 ({7, 17} : Finset ℕ)) (w20Kappa 13 {59}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({7, 17} : Finset ℕ))) ×ˢ ((insert 59 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0287 : w20Fprod (insert 61 ({7, 17} : Finset ℕ)) (w20Kappa 13 {61}) - w20Cross2 (insert 61 ({7, 17} : Finset ℕ)) 13 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 61 ({7, 17} : Finset ℕ)) (w20Kappa 13 {61}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({7, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({7, 17} : Finset ℕ))) ×ˢ ((insert 61 ({7, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0288 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({11} : Finset ℕ)) 17 ≤ ((71 : ℚ) / 55) := by
  have hF : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 17 {5}) = ((72 : ℚ) / 55) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11} : Finset ℕ)) 17 = ((1 : ℚ) / 55) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0289 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 17 {19}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0290 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 17 {23}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0291 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 17 {29}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0292 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 17 {31}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0293 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 17 {37}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0294 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 17 {41}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0295 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 17 {43}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0296 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 17 {47}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0297 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 17 {53}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0298 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 17 {59}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0299 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({11} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 17 {61}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0300 : w20Fprod (insert 5 ({11, 13} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({11, 13} : Finset ℕ)) 17 ≤ ((89 : ℚ) / 65) := by
  have hF : w20Fprod (insert 5 ({11, 13} : Finset ℕ)) (w20Kappa 17 {5}) = ((1008 : ℚ) / 715) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 13} : Finset ℕ)) 17 = ((29 : ℚ) / 715) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 13} : Finset ℕ))) ×ˢ ((insert 5 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13), (5, 11), (5, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0301 : w20Fprod (insert 19 ({11, 13} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 19 ({11, 13} : Finset ℕ)) (w20Kappa 17 {19}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 19 ({11, 13} : Finset ℕ))) ×ˢ ((insert 19 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0302 : w20Fprod (insert 23 ({11, 13} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 23 ({11, 13} : Finset ℕ)) (w20Kappa 17 {23}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 23 ({11, 13} : Finset ℕ))) ×ˢ ((insert 23 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0303 : w20Fprod (insert 29 ({11, 13} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 29 ({11, 13} : Finset ℕ)) (w20Kappa 17 {29}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 13} : Finset ℕ))) ×ˢ ((insert 29 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0304 : w20Fprod (insert 31 ({11, 13} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 31 ({11, 13} : Finset ℕ)) (w20Kappa 17 {31}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 31 ({11, 13} : Finset ℕ))) ×ˢ ((insert 31 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0305 : w20Fprod (insert 37 ({11, 13} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 37 ({11, 13} : Finset ℕ)) (w20Kappa 17 {37}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 37 ({11, 13} : Finset ℕ))) ×ˢ ((insert 37 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0306 : w20Fprod (insert 41 ({11, 13} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 41 ({11, 13} : Finset ℕ)) (w20Kappa 17 {41}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 41 ({11, 13} : Finset ℕ))) ×ˢ ((insert 41 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0307 : w20Fprod (insert 43 ({11, 13} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 43 ({11, 13} : Finset ℕ)) (w20Kappa 17 {43}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 43 ({11, 13} : Finset ℕ))) ×ˢ ((insert 43 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0308 : w20Fprod (insert 47 ({11, 13} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 47 ({11, 13} : Finset ℕ)) (w20Kappa 17 {47}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 47 ({11, 13} : Finset ℕ))) ×ˢ ((insert 47 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0309 : w20Fprod (insert 53 ({11, 13} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 53 ({11, 13} : Finset ℕ)) (w20Kappa 17 {53}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 53 ({11, 13} : Finset ℕ))) ×ˢ ((insert 53 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0310 : w20Fprod (insert 59 ({11, 13} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 59 ({11, 13} : Finset ℕ)) (w20Kappa 17 {59}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 59 ({11, 13} : Finset ℕ))) ×ˢ ((insert 59 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0311 : w20Fprod (insert 61 ({11, 13} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({11, 13} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 61 ({11, 13} : Finset ℕ)) (w20Kappa 17 {61}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({11, 13} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 61 ({11, 13} : Finset ℕ))) ×ˢ ((insert 61 ({11, 13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0312 : w20Fprod (insert 5 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {5}) - w20Cross2 (insert 5 ({11, 13, 17} : Finset ℕ)) 7 ≤ ((6 : ℚ) / 5) := by
  have hF : w20Fprod (insert 5 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {5}) = ((6 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0313 : w20Fprod (insert 19 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {19}) - w20Cross2 (insert 19 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 19 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {19}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0314 : w20Fprod (insert 23 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {23}) - w20Cross2 (insert 23 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 23 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {23}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0315 : w20Fprod (insert 29 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {29}) - w20Cross2 (insert 29 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0316 : w20Fprod (insert 31 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {31}) - w20Cross2 (insert 31 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 31 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {31}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0317 : w20Fprod (insert 37 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {37}) - w20Cross2 (insert 37 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 37 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {37}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0318 : w20Fprod (insert 41 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {41}) - w20Cross2 (insert 41 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 41 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {41}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0319 : w20Fprod (insert 43 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {43}) - w20Cross2 (insert 43 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 43 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {43}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0320 : w20Fprod (insert 47 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {47}) - w20Cross2 (insert 47 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 47 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {47}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0321 : w20Fprod (insert 53 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {53}) - w20Cross2 (insert 53 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 53 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {53}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0322 : w20Fprod (insert 59 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {59}) - w20Cross2 (insert 59 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 59 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {59}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0323 : w20Fprod (insert 61 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {61}) - w20Cross2 (insert 61 ({11, 13, 17} : Finset ℕ)) 7 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 61 ({11, 13, 17} : Finset ℕ)) (w20Kappa 7 {61}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({11, 13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({11, 13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({11, 13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0324 : w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa 13 {5}) - w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) 13 ≤ ((71 : ℚ) / 55) := by
  have hF : w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa 13 {5}) = ((72 : ℚ) / 55) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) 13 = ((1 : ℚ) / 55) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0325 : w20Fprod (insert 19 ({11, 17} : Finset ℕ)) (w20Kappa 13 {19}) - w20Cross2 (insert 19 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 19 ({11, 17} : Finset ℕ)) (w20Kappa 13 {19}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({11, 17} : Finset ℕ))) ×ˢ ((insert 19 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0326 : w20Fprod (insert 23 ({11, 17} : Finset ℕ)) (w20Kappa 13 {23}) - w20Cross2 (insert 23 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 23 ({11, 17} : Finset ℕ)) (w20Kappa 13 {23}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({11, 17} : Finset ℕ))) ×ˢ ((insert 23 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0327 : w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa 13 {29}) - w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa 13 {29}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0328 : w20Fprod (insert 31 ({11, 17} : Finset ℕ)) (w20Kappa 13 {31}) - w20Cross2 (insert 31 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 31 ({11, 17} : Finset ℕ)) (w20Kappa 13 {31}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({11, 17} : Finset ℕ))) ×ˢ ((insert 31 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0329 : w20Fprod (insert 37 ({11, 17} : Finset ℕ)) (w20Kappa 13 {37}) - w20Cross2 (insert 37 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 37 ({11, 17} : Finset ℕ)) (w20Kappa 13 {37}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({11, 17} : Finset ℕ))) ×ˢ ((insert 37 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0330 : w20Fprod (insert 41 ({11, 17} : Finset ℕ)) (w20Kappa 13 {41}) - w20Cross2 (insert 41 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 41 ({11, 17} : Finset ℕ)) (w20Kappa 13 {41}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({11, 17} : Finset ℕ))) ×ˢ ((insert 41 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0331 : w20Fprod (insert 43 ({11, 17} : Finset ℕ)) (w20Kappa 13 {43}) - w20Cross2 (insert 43 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 43 ({11, 17} : Finset ℕ)) (w20Kappa 13 {43}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({11, 17} : Finset ℕ))) ×ˢ ((insert 43 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0332 : w20Fprod (insert 47 ({11, 17} : Finset ℕ)) (w20Kappa 13 {47}) - w20Cross2 (insert 47 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 47 ({11, 17} : Finset ℕ)) (w20Kappa 13 {47}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({11, 17} : Finset ℕ))) ×ˢ ((insert 47 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0333 : w20Fprod (insert 53 ({11, 17} : Finset ℕ)) (w20Kappa 13 {53}) - w20Cross2 (insert 53 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 53 ({11, 17} : Finset ℕ)) (w20Kappa 13 {53}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({11, 17} : Finset ℕ))) ×ˢ ((insert 53 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0334 : w20Fprod (insert 59 ({11, 17} : Finset ℕ)) (w20Kappa 13 {59}) - w20Cross2 (insert 59 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 59 ({11, 17} : Finset ℕ)) (w20Kappa 13 {59}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({11, 17} : Finset ℕ))) ×ˢ ((insert 59 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0335 : w20Fprod (insert 61 ({11, 17} : Finset ℕ)) (w20Kappa 13 {61}) - w20Cross2 (insert 61 ({11, 17} : Finset ℕ)) 13 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 61 ({11, 17} : Finset ℕ)) (w20Kappa 13 {61}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({11, 17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({11, 17} : Finset ℕ))) ×ˢ ((insert 61 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0336 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({13} : Finset ℕ)) 17 ≤ ((83 : ℚ) / 65) := by
  have hF : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 17 {5}) = ((84 : ℚ) / 65) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({13} : Finset ℕ)) 17 = ((1 : ℚ) / 65) := by
    unfold w20Cross2
    rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0337 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 17 {19}) - w20Cross2 (insert 19 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 17 {19}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0338 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 17 {23}) - w20Cross2 (insert 23 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 17 {23}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0339 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 17 {29}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0340 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 17 {31}) - w20Cross2 (insert 31 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 17 {31}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0341 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 17 {37}) - w20Cross2 (insert 37 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 17 {37}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0342 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 17 {41}) - w20Cross2 (insert 41 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 17 {41}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0343 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 17 {43}) - w20Cross2 (insert 43 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 17 {43}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0344 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 17 {47}) - w20Cross2 (insert 47 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 17 {47}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0345 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 17 {53}) - w20Cross2 (insert 53 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 17 {53}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0346 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 17 {59}) - w20Cross2 (insert 59 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 17 {59}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0347 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 17 {61}) - w20Cross2 (insert 61 ({13} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 17 {61}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0348 : w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa 11 {5}) - w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) 11 ≤ ((6 : ℚ) / 5) := by
  have hF : w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa 11 {5}) = ((6 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0349 : w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa 11 {19}) - w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa 11 {19}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0350 : w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa 11 {23}) - w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa 11 {23}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0351 : w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa 11 {29}) - w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa 11 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0352 : w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa 11 {31}) - w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa 11 {31}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0353 : w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa 11 {37}) - w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa 11 {37}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0354 : w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa 11 {41}) - w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa 11 {41}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0355 : w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa 11 {43}) - w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa 11 {43}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0356 : w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa 11 {47}) - w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa 11 {47}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0357 : w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa 11 {53}) - w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa 11 {53}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0358 : w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa 11 {59}) - w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa 11 {59}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0359 : w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa 11 {61}) - w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa 11 {61}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0360 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 13 {5}) - w20Cross2 (insert 5 ({17} : Finset ℕ)) 13 ≤ ((6 : ℚ) / 5) := by
  have hF : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 13 {5}) = ((6 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0361 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 13 {19}) - w20Cross2 (insert 19 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 13 {19}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 19 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0362 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 13 {23}) - w20Cross2 (insert 23 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 13 {23}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 23 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0363 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 13 {29}) - w20Cross2 (insert 29 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 13 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0364 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 13 {31}) - w20Cross2 (insert 31 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 13 {31}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 31 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0365 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 13 {37}) - w20Cross2 (insert 37 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 13 {37}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 37 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0366 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 13 {41}) - w20Cross2 (insert 41 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 13 {41}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 41 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0367 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 13 {43}) - w20Cross2 (insert 43 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 13 {43}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 43 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0368 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 13 {47}) - w20Cross2 (insert 47 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 13 {47}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 47 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0369 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 13 {53}) - w20Cross2 (insert 53 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 13 {53}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 53 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0370 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 13 {59}) - w20Cross2 (insert 59 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 13 {59}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 59 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_A_0371 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 13 {61}) - w20Cross2 (insert 61 ({17} : Finset ℕ)) 13 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 13 {61}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 61 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num




open Finset

theorem w19B_B_0001 : w20Fprod (insert 5 (∅ : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 (∅ : Finset ℕ)) 23 ≤ ((6 : ℚ) / 5) := by
  have hF : w20Fprod (insert 5 (∅ : Finset ℕ)) (w20Kappa 23 {5}) = ((6 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 (∅ : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 (∅ : Finset ℕ))) ×ˢ ((insert 5 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0002 : w20Fprod (insert 7 (∅ : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 (∅ : Finset ℕ)) 23 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 7 (∅ : Finset ℕ)) (w20Kappa 23 {7}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 (∅ : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 7 (∅ : Finset ℕ))) ×ˢ ((insert 7 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0003 : w20Fprod (insert 13 (∅ : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 (∅ : Finset ℕ)) 23 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 13 (∅ : Finset ℕ)) (w20Kappa 23 {13}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 (∅ : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 13 (∅ : Finset ℕ))) ×ˢ ((insert 13 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0004 : w20Fprod (insert 29 (∅ : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 (∅ : Finset ℕ)) 23 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 (∅ : Finset ℕ)) (w20Kappa 23 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 (∅ : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 (∅ : Finset ℕ))) ×ˢ ((insert 29 (∅ : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0005 : w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({3} : Finset ℕ)) 23 ≤ ((26 : ℚ) / 15) := by
  have hF : w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa 23 {5}) = ((26 : ℚ) / 15) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3} : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3} : Finset ℕ))) ×ˢ ((insert 5 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0006 : w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({3} : Finset ℕ)) 23 ≤ ((104 : ℚ) / 63) := by
  have hF : w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa 23 {7}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3} : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3} : Finset ℕ))) ×ˢ ((insert 7 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0007 : w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({3} : Finset ℕ)) 23 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa 23 {13}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3} : Finset ℕ)) 23 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3} : Finset ℕ))) ×ˢ ((insert 13 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0008 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({3} : Finset ℕ)) 23 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 23 {29}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3} : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0009 : w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({3, 11} : Finset ℕ)) 23 ≤ ((304 : ℚ) / 165) := by
  have hF : w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa 23 {5}) = ((104 : ℚ) / 55) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11} : Finset ℕ)) 23 = ((8 : ℚ) / 165) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0010 : w20Fprod (insert 7 ({3, 11} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({3, 11} : Finset ℕ)) 23 ≤ ((58 : ℚ) / 33) := by
  have hF : w20Fprod (insert 7 ({3, 11} : Finset ℕ)) (w20Kappa 23 {7}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 11} : Finset ℕ)) 23 = ((10 : ℚ) / 231) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 11} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0011 : w20Fprod (insert 13 ({3, 11} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({3, 11} : Finset ℕ)) 23 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 13 ({3, 11} : Finset ℕ)) (w20Kappa 23 {13}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 11} : Finset ℕ)) 23 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 11} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0012 : w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({3, 11} : Finset ℕ)) 23 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa 23 {29}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11} : Finset ℕ)) 23 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0013 : w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({3, 11, 17} : Finset ℕ)) 23 ≤ ((5377 : ℚ) / 2805) := by
  have hF : w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 {5}) = ((1872 : ℚ) / 935) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11, 17} : Finset ℕ)) 23 = ((239 : ℚ) / 2805) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17), (5, 11), (5, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0014 : w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa 19 {7}) - w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) 19 ≤ ((1000 : ℚ) / 561) := by
  have hF : w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa 19 {7}) = ((2496 : ℚ) / 1309) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) 19 = ((488 : ℚ) / 3927) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 7), (11, 17), (7, 11), (7, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0015 : w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) 23 ≤ ((1130 : ℚ) / 663) := by
  have hF : w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 {13}) = ((336 : ℚ) / 187) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) 23 = ((674 : ℚ) / 7293) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0016 : w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) 23 ≤ ((905 : ℚ) / 561) := by
  have hF : w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 {29}) = ((312 : ℚ) / 187) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) 23 = ((31 : ℚ) / 561) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0017 : w20Fprod (insert 5 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({3, 11, 17, 19} : Finset ℕ)) 23 ≤ ((105863 : ℚ) / 53295) := by
  have hF : w20Fprod (insert 5 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 {5}) = ((7488 : ℚ) / 3553) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((587 : ℚ) / 4845) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19), (5, 11), (5, 17), (5, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0018 : w20Fprod (insert 7 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({3, 11, 17, 19} : Finset ℕ)) 23 ≤ ((141583 : ℚ) / 74613) := by
  have hF : w20Fprod (insert 7 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 {7}) = ((49920 : ℚ) / 24871) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((481 : ℚ) / 4389) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19), (7, 11), (7, 17), (7, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0019 : w20Fprod (insert 13 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({3, 11, 17, 19} : Finset ℕ)) 23 ≤ ((7430 : ℚ) / 4199) := by
  have hF : w20Fprod (insert 13 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 {13}) = ((6720 : ℚ) / 3553) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((5630 : ℚ) / 46189) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (3, 13), (11, 17), (11, 19), (11, 13), (17, 19), (13, 17), (13, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0020 : w20Fprod (insert 29 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({3, 11, 17, 19} : Finset ℕ)) 23 ≤ ((940 : ℚ) / 561) := by
  have hF : w20Fprod (insert 29 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 {29}) = ((6240 : ℚ) / 3553) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((860 : ℚ) / 10659) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0021 : w20Fprod (insert 5 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 {5}) - w20Cross2 (insert 5 ({3, 11, 17, 23} : Finset ℕ)) 19 ≤ ((5377 : ℚ) / 2805) := by
  have hF : w20Fprod (insert 5 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 {5}) = ((1872 : ℚ) / 935) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((239 : ℚ) / 2805) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17), (5, 11), (5, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0022 : w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 {7}) - w20Cross2 (insert 7 ({3, 11, 17, 23} : Finset ℕ)) 19 ≤ ((1000 : ℚ) / 561) := by
  have hF : w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 {7}) = ((2496 : ℚ) / 1309) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((488 : ℚ) / 3927) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 7), (11, 17), (7, 11), (7, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0023 : w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 {13}) - w20Cross2 (insert 13 ({3, 11, 17, 23} : Finset ℕ)) 19 ≤ ((1130 : ℚ) / 663) := by
  have hF : w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 {13}) = ((336 : ℚ) / 187) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((674 : ℚ) / 7293) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0024 : w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 {29}) - w20Cross2 (insert 29 ({3, 11, 17, 23} : Finset ℕ)) 19 ≤ ((905 : ℚ) / 561) := by
  have hF : w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 {29}) = ((312 : ℚ) / 187) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((31 : ℚ) / 561) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0025 : w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) 17 ≤ ((304 : ℚ) / 165) := by
  have hF : w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 {5}) = ((104 : ℚ) / 55) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) 17 = ((8 : ℚ) / 165) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0026 : w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 {7}) - w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 {7}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0027 : w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) 23 ≤ ((56 : ℚ) / 33) := by
  have hF : w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 {13}) = ((1120 : ℚ) / 627) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) 23 = ((56 : ℚ) / 627) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (3, 13), (11, 19), (11, 13), (13, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0028 : w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) 23 ≤ ((53 : ℚ) / 33) := by
  have hF : w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 {29}) = ((1040 : ℚ) / 627) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) 23 = ((1 : ℚ) / 19) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0029 : w20Fprod (insert 5 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({3, 11, 19, 23} : Finset ℕ)) 17 ≤ ((304 : ℚ) / 165) := by
  have hF : w20Fprod (insert 5 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 {5}) = ((104 : ℚ) / 55) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((8 : ℚ) / 165) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0030 : w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 {7}) - w20Cross2 (insert 7 ({3, 11, 19, 23} : Finset ℕ)) 17 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 {7}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0031 : w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 {13}) - w20Cross2 (insert 13 ({3, 11, 19, 23} : Finset ℕ)) 17 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 {13}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0032 : w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3, 11, 19, 23} : Finset ℕ)) 17 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 {29}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0033 : w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 {5}) - w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) 19 ≤ ((304 : ℚ) / 165) := by
  have hF : w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 {5}) = ((104 : ℚ) / 55) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) 19 = ((8 : ℚ) / 165) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0034 : w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 {7}) - w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) 19 ≤ ((395 : ℚ) / 231) := by
  have hF : w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 {7}) = ((416 : ℚ) / 231) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 11) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 7), (7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0035 : w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 {13}) - w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) 19 ≤ ((701 : ℚ) / 429) := by
  have hF : w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 {13}) = ((56 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) 19 = ((9 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 13), (11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0036 : w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 {29}) - w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) 19 ≤ ((17 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 {29}) = ((52 : ℚ) / 33) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 33) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0037 : w20Fprod (insert 5 ({3, 17} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({3, 17} : Finset ℕ)) 23 ≤ ((92 : ℚ) / 51) := by
  have hF : w20Fprod (insert 5 ({3, 17} : Finset ℕ)) (w20Kappa 23 {5}) = ((156 : ℚ) / 85) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 17} : Finset ℕ)) 23 = ((8 : ℚ) / 255) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (5, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0038 : w20Fprod (insert 7 ({3, 17} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({3, 17} : Finset ℕ)) 23 ≤ ((614 : ℚ) / 357) := by
  have hF : w20Fprod (insert 7 ({3, 17} : Finset ℕ)) (w20Kappa 23 {7}) = ((208 : ℚ) / 119) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 17} : Finset ℕ)) 23 = ((10 : ℚ) / 357) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 17} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (7, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0039 : w20Fprod (insert 13 ({3, 17} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({3, 17} : Finset ℕ)) 23 ≤ ((353 : ℚ) / 221) := by
  have hF : w20Fprod (insert 13 ({3, 17} : Finset ℕ)) (w20Kappa 23 {13}) = ((28 : ℚ) / 17) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 17} : Finset ℕ)) 23 = ((11 : ℚ) / 221) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 17} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 13), (13, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0040 : w20Fprod (insert 29 ({3, 17} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({3, 17} : Finset ℕ)) 23 ≤ ((77 : ℚ) / 51) := by
  have hF : w20Fprod (insert 29 ({3, 17} : Finset ℕ)) (w20Kappa 23 {29}) = ((26 : ℚ) / 17) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 17} : Finset ℕ)) 23 = ((1 : ℚ) / 51) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0041 : w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 {5}) - w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) 11 ≤ ((5 : ℚ) / 3) := by
  have hF : w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 {5}) = ((26 : ℚ) / 15) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0042 : w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) 23 ≤ ((4033 : ℚ) / 2261) := by
  have hF : w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 {7}) = ((4160 : ℚ) / 2261) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) 23 = ((127 : ℚ) / 2261) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19), (7, 17), (7, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0043 : w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) 23 ≤ ((20902 : ℚ) / 12597) := by
  have hF : w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 {13}) = ((560 : ℚ) / 323) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) 23 = ((938 : ℚ) / 12597) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (3, 13), (17, 19), (13, 17), (13, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0044 : w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) 23 ≤ ((507 : ℚ) / 323) := by
  have hF : w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 {29}) = ((520 : ℚ) / 323) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) 23 = ((13 : ℚ) / 323) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0045 : w20Fprod (insert 5 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 {5}) - w20Cross2 (insert 5 ({3, 17, 19, 23} : Finset ℕ)) 11 ≤ ((5 : ℚ) / 3) := by
  have hF : w20Fprod (insert 5 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 {5}) = ((26 : ℚ) / 15) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 17, 19, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0046 : w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 {7}) - w20Cross2 (insert 7 ({3, 17, 19, 23} : Finset ℕ)) 11 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 {7}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 17, 19, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0047 : w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 {13}) - w20Cross2 (insert 13 ({3, 17, 19, 23} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 {13}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0048 : w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 {29}) - w20Cross2 (insert 29 ({3, 17, 19, 23} : Finset ℕ)) 11 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 {29}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0049 : w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 {5}) - w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) 19 ≤ ((92 : ℚ) / 51) := by
  have hF : w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 {5}) = ((156 : ℚ) / 85) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) 19 = ((8 : ℚ) / 255) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (5, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0050 : w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 {7}) - w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) 19 ≤ ((199 : ℚ) / 119) := by
  have hF : w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 {7}) = ((208 : ℚ) / 119) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) 19 = ((9 : ℚ) / 119) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (3, 7), (7, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0051 : w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 {13}) - w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) 19 ≤ ((353 : ℚ) / 221) := by
  have hF : w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 {13}) = ((28 : ℚ) / 17) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) 19 = ((11 : ℚ) / 221) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (3, 13), (13, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0052 : w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 {29}) - w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) 19 ≤ ((77 : ℚ) / 51) := by
  have hF : w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 {29}) = ((26 : ℚ) / 17) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 51) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0053 : w20Fprod (insert 5 ({3, 19} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({3, 19} : Finset ℕ)) 23 ≤ ((512 : ℚ) / 285) := by
  have hF : w20Fprod (insert 5 ({3, 19} : Finset ℕ)) (w20Kappa 23 {5}) = ((104 : ℚ) / 57) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 19} : Finset ℕ)) 23 = ((8 : ℚ) / 285) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19), (5, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0054 : w20Fprod (insert 7 ({3, 19} : Finset ℕ)) (w20Kappa 17 {7}) - w20Cross2 (insert 7 ({3, 19} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 7 ({3, 19} : Finset ℕ)) (w20Kappa 17 {7}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0055 : w20Fprod (insert 13 ({3, 19} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({3, 19} : Finset ℕ)) 23 ≤ ((3535 : ℚ) / 2223) := by
  have hF : w20Fprod (insert 13 ({3, 19} : Finset ℕ)) (w20Kappa 23 {13}) = ((280 : ℚ) / 171) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 19} : Finset ℕ)) 23 = ((35 : ℚ) / 741) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19), (3, 13), (13, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0056 : w20Fprod (insert 29 ({3, 19} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({3, 19} : Finset ℕ)) 23 ≤ ((257 : ℚ) / 171) := by
  have hF : w20Fprod (insert 29 ({3, 19} : Finset ℕ)) (w20Kappa 23 {29}) = ((260 : ℚ) / 171) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 19} : Finset ℕ)) 23 = ((1 : ℚ) / 57) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0057 : w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) 17 ≤ ((26 : ℚ) / 15) := by
  have hF : w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 {5}) = ((26 : ℚ) / 15) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0058 : w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 {7}) - w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) 17 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 {7}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0059 : w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 {13}) - w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) 17 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 {13}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0060 : w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) 17 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 {29}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0061 : w20Fprod (insert 5 ({3, 23} : Finset ℕ)) (w20Kappa 19 {5}) - w20Cross2 (insert 5 ({3, 23} : Finset ℕ)) 19 ≤ ((26 : ℚ) / 15) := by
  have hF : w20Fprod (insert 5 ({3, 23} : Finset ℕ)) (w20Kappa 19 {5}) = ((26 : ℚ) / 15) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({3, 23} : Finset ℕ)) 19 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({3, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0062 : w20Fprod (insert 7 ({3, 23} : Finset ℕ)) (w20Kappa 19 {7}) - w20Cross2 (insert 7 ({3, 23} : Finset ℕ)) 19 ≤ ((101 : ℚ) / 63) := by
  have hF : w20Fprod (insert 7 ({3, 23} : Finset ℕ)) (w20Kappa 19 {7}) = ((104 : ℚ) / 63) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({3, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 21) := by
    unfold w20Cross2
    rw [show (((insert 7 ({3, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 7)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0063 : w20Fprod (insert 13 ({3, 23} : Finset ℕ)) (w20Kappa 19 {13}) - w20Cross2 (insert 13 ({3, 23} : Finset ℕ)) 19 ≤ ((179 : ℚ) / 117) := by
  have hF : w20Fprod (insert 13 ({3, 23} : Finset ℕ)) (w20Kappa 19 {13}) = ((14 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({3, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 39) := by
    unfold w20Cross2
    rw [show (((insert 13 ({3, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0064 : w20Fprod (insert 29 ({3, 23} : Finset ℕ)) (w20Kappa 19 {29}) - w20Cross2 (insert 29 ({3, 23} : Finset ℕ)) 19 ≤ ((13 : ℚ) / 9) := by
  have hF : w20Fprod (insert 29 ({3, 23} : Finset ℕ)) (w20Kappa 19 {29}) = ((13 : ℚ) / 9) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({3, 23} : Finset ℕ)) 19 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({3, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0065 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({11} : Finset ℕ)) 23 ≤ ((71 : ℚ) / 55) := by
  have hF : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 23 {5}) = ((72 : ℚ) / 55) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11} : Finset ℕ)) 23 = ((1 : ℚ) / 55) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0066 : w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({11} : Finset ℕ)) 23 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa 23 {7}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({11} : Finset ℕ)) 23 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 7 ({11} : Finset ℕ))) ×ˢ ((insert 7 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0067 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({11} : Finset ℕ)) 23 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 23 {13}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({11} : Finset ℕ)) 23 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0068 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({11} : Finset ℕ)) 23 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 23 {29}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11} : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0069 : w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) 23 ≤ ((1263 : ℚ) / 935) := by
  have hF : w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa 23 {5}) = ((1296 : ℚ) / 935) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) 23 = ((3 : ℚ) / 85) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (5, 11), (5, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0070 : w20Fprod (insert 7 ({11, 17} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({11, 17} : Finset ℕ)) 23 ≤ ((1693 : ℚ) / 1309) := by
  have hF : w20Fprod (insert 7 ({11, 17} : Finset ℕ)) (w20Kappa 23 {7}) = ((1728 : ℚ) / 1309) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({11, 17} : Finset ℕ)) 23 = ((5 : ℚ) / 187) := by
    unfold w20Cross2
    rw [show (((insert 7 ({11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (7, 11), (7, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0071 : w20Fprod (insert 13 ({11, 17} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({11, 17} : Finset ℕ)) 23 ≤ ((2983 : ℚ) / 2431) := by
  have hF : w20Fprod (insert 13 ({11, 17} : Finset ℕ)) (w20Kappa 23 {13}) = ((3024 : ℚ) / 2431) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({11, 17} : Finset ℕ)) 23 = ((41 : ℚ) / 2431) := by
    unfold w20Cross2
    rw [show (((insert 13 ({11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 13), (13, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0072 : w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) 23 ≤ ((215 : ℚ) / 187) := by
  have hF : w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa 23 {29}) = ((216 : ℚ) / 187) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) 23 = ((1 : ℚ) / 187) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0073 : w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({11, 17, 19} : Finset ℕ)) 23 ≤ ((1314 : ℚ) / 935) := by
  have hF : w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 {5}) = ((5184 : ℚ) / 3553) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 17, 19} : Finset ℕ)) 23 = ((954 : ℚ) / 17765) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19), (5, 11), (5, 17), (5, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0074 : w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({11, 17, 19} : Finset ℕ)) 23 ≤ ((33512 : ℚ) / 24871) := by
  have hF : w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 {7}) = ((34560 : ℚ) / 24871) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({11, 17, 19} : Finset ℕ)) 23 = ((1048 : ℚ) / 24871) := by
    unfold w20Cross2
    rw [show (((insert 7 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19), (7, 11), (7, 17), (7, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0075 : w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({11, 17, 19} : Finset ℕ)) 23 ≤ ((4550 : ℚ) / 3553) := by
  have hF : w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 {13}) = ((60480 : ℚ) / 46189) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({11, 17, 19} : Finset ℕ)) 23 = ((70 : ℚ) / 2431) := by
    unfold w20Cross2
    rw [show (((insert 13 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (11, 13), (17, 19), (13, 17), (13, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0076 : w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({11, 17, 19} : Finset ℕ)) 23 ≤ ((4273 : ℚ) / 3553) := by
  have hF : w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 {29}) = ((4320 : ℚ) / 3553) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 17, 19} : Finset ℕ)) 23 = ((47 : ℚ) / 3553) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0077 : w20Fprod (insert 5 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 {5}) - w20Cross2 (insert 5 ({11, 17, 19, 23} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 5 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 {5}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0078 : w20Fprod (insert 7 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 {7}) - w20Cross2 (insert 7 ({11, 17, 19, 23} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 7 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 {7}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({11, 17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 7 ({11, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0079 : w20Fprod (insert 13 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 {13}) - w20Cross2 (insert 13 ({11, 17, 19, 23} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 13 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 {13}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({11, 17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 13 ({11, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0080 : w20Fprod (insert 29 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 {29}) - w20Cross2 (insert 29 ({11, 17, 19, 23} : Finset ℕ)) 3 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0081 : w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 {5}) - w20Cross2 (insert 5 ({11, 17, 23} : Finset ℕ)) 19 ≤ ((1263 : ℚ) / 935) := by
  have hF : w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 {5}) = ((1296 : ℚ) / 935) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 17, 23} : Finset ℕ)) 19 = ((3 : ℚ) / 85) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17), (5, 11), (5, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0082 : w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 {7}) - w20Cross2 (insert 7 ({11, 17, 23} : Finset ℕ)) 19 ≤ ((1693 : ℚ) / 1309) := by
  have hF : w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 {7}) = ((1728 : ℚ) / 1309) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({11, 17, 23} : Finset ℕ)) 19 = ((5 : ℚ) / 187) := by
    unfold w20Cross2
    rw [show (((insert 7 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17), (7, 11), (7, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0083 : w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 {13}) - w20Cross2 (insert 13 ({11, 17, 23} : Finset ℕ)) 19 ≤ ((2983 : ℚ) / 2431) := by
  have hF : w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 {13}) = ((3024 : ℚ) / 2431) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({11, 17, 23} : Finset ℕ)) 19 = ((41 : ℚ) / 2431) := by
    unfold w20Cross2
    rw [show (((insert 13 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17), (11, 13), (13, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0084 : w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 {29}) - w20Cross2 (insert 29 ({11, 17, 23} : Finset ℕ)) 19 ≤ ((215 : ℚ) / 187) := by
  have hF : w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 {29}) = ((216 : ℚ) / 187) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 187) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0085 : w20Fprod (insert 5 ({11, 19} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({11, 19} : Finset ℕ)) 23 ≤ ((281 : ℚ) / 209) := by
  have hF : w20Fprod (insert 5 ({11, 19} : Finset ℕ)) (w20Kappa 23 {5}) = ((288 : ℚ) / 209) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 19} : Finset ℕ)) 23 = ((7 : ℚ) / 209) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19), (5, 11), (5, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0086 : w20Fprod (insert 7 ({11, 19} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({11, 19} : Finset ℕ)) 23 ≤ ((269 : ℚ) / 209) := by
  have hF : w20Fprod (insert 7 ({11, 19} : Finset ℕ)) (w20Kappa 23 {7}) = ((1920 : ℚ) / 1463) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({11, 19} : Finset ℕ)) 23 = ((37 : ℚ) / 1463) := by
    unfold w20Cross2
    rw [show (((insert 7 ({11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19), (7, 11), (7, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0087 : w20Fprod (insert 13 ({11, 19} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({11, 19} : Finset ℕ)) 23 ≤ ((3317 : ℚ) / 2717) := by
  have hF : w20Fprod (insert 13 ({11, 19} : Finset ℕ)) (w20Kappa 23 {13}) = ((3360 : ℚ) / 2717) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({11, 19} : Finset ℕ)) 23 = ((43 : ℚ) / 2717) := by
    unfold w20Cross2
    rw [show (((insert 13 ({11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19), (11, 13), (13, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0088 : w20Fprod (insert 29 ({11, 19} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({11, 19} : Finset ℕ)) 23 ≤ ((239 : ℚ) / 209) := by
  have hF : w20Fprod (insert 29 ({11, 19} : Finset ℕ)) (w20Kappa 23 {29}) = ((240 : ℚ) / 209) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 19} : Finset ℕ)) 23 = ((1 : ℚ) / 209) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0089 : w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({11, 19, 23} : Finset ℕ)) 17 ≤ ((71 : ℚ) / 55) := by
  have hF : w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 {5}) = ((72 : ℚ) / 55) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 55) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0090 : w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 {7}) - w20Cross2 (insert 7 ({11, 19, 23} : Finset ℕ)) 17 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 {7}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 7 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0091 : w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 {13}) - w20Cross2 (insert 13 ({11, 19, 23} : Finset ℕ)) 17 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 {13}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 13 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0092 : w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({11, 19, 23} : Finset ℕ)) 17 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 {29}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0093 : w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa 19 {5}) - w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) 19 ≤ ((71 : ℚ) / 55) := by
  have hF : w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa 19 {5}) = ((72 : ℚ) / 55) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 55) := by
    unfold w20Cross2
    rw [show (((insert 5 ({11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(5, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0094 : w20Fprod (insert 7 ({11, 23} : Finset ℕ)) (w20Kappa 19 {7}) - w20Cross2 (insert 7 ({11, 23} : Finset ℕ)) 19 ≤ ((95 : ℚ) / 77) := by
  have hF : w20Fprod (insert 7 ({11, 23} : Finset ℕ)) (w20Kappa 19 {7}) = ((96 : ℚ) / 77) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 77) := by
    unfold w20Cross2
    rw [show (((insert 7 ({11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(7, 11)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0095 : w20Fprod (insert 13 ({11, 23} : Finset ℕ)) (w20Kappa 19 {13}) - w20Cross2 (insert 13 ({11, 23} : Finset ℕ)) 19 ≤ ((167 : ℚ) / 143) := by
  have hF : w20Fprod (insert 13 ({11, 23} : Finset ℕ)) (w20Kappa 19 {13}) = ((168 : ℚ) / 143) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 143) := by
    unfold w20Cross2
    rw [show (((insert 13 ({11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 13)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0096 : w20Fprod (insert 29 ({11, 23} : Finset ℕ)) (w20Kappa 19 {29}) - w20Cross2 (insert 29 ({11, 23} : Finset ℕ)) 19 ≤ ((12 : ℚ) / 11) := by
  have hF : w20Fprod (insert 29 ({11, 23} : Finset ℕ)) (w20Kappa 19 {29}) = ((12 : ℚ) / 11) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({11, 23} : Finset ℕ)) 19 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0097 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({17} : Finset ℕ)) 23 ≤ ((107 : ℚ) / 85) := by
  have hF : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 23 {5}) = ((108 : ℚ) / 85) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({17} : Finset ℕ)) 23 = ((1 : ℚ) / 85) := by
    unfold w20Cross2
    rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(5, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0098 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({17} : Finset ℕ)) 23 ≤ ((143 : ℚ) / 119) := by
  have hF : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 23 {7}) = ((144 : ℚ) / 119) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({17} : Finset ℕ)) 23 = ((1 : ℚ) / 119) := by
    unfold w20Cross2
    rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(7, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0099 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({17} : Finset ℕ)) 23 ≤ ((251 : ℚ) / 221) := by
  have hF : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 23 {13}) = ((252 : ℚ) / 221) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({17} : Finset ℕ)) 23 = ((1 : ℚ) / 221) := by
    unfold w20Cross2
    rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(13, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0100 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({17} : Finset ℕ)) 23 ≤ ((18 : ℚ) / 17) := by
  have hF : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 23 {29}) = ((18 : ℚ) / 17) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({17} : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0101 : w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) 23 ≤ ((2119 : ℚ) / 1615) := by
  have hF : w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa 23 {5}) = ((432 : ℚ) / 323) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) 23 = ((41 : ℚ) / 1615) := by
    unfold w20Cross2
    rw [show (((insert 5 ({17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19), (5, 17), (5, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0102 : w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) 23 ≤ ((2837 : ℚ) / 2261) := by
  have hF : w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa 23 {7}) = ((2880 : ℚ) / 2261) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) 23 = ((43 : ℚ) / 2261) := by
    unfold w20Cross2
    rw [show (((insert 7 ({17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19), (7, 17), (7, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0103 : w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) 23 ≤ ((4991 : ℚ) / 4199) := by
  have hF : w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa 23 {13}) = ((5040 : ℚ) / 4199) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) 23 = ((49 : ℚ) / 4199) := by
    unfold w20Cross2
    rw [show (((insert 13 ({17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19), (13, 17), (13, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0104 : w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) 23 ≤ ((359 : ℚ) / 323) := by
  have hF : w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa 23 {29}) = ((360 : ℚ) / 323) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) 23 = ((1 : ℚ) / 323) := by
    unfold w20Cross2
    rw [show (((insert 29 ({17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0105 : w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 {5}) - w20Cross2 (insert 5 ({17, 19, 23} : Finset ℕ)) 11 ≤ ((6 : ℚ) / 5) := by
  have hF : w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 {5}) = ((6 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0106 : w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 {7}) - w20Cross2 (insert 7 ({17, 19, 23} : Finset ℕ)) 11 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 {7}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 7 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0107 : w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 {13}) - w20Cross2 (insert 13 ({17, 19, 23} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 {13}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 13 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0108 : w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 {29}) - w20Cross2 (insert 29 ({17, 19, 23} : Finset ℕ)) 11 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0109 : w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa 19 {5}) - w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) 19 ≤ ((107 : ℚ) / 85) := by
  have hF : w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa 19 {5}) = ((108 : ℚ) / 85) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 85) := by
    unfold w20Cross2
    rw [show (((insert 5 ({17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(5, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0110 : w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa 19 {7}) - w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) 19 ≤ ((143 : ℚ) / 119) := by
  have hF : w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa 19 {7}) = ((144 : ℚ) / 119) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 119) := by
    unfold w20Cross2
    rw [show (((insert 7 ({17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(7, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0111 : w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa 19 {13}) - w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) 19 ≤ ((251 : ℚ) / 221) := by
  have hF : w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa 19 {13}) = ((252 : ℚ) / 221) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 221) := by
    unfold w20Cross2
    rw [show (((insert 13 ({17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(13, 17)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0112 : w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa 19 {29}) - w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) 19 ≤ ((18 : ℚ) / 17) := by
  have hF : w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa 19 {29}) = ((18 : ℚ) / 17) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) 19 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0113 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 23 {5}) - w20Cross2 (insert 5 ({19} : Finset ℕ)) 23 ≤ ((119 : ℚ) / 95) := by
  have hF : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 23 {5}) = ((24 : ℚ) / 19) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({19} : Finset ℕ)) 23 = ((1 : ℚ) / 95) := by
    unfold w20Cross2
    rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(5, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0114 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 23 {7}) - w20Cross2 (insert 7 ({19} : Finset ℕ)) 23 ≤ ((159 : ℚ) / 133) := by
  have hF : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 23 {7}) = ((160 : ℚ) / 133) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({19} : Finset ℕ)) 23 = ((1 : ℚ) / 133) := by
    unfold w20Cross2
    rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(7, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0115 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 23 {13}) - w20Cross2 (insert 13 ({19} : Finset ℕ)) 23 ≤ ((279 : ℚ) / 247) := by
  have hF : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 23 {13}) = ((280 : ℚ) / 247) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({19} : Finset ℕ)) 23 = ((1 : ℚ) / 247) := by
    unfold w20Cross2
    rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(13, 19)} from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0116 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 23 {29}) - w20Cross2 (insert 29 ({19} : Finset ℕ)) 23 ≤ ((20 : ℚ) / 19) := by
  have hF : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 23 {29}) = ((20 : ℚ) / 19) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({19} : Finset ℕ)) 23 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0117 : w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa 17 {5}) - w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) 17 ≤ ((6 : ℚ) / 5) := by
  have hF : w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa 17 {5}) = ((6 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0118 : w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa 17 {7}) - w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) 17 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa 17 {7}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 7 ({19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0119 : w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa 17 {13}) - w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) 17 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa 17 {13}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 13 ({19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0120 : w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa 17 {29}) - w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) 17 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa 17 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0121 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 19 {5}) - w20Cross2 (insert 5 ({23} : Finset ℕ)) 19 ≤ ((6 : ℚ) / 5) := by
  have hF : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 19 {5}) = ((6 : ℚ) / 5) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 5 ({23} : Finset ℕ)) 19 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0122 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 19 {7}) - w20Cross2 (insert 7 ({23} : Finset ℕ)) 19 ≤ ((8 : ℚ) / 7) := by
  have hF : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 19 {7}) = ((8 : ℚ) / 7) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 7 ({23} : Finset ℕ)) 19 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0123 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 19 {13}) - w20Cross2 (insert 13 ({23} : Finset ℕ)) 19 ≤ ((14 : ℚ) / 13) := by
  have hF : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 19 {13}) = ((14 : ℚ) / 13) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 13 ({23} : Finset ℕ)) 19 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

theorem w19B_B_0124 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 19 {29}) - w20Cross2 (insert 29 ({23} : Finset ℕ)) 19 ≤ (1 : ℚ) := by
  have hF : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 19 {29}) = (1 : ℚ) := by
    norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
  have hX : w20Cross2 (insert 29 ({23} : Finset ℕ)) 19 = (0 : ℚ) := by
    unfold w20Cross2
    rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  rw [hF, hX]
  norm_num

end Erdos470
