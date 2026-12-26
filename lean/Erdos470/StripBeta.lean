import Erdos470.Qprime
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination

/-!
Wave-3 W3-E1 scratch: the prime-power strip formula for `beta`.

For `n = C * p^(f+1)` with `p` prime not dividing `C`, write `bt = beta n`.
Then `(p : ℤ) ∣ 2 * sigma C + bt`; writing `p * s = 2 * sigma C + bt` we have
`s ≡ bt (mod p^f)` and `beta C = bt + k * sigma (p^f)` where `s = bt + k * p^f`.
In particular `beta C = bt` forces `s = bt` and `3 * C = bt * p`, impossible
when `3 ∤ bt` and `p ≠ 3` — so under RE (`3 ∤ beta n`, from
`MasterEq.a1_re_beta_not_dvd`) stripping any prime power strictly changes beta.
For `bt ∈ {1, 5}`, `p ≥ 5`, `f ≥ 1` one moreover gets `k ≥ 1`, i.e.
`beta C ≥ bt + sigma (p^f)`.
-/
namespace Erdos470

/-- Step identity for prime-power sigma sums (ℕ). -/
theorem sigma_prime_pow_succ_nat {p : ℕ} (hp : p.Prime) (f : ℕ) :
    sigma (p ^ (f + 1)) = sigma (p ^ f) + p ^ (f + 1) := by
  rw [sigma_prime_pow_sum hp, sigma_prime_pow_sum hp, Finset.sum_range_succ]

/-- `σ(p^(f+1)) - 1 = p * σ(p^f)` in ℤ, by induction on `f`. -/
theorem sigma_prime_pow_succ_sub_one_int {p : ℕ} (hp : p.Prime) (f : ℕ) :
    (sigma (p ^ (f + 1)) : ℤ) - 1 = (p : ℤ) * (sigma (p ^ f) : ℤ) := by
  induction f with
  | zero =>
    rw [pow_one, sigma_prime p hp]
    simp
  | succ f ih =>
    have hstep1 : (sigma (p ^ (f + 2)) : ℤ)
        = (sigma (p ^ (f + 1)) : ℤ) + (p : ℤ) ^ (f + 2) := by
      have h := sigma_prime_pow_succ_nat hp (f + 1)
      have h' : sigma (p ^ (f + 2)) = sigma (p ^ (f + 1)) + p ^ (f + 2) := h
      exact_mod_cast h'
    have hstep0 : (sigma (p ^ (f + 1)) : ℤ)
        = (sigma (p ^ f) : ℤ) + (p : ℤ) ^ (f + 1) := by
      have h := sigma_prime_pow_succ_nat hp f
      rw [h]
      push_cast
      ring
    have hgoal : (sigma (p ^ (f + 1 + 1)) : ℤ) - 1
        = (p : ℤ) * (sigma (p ^ (f + 1)) : ℤ) := by
      have e1 : f + 1 + 1 = f + 2 := by omega
      rw [e1]
      rw [hstep1, hstep0]
      have hp2 : (p : ℤ) ^ (f + 2) = (p : ℤ) * (p : ℤ) ^ (f + 1) := by ring
      rw [hp2]
      linarith [ih]
    exact hgoal

/-- The strip congruence: for `n = C * p^(f+1)` with `p ∤ C` (coprime),
`(p : ℤ) ∣ 2 * sigma C + beta n`. -/
theorem strip_dvd {C p f : ℕ} (hp : p.Prime) (hcop : Nat.Coprime C (p ^ (f + 1))) :
    (p : ℤ) ∣ 2 * (sigma C : ℤ) + beta (C * p ^ (f + 1)) := by
  have hsig : sigma (C * p ^ (f + 1)) = sigma C * sigma (p ^ (f + 1)) :=
    sigma_mul_of_coprime hcop
  have h1 : (p : ℤ) ∣ (sigma (p ^ (f + 1)) : ℤ) - 1 :=
    dvd_sigma_prime_pow_sub_one hp
  have h2 : (p : ℤ) ∣ ((C * p ^ (f + 1) : ℕ) : ℤ) := by
    have hdvd : p ∣ C * p ^ (f + 1) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega : f + 1 ≠ 0)) C
    exact_mod_cast hdvd
  have hbeta : beta (C * p ^ (f + 1))
      = 3 * ((C * p ^ (f + 1) : ℕ) : ℤ) - 2 * (sigma (C * p ^ (f + 1)) : ℤ) := rfl
  rw [hbeta]
  have hsigZ : (sigma (C * p ^ (f + 1)) : ℤ)
      = (sigma C : ℤ) * (sigma (p ^ (f + 1)) : ℤ) := by exact_mod_cast hsig
  rw [hsigZ]
  have hEq : 2 * (sigma C : ℤ)
      + (3 * ((C * p ^ (f + 1) : ℕ) : ℤ) - 2 * ((sigma C : ℤ) * (sigma (p ^ (f + 1)) : ℤ)))
      = 3 * ((C * p ^ (f + 1) : ℕ) : ℤ) - 2 * (sigma C : ℤ) * ((sigma (p ^ (f + 1)) : ℤ) - 1) := by
    ring
  rw [hEq]
  exact dvd_sub (dvd_mul_of_dvd_right h2 3) (dvd_mul_of_dvd_right h1 _)

/-- **Strip formula.** For `n = C * p^(f+1)`, `p` prime, `Nat.Coprime C (p^(f+1))`,
there exist integers `s k` with
`p * s = 2 * sigma C + beta n`, `s = beta n + k * p^f`, and
`beta C = beta n + k * sigma (p^f)`. -/
theorem strip_formula {C p f : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime C (p ^ (f + 1))) :
    ∃ s k : ℤ, (p : ℤ) * s = 2 * (sigma C : ℤ) + beta (C * p ^ (f + 1))
      ∧ s = beta (C * p ^ (f + 1)) + k * (p : ℤ) ^ f
      ∧ beta C = beta (C * p ^ (f + 1)) + k * (sigma (p ^ f) : ℤ) := by
  obtain ⟨s, hs⟩ := strip_dvd hp hcop
  -- hs : 2 * sigma C + beta n = p * s  (dvd def: ∃ c, b = a * c)
  have hsig : sigma (C * p ^ (f + 1)) = sigma C * sigma (p ^ (f + 1)) :=
    sigma_mul_of_coprime hcop
  have hsigZ : (sigma (C * p ^ (f + 1)) : ℤ)
      = (sigma C : ℤ) * (sigma (p ^ (f + 1)) : ℤ) := by exact_mod_cast hsig
  have hbeta_n : beta (C * p ^ (f + 1))
      = 3 * (C : ℤ) * (p : ℤ) ^ (f + 1) - 2 * (sigma C : ℤ) * (sigma (p ^ (f + 1)) : ℤ) := by
    have h : beta (C * p ^ (f + 1))
        = 3 * ((C * p ^ (f + 1) : ℕ) : ℤ) - 2 * (sigma (C * p ^ (f + 1)) : ℤ) := rfl
    rw [h, hsigZ]
    push_cast
    ring
  have hstep : (sigma (p ^ (f + 1)) : ℤ)
      = (sigma (p ^ f) : ℤ) + (p : ℤ) ^ (f + 1) := by
    have h := sigma_prime_pow_succ_nat hp f
    rw [h]
    push_cast
    ring
  have hid := sigma_prime_pow_succ_sub_one_int hp f
  -- Key identity: s * sigma(p^(f+1)) = 3*C*p^f + bt * sigma(p^f)
  have hkey : s * (sigma (p ^ (f + 1)) : ℤ)
      = 3 * (C : ℤ) * (p : ℤ) ^ f + beta (C * p ^ (f + 1)) * (sigma (p ^ f) : ℤ) := by
    have hps : (p : ℤ) * s = 2 * (sigma C : ℤ) + beta (C * p ^ (f + 1)) := hs.symm
    have hpf : (p : ℤ) ^ (f + 1) = (p : ℤ) * (p : ℤ) ^ f := by ring
    -- multiply hkey goal by p and use hps, hbeta_n, hid
    have hmul : (p : ℤ) * (s * (sigma (p ^ (f + 1)) : ℤ))
        = (p : ℤ) * (3 * (C : ℤ) * (p : ℤ) ^ f
            + beta (C * p ^ (f + 1)) * (sigma (p ^ f) : ℤ)) := by
      linear_combination (sigma (p ^ (f + 1)) : ℤ) * hps + hbeta_n
        + beta (C * p ^ (f + 1)) * hid
    have hpne : (p : ℤ) ≠ 0 := by
      have := hp.pos
      exact_mod_cast (by omega : p ≠ 0)
    exact mul_left_cancel₀ hpne hmul
  -- Congruence: p^f | (s - bt) * sigma(p^f), then cancel coprime sigma(p^f)
  have hdvd_prod : ((p : ℤ) ^ f)
      ∣ (s - beta (C * p ^ (f + 1))) * (sigma (p ^ f) : ℤ) := by
    have hpf_dvd : ((p : ℤ) ^ f) ∣ (p : ℤ) ^ (f + 1) := by
      use (p : ℤ)
      ring
    have hmod : s * (sigma (p ^ (f + 1)) : ℤ)
        ≡ beta (C * p ^ (f + 1)) * (sigma (p ^ f) : ℤ)
        [ZMOD ((p : ℤ) ^ f)] := by
      rw [hkey]
      have h1 : (3 * (C : ℤ) * (p : ℤ) ^ f) ≡ 0 [ZMOD ((p : ℤ) ^ f)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_left _ _
      have h2 := h1.add_right (beta (C * p ^ (f + 1)) * (sigma (p ^ f) : ℤ))
      simpa using h2.symm
    -- s*sigma(p^(f+1)) - bt*sigma(p^f) = (s-bt)*sigma(p^f) + s*p^(f+1)
    have hEq : s * (sigma (p ^ (f + 1)) : ℤ)
        - beta (C * p ^ (f + 1)) * (sigma (p ^ f) : ℤ)
        = (s - beta (C * p ^ (f + 1))) * (sigma (p ^ f) : ℤ)
          + s * (p : ℤ) ^ (f + 1) := by
      rw [hstep]; ring
    have hdvd_diff : ((p : ℤ) ^ f)
        ∣ s * (sigma (p ^ (f + 1)) : ℤ)
          - beta (C * p ^ (f + 1)) * (sigma (p ^ f) : ℤ) :=
      (Int.modEq_iff_dvd).mp hmod.symm
    have hdvd_term : ((p : ℤ) ^ f) ∣ s * (p : ℤ) ^ (f + 1) :=
      dvd_mul_of_dvd_right hpf_dvd s
    have hdvd_prod2 := dvd_sub hdvd_diff hdvd_term
    rw [hEq] at hdvd_prod2
    simpa using hdvd_prod2
  -- sigma(p^f) coprime to p^f
  have hnotdvd : ¬ (p ∣ sigma (p ^ f)) := by
    intro hd
    have hdZ : (p : ℤ) ∣ (sigma (p ^ f) : ℤ) := by exact_mod_cast hd
    have h1 := dvd_sigma_prime_pow_sub_one (p := p) (a := f) hp
    have hdvd1 : (p : ℤ) ∣ 1 := by
      have h := dvd_sub hdZ h1
      simpa using h
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd1
    have hp2 := hp.two_le
    omega
  have hcop_nat : Nat.Coprime (p ^ f) (sigma (p ^ f)) :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnotdvd).pow_left f
  have hcop_int : IsCoprime ((p : ℤ) ^ f) (sigma (p ^ f) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
    simp only [Int.natAbs_pow, Int.natAbs_natCast]
    exact hcop_nat
  have hdvd_s : ((p : ℤ) ^ f) ∣ (s - beta (C * p ^ (f + 1))) :=
    hcop_int.dvd_of_dvd_mul_right hdvd_prod
  obtain ⟨k, hk⟩ := hdvd_s
  -- hk : s - bt = p^f * k
  have hs_eq : s = beta (C * p ^ (f + 1)) + k * (p : ℤ) ^ f := by
    have : s - beta (C * p ^ (f + 1)) = k * (p : ℤ) ^ f := by
      rw [hk]; ring
    linarith
  -- beta C formula, multiplied by p^f then cancel
  have hbetaC_mul : (p : ℤ) ^ f * beta C
      = (p : ℤ) ^ f * (beta (C * p ^ (f + 1)) + k * (sigma (p ^ f) : ℤ)) := by
    have hbetaC : beta C = 3 * (C : ℤ) - 2 * (sigma C : ℤ) := rfl
    have h2σ : 2 * (sigma C : ℤ) = (p : ℤ) * s - beta (C * p ^ (f + 1)) := by
      have hps : (p : ℤ) * s = 2 * (sigma C : ℤ) + beta (C * p ^ (f + 1)) := hs.symm
      linarith
    have hk' : s - beta (C * p ^ (f + 1)) = k * (p : ℤ) ^ f := by linarith [hs_eq]
    linear_combination ((p : ℤ) ^ f) * hbetaC - hkey
      + s * hstep - ((p : ℤ) ^ f) * h2σ + (sigma (p ^ f) : ℤ) * hk'
  have hpne : (p : ℤ) ≠ 0 := by
    have := hp.pos
    exact_mod_cast (by omega : p ≠ 0)
  have hpfne : ((p : ℤ) ^ f) ≠ 0 := pow_ne_zero f hpne
  have hbetaC : beta C = beta (C * p ^ (f + 1)) + k * (sigma (p ^ f) : ℤ) :=
    mul_left_cancel₀ hpfne hbetaC_mul
  exact ⟨s, k, hs.symm, hs_eq, hbetaC⟩

/-- If `beta C = beta n` for a strip `n = C * p^(f+1)`, then `3 * C = beta n * p`
in ℤ. (From `k = 0`, hence `s = beta n`, in the key identity.) -/
theorem strip_eq_imp {C p f : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime C (p ^ (f + 1)))
    (heq : beta C = beta (C * p ^ (f + 1))) :
    3 * (C : ℤ) = beta (C * p ^ (f + 1)) * (p : ℤ) := by
  obtain ⟨s, k, hs, hs_eq, hbetaC⟩ := strip_formula hp hcop
  rw [hbetaC] at heq
  have hσpos : (0 : ℤ) < (sigma (p ^ f) : ℤ) := by
    have hpos : 0 < sigma (p ^ f) :=
      sigma_pos _ (pow_ne_zero f (show p ≠ 0 by have h := hp.pos; omega))
    exact_mod_cast hpos
  have hk0 : k = 0 := by
    have h : k * (sigma (p ^ f) : ℤ) = 0 := by linarith [heq]
    rcases mul_eq_zero.mp h with h1 | h1
    · exact h1
    · linarith [hσpos]
  have hsbt : s = beta (C * p ^ (f + 1)) := by rw [hs_eq, hk0]; simp
  -- key identity via recomputation from hs/hbeta: use strip key relation derived inline
  have hsig : sigma (C * p ^ (f + 1)) = sigma C * sigma (p ^ (f + 1)) :=
    sigma_mul_of_coprime hcop
  have hbeta_n : beta (C * p ^ (f + 1))
      = 3 * (C : ℤ) * (p : ℤ) ^ (f + 1) - 2 * (sigma C : ℤ) * (sigma (p ^ (f + 1)) : ℤ) := by
    have h : beta (C * p ^ (f + 1))
        = 3 * ((C * p ^ (f + 1) : ℕ) : ℤ) - 2 * (sigma (C * p ^ (f + 1)) : ℤ) := rfl
    rw [h]
    have hsigZ : (sigma (C * p ^ (f + 1)) : ℤ)
        = (sigma C : ℤ) * (sigma (p ^ (f + 1)) : ℤ) := by exact_mod_cast hsig
    rw [hsigZ]
    push_cast
    ring
  have hstep : (sigma (p ^ (f + 1)) : ℤ)
      = (sigma (p ^ f) : ℤ) + (p : ℤ) ^ (f + 1) := by
    have h := sigma_prime_pow_succ_nat hp f
    rw [h]
    push_cast
    ring
  have hid := sigma_prime_pow_succ_sub_one_int hp f
  -- s = bt in hs gives 2 sigma C = bt*(p-1); combined with hbeta_n obtain 3C = bt*p after cancelling p^f
  have hkey : s * (sigma (p ^ (f + 1)) : ℤ)
      = 3 * (C : ℤ) * (p : ℤ) ^ f + beta (C * p ^ (f + 1)) * (sigma (p ^ f) : ℤ) := by
    have hps : (p : ℤ) * s = 2 * (sigma C : ℤ) + beta (C * p ^ (f + 1)) := hs
    have hmul : (p : ℤ) * (s * (sigma (p ^ (f + 1)) : ℤ))
        = (p : ℤ) * (3 * (C : ℤ) * (p : ℤ) ^ f
            + beta (C * p ^ (f + 1)) * (sigma (p ^ f) : ℤ)) := by
      linear_combination (sigma (p ^ (f + 1)) : ℤ) * hps + hbeta_n
        + beta (C * p ^ (f + 1)) * hid
    have hpne : (p : ℤ) ≠ 0 := by
      have := hp.pos
      exact_mod_cast (by omega : p ≠ 0)
    exact mul_left_cancel₀ hpne hmul
  rw [hsbt] at hkey
  have h3 : 3 * (C : ℤ) * (p : ℤ) ^ f
      = beta (C * p ^ (f + 1)) * (p : ℤ) ^ (f + 1) := by
    have hσ1 : (sigma (p ^ (f + 1)) : ℤ) - (sigma (p ^ f) : ℤ) = (p : ℤ) ^ (f + 1) := by
      linarith [hstep]
    have h := hkey
    -- bt*sigma(f+1) = 3*C*p^f + bt*sigma(f)
    have hpe : (p : ℤ) ^ (f + 1) = (p : ℤ) ^ f * (p : ℤ) := by ring
    linear_combination -h + beta (C * p ^ (f + 1)) * hσ1
  have hpne : (p : ℤ) ≠ 0 := by
    have := hp.pos
    exact_mod_cast (by omega : p ≠ 0)
  have hpfne : ((p : ℤ) ^ f) ≠ 0 := pow_ne_zero f hpne
  have h3' : (3 * (C : ℤ)) * (p : ℤ) ^ f
      = (beta (C * p ^ (f + 1)) * (p : ℤ)) * (p : ℤ) ^ f := by
    have hpe : (p : ℤ) ^ (f + 1) = (p : ℤ) * (p : ℤ) ^ f := by ring
    calc (3 * (C : ℤ)) * (p : ℤ) ^ f = 3 * (C : ℤ) * (p : ℤ) ^ f := by ring
      _ = beta (C * p ^ (f + 1)) * (p : ℤ) ^ (f + 1) := h3
      _ = (beta (C * p ^ (f + 1)) * (p : ℤ)) * (p : ℤ) ^ f := by rw [hpe]; ring
  exact mul_right_cancel₀ hpfne h3'

/-- **Strip inequality under RE-type hypotheses.** If `3 ∤ beta n` (in ℤ),
`0 < beta n`, `beta n ∈ {1, 5}`, `p ≥ 5` prime, `f ≥ 1`, then for a strip
`n = C * p^(f+1)` one has `beta C ≥ beta n + sigma (p^f)` (in particular
`beta C ≠ beta n`, and the strip constant `k` is `≥ 1`). -/
theorem strip_beta_ge_small {C p f : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hf : 1 ≤ f)
    (hcop : Nat.Coprime C (p ^ (f + 1)))
    (hbt : beta (C * p ^ (f + 1)) = 1 ∨ beta (C * p ^ (f + 1)) = 5) :
    beta (C * p ^ (f + 1)) + (sigma (p ^ f) : ℤ) ≤ beta C := by
  obtain ⟨s, k, hs, hs_eq, hbetaC⟩ := strip_formula hp hcop
  have hbtpos : (0 : ℤ) < beta (C * p ^ (f + 1)) := by
    rcases hbt with h | h <;> rw [h] <;> norm_num
  have hbtle : beta (C * p ^ (f + 1)) ≤ 5 := by
    rcases hbt with h | h <;> rw [h] <;> norm_num
  have hspos : (0 : ℤ) < s := by
    have hσ : (0 : ℤ) ≤ (sigma C : ℤ) := by exact_mod_cast Nat.zero_le _
    have hpposZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    nlinarith [hs, hbtpos, hσ, hpposZ]
  have hpf_ge : (5 : ℤ) ≤ (p : ℤ) ^ f := by
    have h1 : p ≤ p ^ f := Nat.le_self_pow (by omega : f ≠ 0) p
    have h2 : (p : ℤ) ≤ (p : ℤ) ^ f := by exact_mod_cast h1
    have h3 : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    linarith
  have hk_ge : 0 ≤ k := by
    by_contra hlt
    have hk1 : k ≤ -1 := by omega
    have hpf_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ f := by positivity
    have hkle : k * (p : ℤ) ^ f ≤ -1 * (p : ℤ) ^ f :=
      mul_le_mul_of_nonneg_right hk1 hpf_nonneg
    have hsle : s ≤ beta (C * p ^ (f + 1)) - (p : ℤ) ^ f := by
      rw [hs_eq]
      linarith [hkle]
    linarith [hspos, hsle, hbtle, hpf_ge]
  -- k ≠ 0: else beta C = bt, so 3*C = bt*p, forcing 3 | bt (bt=1 or5) or 3 | p
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hbetaCeq : beta C = beta (C * p ^ (f + 1)) := by
      rw [hbetaC, hk0]; simp
    have h3C := strip_eq_imp hp hcop hbetaCeq
    -- 3 ∣ bt * p in ℤ, and bt ∈ {1,5}, p ≥ 5 prime ≠ 3
    have hdvd : (3 : ℤ) ∣ beta (C * p ^ (f + 1)) * (p : ℤ) := by
      rw [← h3C]
      exact dvd_mul_right 3 _
    have hprime3 : Prime (3 : ℤ) := Int.prime_three
    rcases (hprime3.dvd_mul.mp hdvd) with h3bt | h3p
    · rcases hbt with h | h
      · rw [h] at h3bt; norm_num at h3bt
      · rw [h] at h3bt; norm_num at h3bt
    · have h3pnat : 3 ∣ p := by exact_mod_cast h3p
      have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3pnat
      omega
  have hk1 : 1 ≤ k := by omega
  have hσpos : (0 : ℤ) ≤ (sigma (p ^ f) : ℤ) := by exact_mod_cast Nat.zero_le _
  have hge : (sigma (p ^ f) : ℤ) ≤ k * (sigma (p ^ f) : ℤ) := by
    have h := mul_le_mul_of_nonneg_right hk1 hσpos
    simpa using h
  rw [hbetaC]
  linarith [hge]

/-- **e = 1 strip never preserves beta = 1.** For `beta n = 1` and a strip by a
prime power `p^(0+1)` with `p ≠ 3`, `beta C = s ≥ 2` (since `s > 0` and
`beta C ≠ beta n` by `strip_eq_imp`). -/
theorem strip_beta_one_e1_ge_two {C p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hcop : Nat.Coprime C (p ^ 1))
    (hbt : beta (C * p ^ 1) = 1) :
    2 ≤ beta C := by
  obtain ⟨s, k, hs, hs_eq, hbetaC⟩ := strip_formula (f := 0) hp hcop
  have hbt' : beta (C * p ^ (0 + 1)) = 1 := hbt
  have hne : beta C ≠ beta (C * p ^ (0 + 1)) := by
    intro heq
    have h3C := strip_eq_imp hp hcop heq
    rw [hbt'] at h3C
    -- 3*C = 1*p = p in ℤ, so 3 ∣ p in ℕ, hence p = 3
    have h3pZ : (3 : ℤ) ∣ (p : ℤ) := by
      have h : (3 : ℤ) ∣ 3 * (C : ℤ) := dvd_mul_right 3 _
      rw [h3C] at h
      simpa using h
    have h3pnat : 3 ∣ p := by exact_mod_cast h3pZ
    exact hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3pnat).symm)
  have hbetaCs : beta C = s := by
    have e1 : beta C = beta (C * p ^ (0 + 1)) + k := by
      rw [hbetaC]; simp
    have e2 : s = beta (C * p ^ (0 + 1)) + k := by
      rw [hs_eq]; simp
    rw [e1, e2]
  have hspos : (0 : ℤ) < s := by
    have hσ : (0 : ℤ) ≤ (sigma C : ℤ) := by exact_mod_cast Nat.zero_le _
    have hpposZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    nlinarith [hs, hbt', hσ, hpposZ]
  have hsne : s ≠ 1 := by
    intro hs1
    apply hne
    rw [hbetaCs, hs1, hbt']
  omega

end Erdos470
