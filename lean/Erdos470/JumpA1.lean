import Erdos470.RmidResid
import Erdos470.Sigma
import Mathlib.Tactic

/-!
# Wave-5 #04: (R2) direct-top criterion + A1 necessary condition;
# (R3) direct canonical at `R`, block σ(A)·Ψ′ bound, and a conditional
# counterexample showing canonical JUMP (wave-4 (R3*)) cannot be proved
# from admissibility + σ(A)=2A-1 alone.

Components:
* `Psi_self_eq_sigma`: `Psi M (M+1) = sigma M`.
* `slack_Mq_M_nonneg_of_bound`: (R2) the `e=M` instance needed for
  `(★_{Mq})` at `D=M` follows from `d(M)-24 ≤ q·Ψ'_M(⌊M/q⌋)` — note the
  argument is `M/q`, not `M/(bq)` as in the stronger wave-4 top JUMP.
* `Psi_ge_sigma_mul_Psi_div`: `σ(A)·Ψ'_R(⌊x/A⌋) ≤ Ψ'_{AR}(x)` (coprime).
* `rmid_canonical_direct`: (R3) corrected target — (Rmid) at `e=R`
  (not JUMP at `(M/p,R)`) from `σ(A)(cap(R)+q) ≥ R-24` + `A ≤ R/q`.
* `prime_dvd_g_ge`: §2.2 necessary condition `pmin(g) ≥ b` (Lean).
* `canonical_jump_fails_of_almost_perfect_boundary`: conditional
  family `ℓ=4A-3, q=4A-1, R=ℓ²`, `σ(A)=2A-1`: admissible, canonical
  JUMP fails, but the direct bound `σ(A)(cap+q) ≥ R-24` holds.
-/

namespace Erdos470

/-- `Ψ'_M(M) = σ(M)`. -/
theorem Psi_self_eq_sigma {M : ℕ} (hM : M ≠ 0) : Psi M (M + 1) = sigma M := by
  have hpos : 0 < M := Nat.pos_of_ne_zero hM
  rw [Psi_eq_sum_filter M M]
  have hfilter : M.divisors.filter (fun d => d ≤ M) = M.divisors :=
    Finset.filter_true_of_mem fun d hd =>
      Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hd)
  rw [hfilter]
  rfl

/-- **(R2) Direct-top criterion**: `slack_{Mq}(M) ≥ 0` (the instance needed
for `(★_{Mq})` at `D=M`) follows from `d(M) - 24 ≤ q·Ψ'_M(⌊M/q⌋)`.
This is strictly weaker than wave-4's top JUMP
`q·Ψ'_M(⌊M/(bq)⌋) ≥ d(M)-24` (which is not needed for (Rmid), whose
range is `e < M`). -/
theorem slack_Mq_M_nonneg_of_bound {M q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0)
    (hbound : (2 * (M : ℤ) - (sigma M : ℤ)) - 24
      ≤ (q : ℤ) * (Psi M (M / q + 1) : ℤ)) :
    0 ≤ slack (M * q) M := by
  rw [slack_mul_prime hq hqM hM M]
  have hself : (Psi M (M + 1) : ℤ) = (sigma M : ℤ) := by
    exact_mod_cast Psi_self_eq_sigma hM
  unfold slack
  rw [hself]
  linarith

/-- **Block σ(A)·Ψ′ bound**: for coprime `A,R`,
`σ(A)·Ψ'_R(⌊x/A⌋) ≤ Ψ'_{AR}(x)` (divisors `a·ρ`, `a∣A`, `ρ∣R`, `ρ≤x/A`). -/
theorem Psi_ge_sigma_mul_Psi_div {A R x : ℕ} (hcop : Nat.Coprime A R)
    (hR : R ≠ 0) (hA0 : A ≠ 0) :
    sigma A * Psi R (x / A + 1) ≤ Psi (A * R) (x + 1) := by
  have hM : A * R ≠ 0 := mul_ne_zero hA0 hR
  have hApos : 0 < A := Nat.pos_of_ne_zero hA0
  set S := (A.divisors ×ˢ (R.divisors.filter (fun d => d ≤ x / A))).image
    (fun p => p.1 * p.2) with hS
  have hsum : S.sum id = sigma A * Psi R (x / A + 1) := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
        ↑(A.divisors ×ˢ (R.divisors.filter (fun d => d ≤ x / A))) := by
      intro u hu v hv huv
      obtain ⟨a, ρ⟩ := u
      obtain ⟨a', ρ'⟩ := v
      simp only [Finset.coe_product, Finset.mem_product, Set.mem_prod,
        Finset.mem_coe] at hu hv
      dsimp only at huv
      obtain ⟨haA, hρ⟩ := hu
      obtain ⟨ha'A, hρ'⟩ := hv
      have haAdvd : a ∣ A := (Nat.mem_divisors.mp haA).1
      have ha'Advd : a' ∣ A := (Nat.mem_divisors.mp ha'A).1
      have hρRdvd : ρ ∣ R := (Nat.mem_divisors.mp (Finset.mem_filter.mp hρ).1).1
      have hρ'Rdvd : ρ' ∣ R := (Nat.mem_divisors.mp (Finset.mem_filter.mp hρ').1).1
      have hapos : 0 < a := Nat.pos_of_dvd_of_pos haAdvd hApos
      have hcop_a_ρ' : Nat.Coprime a ρ' :=
        (hcop.coprime_dvd_left haAdvd).coprime_dvd_right hρ'Rdvd
      have hcop_a'_ρ : Nat.Coprime a' ρ :=
        (hcop.coprime_dvd_left ha'Advd).coprime_dvd_right hρRdvd
      have haa' : a ∣ a' := hcop_a_ρ'.dvd_of_dvd_mul_right (huv ▸ dvd_mul_right a ρ)
      have ha'a : a' ∣ a := hcop_a'_ρ.dvd_of_dvd_mul_right (huv.symm ▸ dvd_mul_right a' ρ')
      have haa : a = a' := Nat.dvd_antisymm haa' ha'a
      have hρρ' : ρ = ρ' := Nat.mul_left_cancel hapos (haa ▸ huv)
      exact Prod.ext haa hρρ'
    rw [hS, Finset.sum_image hinj, Finset.sum_product]
    dsimp only
    simp only [id_eq]
    have hprod : (∑ a ∈ A.divisors, a)
          * (∑ ρ ∈ R.divisors.filter (fun d => d ≤ x / A), ρ)
        = ∑ a ∈ A.divisors, ∑ ρ ∈ R.divisors.filter (fun d => d ≤ x / A), a * ρ :=
      Finset.sum_mul_sum _ _ _ _
    rw [← hprod]
    congr 1
    exact (Psi_eq_sum_filter R (x / A)).symm
  have hsub : S ⊆ (A * R).divisors := by
    rintro y hy
    rw [hS, Finset.mem_image] at hy
    obtain ⟨⟨a, ρ⟩, hmem, rfl⟩ := hy
    rw [Finset.mem_product] at hmem
    obtain ⟨haA, hρ⟩ := hmem
    rw [Nat.mem_divisors]
    exact ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors haA)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hρ).1), hM⟩
  have hlt : ∀ y ∈ S, y < x + 1 := by
    intro y hy
    rw [hS, Finset.mem_image] at hy
    obtain ⟨⟨a, ρ⟩, hmem, rfl⟩ := hy
    rw [Finset.mem_product] at hmem
    obtain ⟨haA, hρ⟩ := hmem
    have haAdvd : a ∣ A := Nat.dvd_of_mem_divisors haA
    have hapos : 0 < A := hApos
    have hale : a ≤ A := Nat.le_of_dvd hapos haAdvd
    have hρle : ρ ≤ x / A := (Finset.mem_filter.mp hρ).2
    have hAR : A * ρ ≤ x := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hApos).mp hρle
    have hle2 : a * ρ ≤ A * ρ := Nat.mul_le_mul_right ρ hale
    show a * ρ < x + 1
    omega
  have h := Psi_ge_sum hsub hlt
  rw [hsum] at h
  exact h

/-- **(R3) Direct canonical (Rmid) at `e=R`**: under the canonical-block
hypotheses, `(Rmid)` at `R` follows from
`σ(A)·(cap(R)+q) ≥ R-24` together with `A ≤ R/q` (so
`Ψ'_M(⌊R/q⌋) ≥ σ(A)`). This is the correct target: the canonical-pair
JUMP `Ψ'_{Mq}(M/p) ≥ R-24` is stronger than needed and can fail
(see `canonical_jump_fails_of_almost_perfect_boundary`). -/
theorem rmid_canonical_direct {M A R p q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMA : M = A * R) (hcop : Nat.Coprime A R) (hM : M ≠ 0) (hA0 : A ≠ 0)
    (hR0 : R ≠ 0) (hp : p.Prime) (hpR : p ∣ R) (hAp : A < p)
    (hsmall : ∀ e : ℕ, e ∣ M → e < p → e ∣ A) (hARq : A ≤ R / q)
    (hbound : (R : ℤ) - 24
      ≤ (sigma A : ℤ) * (((sigma R : ℤ) - (R : ℤ)) + (q : ℤ))) :
    0 ≤ slack M R + (q : ℤ) * (Psi M (R / q + 1) : ℤ) := by
  have hcons : ConsecutiveDivisors M (M / p) R :=
    consecutive_canonical_block hMA hM (Nat.pos_of_ne_zero hA0) hp hpR hAp hsmall
  have hPsiR : Psi M (R + 1) = sigma A * (sigma R - R) + R := by
    rw [Psi_succ_of_consecutive hcons,
      Psi_canonical_eq hMA hcop hM hA0 hR0 hp hpR hAp hsmall]
  have hAM : A ∣ M := hMA ▸ dvd_mul_right A R
  have hPsi_ge : sigma A ≤ Psi M (R / q + 1) := by
    have h1 : sigma A ≤ Psi M (A + 1) := sigma_le_Psi_of_dvd hM hAM
    have h2 : Psi M (A + 1) ≤ Psi M (R / q + 1) := Psi_mono_succ hARq
    exact le_trans h1 h2
  have hge : R ≤ sigma R := sigma_ge_self R
  have hPsiRZ : (Psi M (R + 1) : ℤ)
      = (sigma A : ℤ) * ((sigma R : ℤ) - (R : ℤ)) + (R : ℤ) := by
    rw [hPsiR]; push_cast [Nat.cast_sub hge]; ring
  have hPsi_geZ : (sigma A : ℤ) ≤ (Psi M (R / q + 1) : ℤ) := by
    exact_mod_cast hPsi_ge
  have hqnn : (0 : ℤ) ≤ (q : ℤ) := by positivity
  unfold slack
  rw [hPsiRZ]
  have hmul : (q : ℤ) * (sigma A : ℤ) ≤ (q : ℤ) * (Psi M (R / q + 1) : ℤ) :=
    mul_le_mul_of_nonneg_left hPsi_geZ hqnn
  have hbound' : (R : ℤ) - 24
      ≤ (sigma A : ℤ) * ((sigma R : ℤ) - (R : ℤ)) + (q : ℤ) * (sigma A : ℤ) := by
    have : (sigma A : ℤ) * (((sigma R : ℤ) - (R : ℤ)) + (q : ℤ))
        = (sigma A : ℤ) * ((sigma R : ℤ) - (R : ℤ)) + (q : ℤ) * (sigma A : ℤ) := by ring
    rw [this] at hbound; exact hbound
  linarith

/-- **§2.2 necessary condition (Lean)**: in a consecutive A1 pair
`(g, g·b)`, every prime divisor `s₀` of `g` satisfies `s₀ ≥ b`
(otherwise `g·b/s₀` is an intermediate divisor). -/
theorem prime_dvd_g_ge {M g b s₀ : ℕ} (hM : M ≠ 0) (hgpos : 0 < g)
    (hcons : ConsecutiveDivisors M g (g * b)) (hs₀ : s₀.Prime) (hs₀g : s₀ ∣ g) :
    b ≤ s₀ := by
  obtain ⟨hgmem, hgbmem, hlt, hbetween⟩ := hcons
  by_contra hgt
  push Not at hgt
  obtain ⟨v, hv⟩ := hs₀g
  have hvpos : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hv; omega
    · exact h
  have hgbM : g * b ∣ M := (Nat.mem_divisors.mp hgbmem).1
  obtain ⟨u, hu⟩ := hgbM
  set t := v * b with htdef
  have htM : t ∣ M := ⟨s₀ * u, by rw [htdef, hu, hv]; ring⟩
  have htmem : t ∈ M.divisors := Nat.mem_divisors.mpr ⟨htM, hM⟩
  have hbpos : 0 < b := by have := hs₀.two_le; omega
  have hgt1 : g < t := by
    rw [htdef, hv]
    have h1 : v * s₀ < v * b := Nat.mul_lt_mul_of_pos_left hgt hvpos
    have e : s₀ * v = v * s₀ := by ring
    omega
  have hgt2 : t < g * b := by
    rw [htdef, hv]
    have hpos : 0 < v * b := Nat.mul_pos hvpos hbpos
    have h1 : 1 * (v * b) < s₀ * (v * b) :=
      Nat.mul_lt_mul_of_pos_right hs₀.one_lt hpos
    have e2 : s₀ * (v * b) = (s₀ * v) * b := by ring
    omega
  exact hbetween t htmem ⟨hgt1, hgt2⟩

/-- **Conditional counterexample to canonical JUMP (wave-4 (R3*))**:
for `A` odd almost-perfect (`σ(A)=2A-1`), `ℓ=4A-3` prime,
`q=4A-1` prime, `R=ℓ²`, `M=A·R`: the pair is admissible
(`q·d(M) < σ(M)`), the canonical JUMP bound fails
(`σ(A)cap(R) + qΨ'_M(⌊M/(ℓq)⌋) < R-24`), yet the direct bound
`σ(A)(cap(R)+q) ≥ R-24` holds. Hence (R3*) in JUMP form is false
under admissibility + `d(A)=1` alone; the direct-at-`R` form
(`rmid_canonical_direct`) is the correct residual. -/
theorem canonical_jump_fails_of_almost_perfect_boundary {A ℓ q : ℕ}
    (hA : 5 ≤ A) (hσA : sigma A = 2 * A - 1)
    (hℓp : ℓ.Prime) (hℓ : ℓ = 4 * A - 3) (hqp : q.Prime) (hq : q = 4 * A - 1)
    (hcop : Nat.Coprime A ℓ) :
    (q : ℤ) * (2 * ((A * ℓ ^ 2 : ℕ) : ℤ) - (sigma (A * ℓ ^ 2) : ℤ))
        < (sigma (A * ℓ ^ 2) : ℤ)
    ∧ (sigma A : ℤ) * ((sigma (ℓ ^ 2) : ℤ) - ((ℓ ^ 2 : ℕ) : ℤ))
        + (q : ℤ) * (Psi (A * ℓ ^ 2) ((A * ℓ ^ 2) / ℓ / q + 1) : ℤ)
        < ((ℓ ^ 2 : ℕ) : ℤ) - 24
    ∧ (((ℓ ^ 2 : ℕ) : ℤ) - 24
        ≤ (sigma A : ℤ) * (((sigma (ℓ ^ 2) : ℤ) - ((ℓ ^ 2 : ℕ) : ℤ)) + (q : ℤ))) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
  have eℓ : ℓ = 17 + 4 * a := by omega
  have eq : q = 19 + 4 * a := by omega
  subst eℓ; subst eq
  have hσA' : sigma (5 + a) = 2 * a + 9 := by omega
  have hℓpos : 0 < 17 + 4 * a := by omega
  have hApos : 0 < 5 + a := by omega
  have hMpos : 0 < (5 + a) * (17 + 4 * a) ^ 2 := by positivity
  have hcopAR : Nat.Coprime (5 + a) ((17 + 4 * a) ^ 2) :=
    Nat.Coprime.pow_right 2 hcop
  have hsigmaR : sigma ((17 + 4 * a) ^ 2) = (17 + 4 * a) ^ 2 + (17 + 4 * a) + 1 := by
    rw [sigma_prime_pow_sum hℓp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
    ring
  have hsigmaMnat : sigma ((5 + a) * (17 + 4 * a) ^ 2)
      = sigma (5 + a) * sigma ((17 + 4 * a) ^ 2) :=
    sigma_mul_of_coprime hcopAR
  -- cast forms in ℤ, with `↑a` the only variable
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := by positivity
  have hσAz : (sigma (5 + a) : ℤ) = 2 * (a : ℤ) + 9 := by
    rw [hσA']; push_cast; ring
  have hσRz : (sigma ((17 + 4 * a) ^ 2) : ℤ)
      = (17 + 4 * (a : ℤ)) ^ 2 + (17 + 4 * (a : ℤ)) + 1 := by
    rw [hsigmaR]; push_cast; ring
  have hMz : (((5 + a) * (17 + 4 * a) ^ 2 : ℕ) : ℤ)
      = (5 + (a : ℤ)) * (17 + 4 * (a : ℤ)) ^ 2 := by push_cast; ring
  have hσMz : (sigma ((5 + a) * (17 + 4 * a) ^ 2) : ℤ)
      = (2 * (a : ℤ) + 9) * ((17 + 4 * (a : ℤ)) ^ 2 + (17 + 4 * (a : ℤ)) + 1) := by
    rw [hsigmaMnat]; push_cast; rw [hσAz, hσRz]
  have hqz : ((19 + 4 * a : ℕ) : ℤ) = 19 + 4 * (a : ℤ) := by push_cast; ring
  have hℓ2z : (((17 + 4 * a) ^ 2 : ℕ) : ℤ) = (17 + 4 * (a : ℤ)) ^ 2 := by
    push_cast; ring
  -- (a) admissibility: σ(M) - q·d(M) = 16a² + 150a + 350 > 0
  have hadm : (19 + 4 * (a : ℤ))
        * (2 * ((5 + (a : ℤ)) * (17 + 4 * (a : ℤ)) ^ 2)
          - (2 * (a : ℤ) + 9) * ((17 + 4 * (a : ℤ)) ^ 2 + (17 + 4 * (a : ℤ)) + 1))
      < (2 * (a : ℤ) + 9) * ((17 + 4 * (a : ℤ)) ^ 2 + (17 + 4 * (a : ℤ)) + 1) := by
    have hid : (2 * (a : ℤ) + 9)
          * ((17 + 4 * (a : ℤ)) ^ 2 + (17 + 4 * (a : ℤ)) + 1)
        - (19 + 4 * (a : ℤ))
          * (2 * ((5 + (a : ℤ)) * (17 + 4 * (a : ℤ)) ^ 2)
            - (2 * (a : ℤ) + 9)
              * ((17 + 4 * (a : ℤ)) ^ 2 + (17 + 4 * (a : ℤ)) + 1))
        = 16 * (a : ℤ) ^ 2 + 150 * (a : ℤ) + 350 := by ring
    nlinarith [sq_nonneg (a : ℤ)]
  -- hsmall for the canonical identity
  have hsmall : ∀ e : ℕ, e ∣ (5 + a) * (17 + 4 * a) ^ 2 → e < 17 + 4 * a
      → e ∣ (5 + a) := by
    intro e heM heℓ
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos heM hMpos
    have hndvd : ¬ (17 + 4 * a) ∣ e := by
      intro hd
      have := Nat.le_of_dvd hepos hd
      omega
    have hcop1 : Nat.Coprime (17 + 4 * a) e := coprime_of_prime_not_dvd hℓp hndvd
    have hcop2 : Nat.Coprime e ((17 + 4 * a) ^ 2) := (hcop1.pow_left 2).symm
    exact hcop2.dvd_of_dvd_mul_right heM
  have hMℓ : ((5 + a) * (17 + 4 * a) ^ 2) / (17 + 4 * a) = (5 + a) * (17 + 4 * a) := by
    have h1 : (5 + a) * (17 + 4 * a) ^ 2 = (17 + 4 * a) * ((5 + a) * (17 + 4 * a)) := by ring
    rw [h1]; exact Nat.mul_div_cancel_left _ hℓpos
  have hdiv : ((5 + a) * (17 + 4 * a)) / (19 + 4 * a) = 4 + a := by
    have h1 : (4 + a) * (19 + 4 * a) ≤ (5 + a) * (17 + 4 * a) := by
      have hid : (5 + a) * (17 + 4 * a) = (4 + a) * (19 + 4 * a) + (2 * a + 9) := by ring
      omega
    have h2 : (5 + a) * (17 + 4 * a) < ((4 + a) + 1) * (19 + 4 * a) := by
      have hid : ((4 + a) + 1) * (19 + 4 * a)
          = (5 + a) * (17 + 4 * a) + (10 + 2 * a) := by ring
      omega
    exact Nat.div_eq_of_lt_le h1 h2
  have hPsiEq : Psi ((5 + a) * (17 + 4 * a) ^ 2) (4 + a + 1) = Psi (5 + a) (4 + a + 1) := by
    rw [Psi_eq_sum_filter, Psi_eq_sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨heM, -⟩, hele⟩
      exact ⟨⟨hsmall e heM (by omega), by omega⟩, hele⟩
    · rintro ⟨⟨heA, -⟩, hele⟩
      exact ⟨⟨dvd_trans heA (dvd_mul_right (5 + a) _), by omega⟩, hele⟩
  have hPsiA : Psi (5 + a) (4 + a + 1) = 4 + a := by
    rw [show 4 + a + 1 = 5 + a from by omega]
    have h1 := Psi_self_eq_sigma (M := 5 + a) (by omega)
    have h2 := Psi_succ_dvd_wave2 (Nat.dvd_refl (5 + a)) (by omega)
    rw [hσA'] at h1
    omega
  have hPsiM : Psi ((5 + a) * (17 + 4 * a) ^ 2)
      (((5 + a) * (17 + 4 * a) ^ 2) / (17 + 4 * a) / (19 + 4 * a) + 1) = 4 + a := by
    rw [hMℓ, hdiv, hPsiEq, hPsiA]
  -- (b) canonical JUMP fails: Ψ'(M/ℓ) + q·Ψ'(⌊M/(ℓq)⌋) < R - 24
  have hjump : (2 * (a : ℤ) + 9) * ((17 + 4 * (a : ℤ)) + 1)
        + (19 + 4 * (a : ℤ)) * (4 + (a : ℤ))
      < (17 + 4 * (a : ℤ)) ^ 2 - 24 := by
    have hid : (17 + 4 * (a : ℤ)) ^ 2 - 24
        - ((2 * (a : ℤ) + 9) * ((17 + 4 * (a : ℤ)) + 1)
          + (19 + 4 * (a : ℤ)) * (4 + (a : ℤ)))
        = 4 * (a : ℤ) ^ 2 + 29 * (a : ℤ) + 27 := by ring
    nlinarith [sq_nonneg (a : ℤ)]
  -- (c) direct bound holds: σ(A)(cap+q) ≥ R-24, margin 2a+28
  have hdirect : (17 + 4 * (a : ℤ)) ^ 2 - 24
      ≤ (2 * (a : ℤ) + 9) * (((17 + 4 * (a : ℤ)) + 1) + (19 + 4 * (a : ℤ))) := by
    have hid : (2 * (a : ℤ) + 9) * (((17 + 4 * (a : ℤ)) + 1) + (19 + 4 * (a : ℤ)))
        - ((17 + 4 * (a : ℤ)) ^ 2 - 24) = 10 * (a : ℤ) + 68 := by ring
    linarith [sq_nonneg (a : ℤ)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hqz, hMz, hσMz]; exact hadm
  · have hcast2 : ((Psi ((5 + a) * (17 + 4 * a) ^ 2)
        (((5 + a) * (17 + 4 * a) ^ 2) / (17 + 4 * a) / (19 + 4 * a) + 1) : ℕ) : ℤ)
        = 4 + (a : ℤ) := by rw [hPsiM]; push_cast; ring
    have hcast3 : (sigma ((17 + 4 * a) ^ 2) : ℤ) - (((17 + 4 * a) ^ 2 : ℕ) : ℤ)
        = (17 + 4 * (a : ℤ)) + 1 := by rw [hσRz, hℓ2z]; ring
    rw [hσAz, hcast3, hqz, hcast2, hℓ2z]
    exact hjump
  · have hcast3 : (sigma ((17 + 4 * a) ^ 2) : ℤ) - (((17 + 4 * a) ^ 2 : ℕ) : ℤ)
        = (17 + 4 * (a : ℤ)) + 1 := by rw [hσRz, hℓ2z]; ring
    rw [hσAz, hqz, hcast3, hℓ2z]
    exact hdirect

end Erdos470
