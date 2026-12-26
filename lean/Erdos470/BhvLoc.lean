import Erdos470.L42Cells
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient

/-!
Wave-6 W6-B scratch: primitive-divisor / Zsigmondy components for q-prime cells.
Imports integrated `Erdos470.L42Cells` (hence Qprime/MasterEq/BetaA1).

Contents (all proved, no sorry):
* `sigma_prime_pow_dvd_linear`: the `σ(p^α) ∣ A·C + B·p` location lemma.
* `sigma_prime_pow_dvd_linear_4477`, `sigma_prime_pow_dvd_linear_a2m4`.
* `sigma_prime_dvd_linear_sub`: exponent-1 form `(p+1) ∣ A·C - B` in ℤ.
* `prime_dvd_sigma_classify`: prime-index classification: a prime
  `R ∣ σ(p^(ℓ-1)) = Φ_ℓ(p)` (`ℓ` prime) with `ℓ ∤ R` satisfies `ℓ ∣ R - 1`.
-/
namespace Erdos470

/-- **Location lemma.** If `σ(p^α) ∣ A·n + B` in ℕ and `n = p^α * C`, then
`σ(p^α) ∣ A·C + B·p`. Proof in ℤ: `σ(p^α) ∣ A·C·p^α + B`; multiply by `p`;
`p^(α+1) ≡ 1 [MOD σ(p^α)]` since `(p-1)·σ(p^α) = p^(α+1) - 1`; subtract. -/
theorem sigma_prime_pow_dvd_linear {A B n p α C : ℕ} (hp : p.Prime)
    (hn : n = p ^ α * C) (hdvd : sigma (p ^ α) ∣ A * n + B) :
    sigma (p ^ α) ∣ A * C + B * p := by
  have hZ : ((sigma (p ^ α) : ℤ)) ∣ (A : ℤ) * (n : ℤ) + (B : ℤ) := by
    exact_mod_cast hdvd
  have hnZ : (n : ℤ) = (p : ℤ) ^ α * (C : ℤ) := by
    rw [hn]; push_cast; ring
  have h1 : (sigma (p ^ α) : ℤ) ∣ (A : ℤ) * (C : ℤ) * (p : ℤ) ^ α + (B : ℤ) := by
    rw [hnZ] at hZ
    convert hZ using 1 <;> ring
  have h2 : (sigma (p ^ α) : ℤ) ∣ (p : ℤ) * ((A : ℤ) * (C : ℤ) * (p : ℤ) ^ α + (B : ℤ)) :=
    Dvd.dvd.mul_left h1 _
  have hgeom := prime_pow_sigma_mul hp α
  have h3 : (sigma (p ^ α) : ℤ) ∣ (p : ℤ) ^ (α + 1) - 1 := by
    rw [← hgeom]
    exact Dvd.intro_left _ rfl
  have h4 : (sigma (p ^ α) : ℤ) ∣ (A : ℤ) * (C : ℤ) * ((p : ℤ) ^ (α + 1) - 1) :=
    Dvd.dvd.mul_left h3 _
  have h5 : (sigma (p ^ α) : ℤ) ∣ (A : ℤ) * (C : ℤ) + (B : ℤ) * (p : ℤ) := by
    have hrw : (p : ℤ) * ((A : ℤ) * (C : ℤ) * (p : ℤ) ^ α + (B : ℤ))
        - (A : ℤ) * (C : ℤ) * ((p : ℤ) ^ (α + 1) - 1)
        = (A : ℤ) * (C : ℤ) + (B : ℤ) * (p : ℤ) := by
      rw [pow_succ]; ring
    rw [← hrw]
    exact Int.dvd_sub h2 h4
  have h5' : (sigma (p ^ α) : ℤ) ∣ ((A * C + B * p : ℕ) : ℤ) := by
    push_cast
    convert h5 using 1 <;> ring
  exact_mod_cast h5'

/-- `σ(p^α) ∣ σ(n)` for a coprime split `n = p^α * C`. -/
theorem sigma_prime_pow_dvd_sigma_of_mul {n p α C : ℕ}
    (hcop : Nat.Coprime (p ^ α) C) (hn : n = p ^ α * C) :
    sigma (p ^ α) ∣ sigma n := by
  rw [hn, sigma_mul_of_coprime hcop]
  exact dvd_mul_right _ _

/-- **(4,7,7) location lemma.** For `16σ(n) = 21n + 7` and a coprime split
`n = p^α * C`, `σ(p^α) ∣ 21·C + 7·p`. -/
theorem sigma_prime_pow_dvd_linear_4477 {n p α C : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime (p ^ α) C) (hn : n = p ^ α * C)
    (hEq : 16 * sigma n = 21 * n + 7) :
    sigma (p ^ α) ∣ 21 * C + 7 * p := by
  have hdvd : sigma (p ^ α) ∣ 21 * n + 7 := by
    have h1 : sigma (p ^ α) ∣ sigma n := sigma_prime_pow_dvd_sigma_of_mul hcop hn
    have h2 : sigma (p ^ α) ∣ 16 * sigma n := dvd_mul_of_dvd_right h1 16
    rwa [hEq] at h2
  exact sigma_prime_pow_dvd_linear hp hn hdvd

/-- **a=2,m=4 location lemma.** For `52σ(n) = 63n + r` and a coprime split
`n = p^α * C`, `σ(p^α) ∣ 63·C + r·p`. -/
theorem sigma_prime_pow_dvd_linear_a2m4 {n p α C r : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime (p ^ α) C) (hn : n = p ^ α * C)
    (hEq : 52 * sigma n = 63 * n + r) :
    sigma (p ^ α) ∣ 63 * C + r * p := by
  have hdvd : sigma (p ^ α) ∣ 63 * n + r := by
    have h1 : sigma (p ^ α) ∣ sigma n := sigma_prime_pow_dvd_sigma_of_mul hcop hn
    have h2 : sigma (p ^ α) ∣ 52 * sigma n := dvd_mul_of_dvd_right h1 52
    rwa [hEq] at h2
  exact sigma_prime_pow_dvd_linear hp hn hdvd

/-- **Exponent-1 location form (ℤ).** If `(p+1) ∣ A·(p·C) + B` in ℤ
(equivalently from the location lemma at `α = 1`), then `(p+1) ∣ A·C - B`. -/
theorem sigma_prime_dvd_linear_sub {A B p C : ℕ} (hp : p.Prime)
    (h : ((p : ℤ) + 1) ∣ (A : ℤ) * (C : ℤ) + (B : ℤ) * (p : ℤ)) :
    ((p : ℤ) + 1) ∣ (A : ℤ) * (C : ℤ) - (B : ℤ) := by
  have h2 : ((p : ℤ) + 1) ∣ (B : ℤ) * ((p : ℤ) + 1) := dvd_mul_left _ _
  have h3 := Int.dvd_sub h h2
  convert h3 using 1
  push_cast
  ring

/-- Exponent-1 (4,7,7) form: `n = p * C`, coprime, `16σ(n) = 21n+7` gives
`(p+1) ∣ 21·C + 7·p` in ℕ, hence `(p+1) ∣ 21·C - 7` in ℤ via the lemma above
after casting (statement kept in ℤ form through `Int` dvd of the ℕ dvd). -/
theorem sigma_prime_dvd_linear_sub_4477 {n p C : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p C) (hn : n = p * C)
    (hEq : 16 * sigma n = 21 * n + 7) :
    ((p : ℤ) + 1) ∣ 21 * (C : ℤ) - 7 := by
  have hnat : sigma (p ^ 1) ∣ 21 * C + 7 * p := by
    have hn' : n = p ^ 1 * C := by rw [hn]; simp
    have hcop' : Nat.Coprime (p ^ 1) C := by simpa using hcop
    exact sigma_prime_pow_dvd_linear_4477 hp hcop' hn' hEq
  have hsig : sigma (p ^ 1) = p + 1 := by
    rw [pow_one]; exact sigma_prime p hp
  rw [hsig] at hnat
  have hZ : ((p : ℤ) + 1) ∣ 21 * (C : ℤ) + 7 * (p : ℤ) := by
    have := hnat
    exact_mod_cast this
  exact sigma_prime_dvd_linear_sub hp hZ

/-- **Prime-index classification (elementary Zsigmondy step).**
Let `ℓ` be prime, `p` prime, and `R` a prime divisor of
`Φ_ℓ(p) = σ(p^(ℓ-1))` with `ℓ ∤ R`. Then `ℓ ∣ R - 1`
(the order of `p` modulo `R` is exactly `ℓ`). -/
theorem prime_dvd_sigma_classify {p ℓ R : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hR : R.Prime) (hdvd : R ∣ sigma (p ^ (ℓ - 1))) (hRℓ : ¬ ℓ ∣ R) :
    ℓ ∣ R - 1 := by
  have hℓ1 : ℓ - 1 + 1 = ℓ := by
    have := hℓ.pos; omega
  have hRpos : 0 < R := hR.pos
  haveI : NeZero R := ⟨by omega⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  -- `R ∤ p`: otherwise `R = p` and `p ∣ σ(p^(ℓ-1))`, contradicting `σ ≡ 1 [MOD p]`.
  have hRp : ¬ R ∣ p := by
    intro h
    have hRp' : R = p := (Nat.prime_dvd_prime_iff_eq hR hp).mp h
    have h1 : (p : ℤ) ∣ (sigma (p ^ (ℓ - 1)) : ℤ) := by
      have hpsig : p ∣ sigma (p ^ (ℓ - 1)) := hRp' ▸ hdvd
      exact_mod_cast hpsig
    have h2 := dvd_sigma_prime_pow_sub_one (p := p) (a := ℓ - 1) hp
    have h3 : (p : ℤ) ∣ (1 : ℤ) := by
      have := Int.dvd_sub h1 h2
      simpa using this
    have h4 : (p : ℤ) ∣ 1 := h3
    have : p ∣ 1 := by exact_mod_cast h4
    have hple := Nat.le_of_dvd (by norm_num) this
    have hp2 := hp.two_le
    omega
  have hcop : Nat.Coprime p R := by
    rw [Nat.coprime_primes hp hR]
    intro h
    exact hRp (h ▸ dvd_refl p)
  -- cast the geometric identity to `ZMod R`
  have hgeomZ : ((p : ℤ) - 1) * (sigma (p ^ (ℓ - 1)) : ℤ) = (p : ℤ) ^ ℓ - 1 := by
    have h := prime_pow_sigma_mul hp (ℓ - 1)
    rwa [hℓ1] at h
  have hPhi0 : (sigma (p ^ (ℓ - 1)) : ZMod R) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hpow : (p : ZMod R) ^ ℓ = 1 := by
    have hcast := congrArg (fun x : ℤ => (x : ZMod R)) hgeomZ
    push_cast at hcast
    rw [hPhi0] at hcast
    simp only [mul_zero] at hcast
    exact eq_of_sub_eq_zero hcast.symm
  -- `p ≠ 1` in `ZMod R`: else `Φ_ℓ(p) ≡ ℓ [MOD R]`, so `R ∣ ℓ`, forcing `R = ℓ`.
  have hp1 : (p : ZMod R) ≠ 1 := by
    intro h1
    have hsum : sigma (p ^ (ℓ - 1)) = ∑ i ∈ Finset.range ℓ, p ^ i := by
      rw [sigma_prime_pow_sum hp, hℓ1]
    have hPhiℓ : (sigma (p ^ (ℓ - 1)) : ZMod R) = (ℓ : ZMod R) := by
      rw [hsum]
      push_cast
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod R)) (fun i _ => by rw [h1]; simp)]
      simp
    rw [hPhi0] at hPhiℓ
    have hRℓdvd : R ∣ ℓ := by
      have hℓ0 : ((ℓ : ℕ) : ZMod R) = 0 := by rw [← hPhiℓ]
      rwa [ZMod.natCast_eq_zero_iff] at hℓ0
    have hRℓeq : R = ℓ := (Nat.prime_dvd_prime_iff_eq hR hℓ).mp hRℓdvd
    exact hRℓ (hRℓeq ▸ dvd_refl ℓ)
  -- order argument in the unit group
  set u : (ZMod R)ˣ := ZMod.unitOfCoprime p hcop with hu
  have huval : (u : ZMod R) = (p : ZMod R) := ZMod.coe_unitOfCoprime p hcop
  have huℓ : u ^ ℓ = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    rw [huval]
    exact hpow
  have hu1 : u ≠ 1 := by
    intro h
    apply hp1
    rw [← huval, h]
    simp
  have hord : orderOf u = ℓ := orderOf_eq_prime huℓ hu1
  have hdvdcard : orderOf u ∣ Fintype.card (ZMod R)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hR] at hdvdcard
  exact hdvdcard

/-- **Prime-index cyclotomic divisor.** If prime `ℓ ∣ α + 1`, then
`Φ_ℓ(p) = σ(p^(ℓ-1)) ∣ σ(p^α)` (in ℕ, via ℤ cancellation of `p - 1`). -/
theorem sigma_prime_pow_prime_dvd_sigma {p α ℓ : ℕ} (hp : p.Prime)
    (hdvd : ℓ ∣ α + 1) (hℓ : 1 ≤ ℓ) :
    sigma (p ^ (ℓ - 1)) ∣ sigma (p ^ α) := by
  obtain ⟨k, hk⟩ := hdvd
  have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
  have hgα := prime_pow_sigma_mul hp α
  have hgℓ := prime_pow_sigma_mul hp (ℓ - 1)
  rw [hℓ1] at hgℓ
  have hT : (p : ℤ) ^ (α + 1) - 1
      = ((p : ℤ) ^ ℓ - 1) * ∑ i ∈ Finset.range k, ((p : ℤ) ^ ℓ) ^ i := by
    have h2 : ((p : ℤ) ^ ℓ) ^ k = (p : ℤ) ^ (α + 1) := by
      rw [← pow_mul, ← hk]
    have hgeom := geom_sum_mul ((p : ℤ) ^ ℓ) k
    rw [h2] at hgeom
    linear_combination -hgeom
  have heq : (sigma (p ^ α) : ℤ)
      = (sigma (p ^ (ℓ - 1)) : ℤ) * ∑ i ∈ Finset.range k, ((p : ℤ) ^ ℓ) ^ i := by
    have hp1 : ((p : ℤ) - 1) ≠ 0 := by
      have h2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      omega
    have hmul : ((p : ℤ) - 1) * (sigma (p ^ α) : ℤ)
        = ((p : ℤ) - 1) * ((sigma (p ^ (ℓ - 1)) : ℤ)
          * ∑ i ∈ Finset.range k, ((p : ℤ) ^ ℓ) ^ i) := by
      rw [hgα, hT, ← hgℓ]; ring
    exact mul_left_cancel₀ hp1 hmul
  have heqN : sigma (p ^ α)
      = sigma (p ^ (ℓ - 1)) * ∑ i ∈ Finset.range k, (p ^ ℓ) ^ i := by
    have hcast : ((sigma (p ^ α) : ℤ))
        = (((sigma (p ^ (ℓ - 1)) * ∑ i ∈ Finset.range k, (p ^ ℓ) ^ i : ℕ)) : ℤ) := by
      push_cast
      exact heq
    exact_mod_cast hcast
  rw [heqN]
  exact dvd_mul_right _ _

/-- Combined interface: a prime `R ∣ Φ_ℓ(p)` with `ℓ ∤ R` (ℓ prime, `ℓ ∣ α+1`)
divides `σ(p^α)` and satisfies `ℓ ∣ R - 1`. -/
theorem prime_dvd_sigma_prime_pow_of_prime_dvd {p α ℓ R : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hdvd : ℓ ∣ α + 1) (hR : R.Prime)
    (hRdvd : R ∣ sigma (p ^ (ℓ - 1))) (hRℓ : ¬ ℓ ∣ R) :
    R ∣ sigma (p ^ α) ∧ ℓ ∣ R - 1 := by
  refine ⟨dvd_trans hRdvd (sigma_prime_pow_prime_dvd_sigma hp hdvd hℓ.pos), ?_⟩
  exact prime_dvd_sigma_classify hp hℓ hR hRdvd hRℓ

end Erdos470
