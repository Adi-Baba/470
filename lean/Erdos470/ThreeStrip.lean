import Erdos470.TwoPrime

/-!
Wave-11 W11-E scratch: three-prime strip components for the (4,7,7) equation
`16σ(n) = 21n + 7`, extending `Erdos470.TwoPrime` (squarefree two-prime tail)
to arbitrary tail exponents, plus the mod-`s` strip bound for every prime
divisor (in particular each of the three largest prime powers).

Contents (all proved, no sorry):
* `sigma_prime_pow_modEq_one`: `σ(s^d) ≡ 1 [MOD s]`.
* `a4477_mod_strip`: for a coprime split `n = C * s^d`, `16σ(C) ≡ 7 [MOD s]`,
  hence `s ∣ 16σ(C) - 7` and `s ≤ 16σ(C) - 7` (`a4477_prime_le_strip`).
  Applied with `C = n / s^d` for each of the three largest prime powers
  `t^b, u^c, v^e` this bounds each tail prime by `16σ(rest) - 7`.
* `sigma_prime_pow_eq_add`: `σ(s^d) = s^d + σ(s^(d-1))` for `d ≥ 1`.
* `a4477_two_prime_strip_pow`: generalised two-prime strip identity for
  arbitrary tail exponents `b, c ≥ 1`: with `A = δ(C)`, `B = 16σ(C)`,
  `X = A·t^b - B·σ(t^(b-1))`, `Y = A·u^c - B·σ(u^(c-1))`,
  `X * Y = B * (21C) * σ(t^(b-1)) * σ(u^(c-1)) - 7A` in ℤ.
  For `b = c = 1` this is `a4477_two_prime_strip` (`σ(1) = 1`).
* `a4477_two_prime_strip_pow_pos`: when `A > 0` and `C ≠ 0`, the right
  hand side is positive, so `X` and `Y` have the same (nonzero) sign and
  `X ∣ RHS`, `Y ∣ RHS` in ℤ — the divisor form used at the leaves.
-/
namespace Erdos470

/-- `σ(s^d) ≡ 1 [MOD s]`: in `ZMod s` every term `s^i` with `i ≥ 1` vanishes. -/
theorem sigma_prime_pow_modEq_one {s d : ℕ} (hs : s.Prime) :
    sigma (s ^ d) ≡ 1 [MOD s] := by
  have hcast : ((sigma (s ^ d) : ℕ) : ZMod s) = 1 := by
    rw [sigma_prime_pow_sum hs]
    push_cast
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _hi_mem hi_ne
      have hsz : ((s : ℕ) : ZMod s) = 0 := ZMod.natCast_self s
      rw [hsz]
      exact zero_pow hi_ne
    · intro h0
      simp at h0
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hcast)

/-- **Mod strip.** For a coprime split `n = C * s^d` of a (4,7,7) solution,
`16σ(C) ≡ 7 [MOD s]`. -/
theorem a4477_mod_strip {C s d n : ℕ} (hs : s.Prime) (hd : 1 ≤ d)
    (hcop : Nat.Coprime C (s ^ d)) (hn : n = C * s ^ d)
    (hEq : 16 * sigma n = 21 * n + 7) :
    16 * sigma C ≡ 7 [MOD s] := by
  have hsig : sigma n = sigma C * sigma (s ^ d) := by
    rw [hn]; exact sigma_mul_of_coprime hcop
  have hσmod : sigma (s ^ d) ≡ 1 [MOD s] := sigma_prime_pow_modEq_one hs
  have hL : 16 * sigma n ≡ 16 * sigma C [MOD s] := by
    rw [hsig]
    have h := hσmod.mul_left (16 * sigma C)
    simpa [mul_assoc] using h
  have hsn : s ∣ n := by
    rw [hn]
    exact Dvd.dvd.mul_left (dvd_pow_self s (by omega : d ≠ 0)) C
  have hR : 21 * n + 7 ≡ 7 [MOD s] := by
    have h0 : 21 * n ≡ 0 [MOD s] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact Dvd.dvd.mul_left hsn 21
    have h := h0.add_right 7
    simpa using h
  exact hL.symm.trans (by rw [hEq]; exact hR)

/-- **Mod strip, bound form.** `s ∣ 16σ(C) - 7` in ℕ and `s ≤ 16σ(C) - 7`
for `C ≠ 0` (so `σ(C) ≥ 1` and `16σ(C) - 7 ≥ 9 > 0`). -/
theorem a4477_prime_le_strip {C s d n : ℕ} (hs : s.Prime) (hd : 1 ≤ d) (hC : C ≠ 0)
    (hcop : Nat.Coprime C (s ^ d)) (hn : n = C * s ^ d)
    (hEq : 16 * sigma n = 21 * n + 7) :
    s ∣ 16 * sigma C - 7 ∧ s ≤ 16 * sigma C - 7 := by
  have hmod := a4477_mod_strip hs hd hcop hn hEq
  have hσC : 1 ≤ sigma C := sigma_pos C hC
  have hle : 7 ≤ 16 * sigma C := by omega
  have hdvd : s ∣ 16 * sigma C - 7 := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  have hpos : 0 < 16 * sigma C - 7 := by omega
  exact ⟨hdvd, Nat.le_of_dvd hpos hdvd⟩

/-- `σ(s^d) = s^d + σ(s^(d-1))` for `d ≥ 1` (peel the top term). -/
theorem sigma_prime_pow_eq_add {s d : ℕ} (hs : s.Prime) (hd : 1 ≤ d) :
    sigma (s ^ d) = s ^ d + sigma (s ^ (d - 1)) := by
  have h1 : (d - 1) + 1 = d := by omega
  rw [sigma_prime_pow_sum hs, sigma_prime_pow_sum hs, h1, Finset.sum_range_succ]
  rw [add_comm]

/-- **Generalised two-prime strip (arbitrary tail exponents).** For
`n = C * (t^b * u^c)` a (4,7,7) solution, with `A = δ(C)`:
`(A·t^b - 16σ(C)·σ(t^(b-1))) * (A·u^c - 16σ(C)·σ(u^(c-1)))`
`= 16σ(C)·(21C)·σ(t^(b-1))·σ(u^(c-1)) - 7A` in ℤ. -/
theorem a4477_two_prime_strip_pow {C t u b c n : ℕ} (ht : t.Prime) (hu : u.Prime)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcopCt : Nat.Coprime C (t ^ b)) (hcopCu : Nat.Coprime C (u ^ c))
    (hcopTu : Nat.Coprime (t ^ b) (u ^ c))
    (hn : n = C * (t ^ b * u ^ c))
    (hEq : 16 * sigma n = 21 * n + 7) :
    (delta4477 C * ((t ^ b : ℕ) : ℤ) - 16 * (sigma C : ℤ) * (sigma (t ^ (b - 1)) : ℤ))
      * (delta4477 C * ((u ^ c : ℕ) : ℤ) - 16 * (sigma C : ℤ) * (sigma (u ^ (c - 1)) : ℤ))
      = (16 * (sigma C : ℤ)) * (21 * (C : ℤ)) * (sigma (t ^ (b - 1)) : ℤ)
        * (sigma (u ^ (c - 1)) : ℤ) - 7 * delta4477 C := by
  have hcopC : Nat.Coprime C (t ^ b * u ^ c) := Nat.Coprime.mul_right hcopCt hcopCu
  have hsig : sigma n = sigma C * sigma (t ^ b) * sigma (u ^ c) := by
    rw [hn, sigma_mul_of_coprime hcopC, sigma_mul_of_coprime hcopTu]
    ring
  have hEqZ : (16 : ℤ) * (sigma C : ℤ) * (sigma (t ^ b) : ℤ) * (sigma (u ^ c) : ℤ)
      = 21 * (C : ℤ) * ((t ^ b : ℕ) : ℤ) * ((u ^ c : ℕ) : ℤ) + 7 := by
    have h := hEq
    rw [hsig, hn] at h
    have hcast : ((16 * (sigma C * sigma (t ^ b) * sigma (u ^ c)) : ℕ) : ℤ)
        = ((21 * (C * (t ^ b * u ^ c)) + 7 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hcast
    push_cast
    linear_combination hcast
  have hσt : (sigma (t ^ b) : ℤ) = ((t ^ b : ℕ) : ℤ) + (sigma (t ^ (b - 1)) : ℤ) := by
    have h := sigma_prime_pow_eq_add ht hb
    have hcast : ((sigma (t ^ b) : ℕ) : ℤ)
        = ((t ^ b + sigma (t ^ (b - 1)) : ℕ) : ℤ) :=
      congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hcast
    exact hcast
  have hσu : (sigma (u ^ c) : ℤ) = ((u ^ c : ℕ) : ℤ) + (sigma (u ^ (c - 1)) : ℤ) := by
    have h := sigma_prime_pow_eq_add hu hc
    have hcast : ((sigma (u ^ c) : ℕ) : ℤ)
        = ((u ^ c + sigma (u ^ (c - 1)) : ℕ) : ℤ) :=
      congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hcast
    exact hcast
  rw [hσt, hσu] at hEqZ
  push_cast at hEqZ
  have hA : delta4477 C = 21 * (C : ℤ) - 16 * (sigma C : ℤ) := by
    unfold delta4477
    ring
  rw [hA]
  push_cast
  linear_combination -(21 * (C : ℤ) - 16 * (sigma C : ℤ)) * hEqZ

/-- **Divisor form.** If `δ(C) > 0` and `C ≠ 0`, the right hand side of
`a4477_two_prime_strip_pow` is positive; hence each strip factor divides it
in ℤ and the two factors have the same sign (both positive in the main
branch `δ(C·t^b) > 0`, `δ(C·u^c) > 0`). -/
theorem a4477_two_prime_strip_pow_dvd {C t u b c n : ℕ} (ht : t.Prime) (hu : u.Prime)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hC : C ≠ 0)
    (hcopCt : Nat.Coprime C (t ^ b)) (hcopCu : Nat.Coprime C (u ^ c))
    (hcopTu : Nat.Coprime (t ^ b) (u ^ c))
    (hn : n = C * (t ^ b * u ^ c))
    (hEq : 16 * sigma n = 21 * n + 7) (_hA : 0 < delta4477 C) :
    (delta4477 C * ((t ^ b : ℕ) : ℤ) - 16 * (sigma C : ℤ) * (sigma (t ^ (b - 1)) : ℤ))
        ∣ (16 * (sigma C : ℤ)) * (21 * (C : ℤ)) * (sigma (t ^ (b - 1)) : ℤ)
          * (sigma (u ^ (c - 1)) : ℤ) - 7 * delta4477 C
    ∧ 0 < (16 * (sigma C : ℤ)) * (21 * (C : ℤ)) * (sigma (t ^ (b - 1)) : ℤ)
          * (sigma (u ^ (c - 1)) : ℤ) - 7 * delta4477 C := by
  have hid := a4477_two_prime_strip_pow ht hu hb hc hcopCt hcopCu hcopTu hn hEq
  have hσC : (1 : ℤ) ≤ (sigma C : ℤ) := by
    have hpos : 0 < sigma C := sigma_pos C hC
    exact_mod_cast hpos
  have hCpos : (1 : ℤ) ≤ (C : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hC
  have hSB : (1 : ℤ) ≤ (sigma (t ^ (b - 1)) : ℤ) := by
    have hpos : 0 < sigma (t ^ (b - 1)) :=
      sigma_pos _ (pow_ne_zero _ ht.ne_zero)
    exact_mod_cast hpos
  have hSC : (1 : ℤ) ≤ (sigma (u ^ (c - 1)) : ℤ) := by
    have hpos : 0 < sigma (u ^ (c - 1)) :=
      sigma_pos _ (pow_ne_zero _ hu.ne_zero)
    exact_mod_cast hpos
  have hAle : delta4477 C ≤ 21 * (C : ℤ) := by
    unfold delta4477
    linarith
  have hprod1 : (16 : ℤ) * (21 * (C : ℤ)) ≤ (16 * (sigma C : ℤ)) * (21 * (C : ℤ)) := by
    have h21 : (0 : ℤ) ≤ 21 * (C : ℤ) := by linarith
    have h := mul_le_mul_of_nonneg_right hσC h21
    nlinarith [h]
  have hSBSC : (1 : ℤ) ≤ (sigma (t ^ (b - 1)) : ℤ) * (sigma (u ^ (c - 1)) : ℤ) := by
    nlinarith [hSB, hSC]
  have hprod2 : (16 * (sigma C : ℤ)) * (21 * (C : ℤ))
      ≤ (16 * (sigma C : ℤ)) * (21 * (C : ℤ)) * (sigma (t ^ (b - 1)) : ℤ)
        * (sigma (u ^ (c - 1)) : ℤ) := by
    have hbase : (0 : ℤ) ≤ (16 * (sigma C : ℤ)) * (21 * (C : ℤ)) := by nlinarith [hσC, hCpos]
    have h := mul_le_mul_of_nonneg_left hSBSC hbase
    calc (16 * (sigma C : ℤ)) * (21 * (C : ℤ))
        = ((16 * (sigma C : ℤ)) * (21 * (C : ℤ))) * 1 := by ring
      _ ≤ ((16 * (sigma C : ℤ)) * (21 * (C : ℤ)))
          * ((sigma (t ^ (b - 1)) : ℤ) * (sigma (u ^ (c - 1)) : ℤ)) := h
      _ = (16 * (sigma C : ℤ)) * (21 * (C : ℤ)) * (sigma (t ^ (b - 1)) : ℤ)
          * (sigma (u ^ (c - 1)) : ℤ) := by ring
  have hpos : 0 < (16 * (sigma C : ℤ)) * (21 * (C : ℤ)) * (sigma (t ^ (b - 1)) : ℤ)
      * (sigma (u ^ (c - 1)) : ℤ) - 7 * delta4477 C := by
    nlinarith [hprod1, hprod2, hCpos, hAle]
  refine ⟨?_, hpos⟩
  rw [← hid]
  exact dvd_mul_right _ _

/-- **Three-prime mod strip.** For `n = C * (t^b * u^c * v^e)` a (4,7,7)
solution, each tail prime `t, u, v` divides `16σ(rest) − 7` for the
corresponding rest, hence is bounded by it. -/
theorem a4477_three_prime_mod_strip {C t u v b c e n : ℕ} (ht : t.Prime) (hu : u.Prime)
    (hv : v.Prime) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hC : C ≠ 0)
    (hcopCt : Nat.Coprime C (t ^ b)) (hcopCu : Nat.Coprime C (u ^ c))
    (hcopCv : Nat.Coprime C (v ^ e))
    (hcopTu : Nat.Coprime (t ^ b) (u ^ c)) (hcopTv : Nat.Coprime (t ^ b) (v ^ e))
    (hcopUv : Nat.Coprime (u ^ c) (v ^ e))
    (hn : n = C * (t ^ b * u ^ c * v ^ e))
    (hEq : 16 * sigma n = 21 * n + 7) :
    (t ∣ 16 * sigma (C * u ^ c * v ^ e) - 7 ∧ t ≤ 16 * sigma (C * u ^ c * v ^ e) - 7)
      ∧ (u ∣ 16 * sigma (C * t ^ b * v ^ e) - 7 ∧ u ≤ 16 * sigma (C * t ^ b * v ^ e) - 7)
      ∧ (v ∣ 16 * sigma (C * t ^ b * u ^ c) - 7 ∧ v ≤ 16 * sigma (C * t ^ b * u ^ c) - 7) := by
  have ht' := a4477_prime_le_strip (C := C * u ^ c * v ^ e) (s := t) (d := b) (n := n)
    ht hb (mul_ne_zero (mul_ne_zero hC (pow_ne_zero c hu.ne_zero)) (pow_ne_zero e hv.ne_zero))
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left hcopCt hcopTu.symm) hcopTv.symm)
    (by rw [hn]; ring) hEq
  have hu' := a4477_prime_le_strip (C := C * t ^ b * v ^ e) (s := u) (d := c) (n := n)
    hu hc (mul_ne_zero (mul_ne_zero hC (pow_ne_zero b ht.ne_zero)) (pow_ne_zero e hv.ne_zero))
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left hcopCu hcopTu) hcopUv.symm)
    (by rw [hn]; ring) hEq
  have hv' := a4477_prime_le_strip (C := C * t ^ b * u ^ c) (s := v) (d := e) (n := n)
    hv he (mul_ne_zero (mul_ne_zero hC (pow_ne_zero b ht.ne_zero)) (pow_ne_zero c hu.ne_zero))
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left hcopCv hcopTv) hcopUv)
    (by rw [hn]; ring) hEq
  exact ⟨ht', hu', hv'⟩

/-- **Three-prime strip, iterated form.** Two-prime strip with core
`C1 = C * t^b` and tails `u^c, v^e`. -/
theorem a4477_three_prime_strip_iter {C t u v b c e n : ℕ} (hu : u.Prime) (hv : v.Prime)
    (hc : 1 ≤ c) (he : 1 ≤ e)
    (hcopCu : Nat.Coprime C (u ^ c)) (hcopCv : Nat.Coprime C (v ^ e))
    (hcopTu : Nat.Coprime (t ^ b) (u ^ c)) (hcopTv : Nat.Coprime (t ^ b) (v ^ e))
    (hcopUv : Nat.Coprime (u ^ c) (v ^ e)) (_hcopCt : Nat.Coprime C (t ^ b))
    (hn : n = C * (t ^ b * u ^ c * v ^ e))
    (hEq : 16 * sigma n = 21 * n + 7) :
    (delta4477 (C * t ^ b) * ((u ^ c : ℕ) : ℤ)
        - 16 * (sigma (C * t ^ b) : ℤ) * (sigma (u ^ (c - 1)) : ℤ))
      * (delta4477 (C * t ^ b) * ((v ^ e : ℕ) : ℤ)
        - 16 * (sigma (C * t ^ b) : ℤ) * (sigma (v ^ (e - 1)) : ℤ))
      = (16 * (sigma (C * t ^ b) : ℤ)) * (21 * ((C * t ^ b : ℕ) : ℤ))
        * (sigma (u ^ (c - 1)) : ℤ) * (sigma (v ^ (e - 1)) : ℤ)
        - 7 * delta4477 (C * t ^ b) := by
  exact a4477_two_prime_strip_pow (C := C * t ^ b) (t := u) (u := v) (b := c) (c := e)
    (n := n) hu hv hc he
    (Nat.Coprime.mul_left hcopCu hcopTu)
    (Nat.Coprime.mul_left hcopCv hcopTv)
    hcopUv
    (by rw [hn]; ring) hEq

/-- **Three-prime strip, divisor form.** Under `δ(C * t^b) > 0`, the
`u`-strip factor of the iterated identity divides its explicit RHS,
which is positive. -/
theorem a4477_three_prime_strip_pow_dvd {C t u v b c e n : ℕ} (ht : t.Prime)
    (hu : u.Prime) (hv : v.Prime) (hc : 1 ≤ c) (he : 1 ≤ e) (hC : C ≠ 0)
    (hcopCu : Nat.Coprime C (u ^ c)) (hcopCv : Nat.Coprime C (v ^ e))
    (hcopTu : Nat.Coprime (t ^ b) (u ^ c)) (hcopTv : Nat.Coprime (t ^ b) (v ^ e))
    (hcopUv : Nat.Coprime (u ^ c) (v ^ e)) (_hcopCt : Nat.Coprime C (t ^ b))
    (hn : n = C * (t ^ b * u ^ c * v ^ e))
    (hEq : 16 * sigma n = 21 * n + 7) (hA1 : 0 < delta4477 (C * t ^ b)) :
    (delta4477 (C * t ^ b) * ((u ^ c : ℕ) : ℤ)
        - 16 * (sigma (C * t ^ b) : ℤ) * (sigma (u ^ (c - 1)) : ℤ))
      ∣ (16 * (sigma (C * t ^ b) : ℤ)) * (21 * ((C * t ^ b : ℕ) : ℤ))
        * (sigma (u ^ (c - 1)) : ℤ) * (sigma (v ^ (e - 1)) : ℤ)
        - 7 * delta4477 (C * t ^ b)
    ∧ 0 < (16 * (sigma (C * t ^ b) : ℤ)) * (21 * ((C * t ^ b : ℕ) : ℤ))
        * (sigma (u ^ (c - 1)) : ℤ) * (sigma (v ^ (e - 1)) : ℤ)
        - 7 * delta4477 (C * t ^ b) := by
  exact a4477_two_prime_strip_pow_dvd (C := C * t ^ b) (t := u) (u := v) (b := c) (c := e)
    (n := n) hu hv hc he (mul_ne_zero hC (pow_ne_zero b ht.ne_zero))
    (Nat.Coprime.mul_left hcopCu hcopTu)
    (Nat.Coprime.mul_left hcopCv hcopTv)
    hcopUv (by rw [hn]; ring) hEq hA1

/-- **Three-prime strip, symmetric product identity.** With
`A = δ(C)`, `B = 16σ(C)`, `x₁ = t^b, x₂ = u^c, x₃ = v^e` and
`s₁ = σ(t^(b−1))` etc.:
`(A x₁ − B s₁)(A x₂ − B s₂)(A x₃ − B s₃)`
`= −7A² + AB²·(x₁s₂s₃ + x₂s₁s₃ + x₃s₁s₂) + A²B·(s₁s₂x₃ + s₁s₃x₂ + s₂s₃x₁)`
`+ (A²B − B³)·s₁s₂s₃`. -/
theorem a4477_three_prime_strip_prod {C t u v b c e n : ℕ} (ht : t.Prime) (hu : u.Prime)
    (hv : v.Prime) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hcopCt : Nat.Coprime C (t ^ b)) (hcopCu : Nat.Coprime C (u ^ c))
    (hcopCv : Nat.Coprime C (v ^ e))
    (hcopTu : Nat.Coprime (t ^ b) (u ^ c)) (hcopTv : Nat.Coprime (t ^ b) (v ^ e))
    (hcopUv : Nat.Coprime (u ^ c) (v ^ e))
    (hn : n = C * (t ^ b * u ^ c * v ^ e))
    (hEq : 16 * sigma n = 21 * n + 7) :
    (delta4477 C * ((t ^ b : ℕ) : ℤ) - 16 * (sigma C : ℤ) * (sigma (t ^ (b - 1)) : ℤ))
      * (delta4477 C * ((u ^ c : ℕ) : ℤ) - 16 * (sigma C : ℤ) * (sigma (u ^ (c - 1)) : ℤ))
      * (delta4477 C * ((v ^ e : ℕ) : ℤ) - 16 * (sigma C : ℤ) * (sigma (v ^ (e - 1)) : ℤ))
      = -7 * delta4477 C ^ 2
        + delta4477 C * (16 * (sigma C : ℤ)) ^ 2
          * (((t ^ b : ℕ) : ℤ) * (sigma (u ^ (c - 1)) : ℤ) * (sigma (v ^ (e - 1)) : ℤ)
            + ((u ^ c : ℕ) : ℤ) * (sigma (t ^ (b - 1)) : ℤ) * (sigma (v ^ (e - 1)) : ℤ)
            + ((v ^ e : ℕ) : ℤ) * (sigma (t ^ (b - 1)) : ℤ) * (sigma (u ^ (c - 1)) : ℤ))
        + delta4477 C ^ 2 * (16 * (sigma C : ℤ))
          * ((sigma (t ^ (b - 1)) : ℤ) * (sigma (u ^ (c - 1)) : ℤ) * ((v ^ e : ℕ) : ℤ)
            + (sigma (t ^ (b - 1)) : ℤ) * (sigma (v ^ (e - 1)) : ℤ) * ((u ^ c : ℕ) : ℤ)
            + (sigma (u ^ (c - 1)) : ℤ) * (sigma (v ^ (e - 1)) : ℤ) * ((t ^ b : ℕ) : ℤ))
        + (delta4477 C ^ 2 * (16 * (sigma C : ℤ)) - (16 * (sigma C : ℤ)) ^ 3)
          * (sigma (t ^ (b - 1)) : ℤ) * (sigma (u ^ (c - 1)) : ℤ)
          * (sigma (v ^ (e - 1)) : ℤ) := by
  have hcopC : Nat.Coprime C (t ^ b * u ^ c * v ^ e) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hcopCt hcopCu) hcopCv
  have hcopTUv : Nat.Coprime (t ^ b * u ^ c) (v ^ e) :=
    Nat.Coprime.mul_left hcopTv hcopUv
  have hsig : sigma n = sigma C * sigma (t ^ b) * sigma (u ^ c) * sigma (v ^ e) := by
    rw [hn, sigma_mul_of_coprime hcopC, sigma_mul_of_coprime hcopTUv,
      sigma_mul_of_coprime hcopTu]
    ring
  have hEqZ : (16 : ℤ) * (sigma C : ℤ) * (sigma (t ^ b) : ℤ) * (sigma (u ^ c) : ℤ)
      * (sigma (v ^ e) : ℤ)
      = 21 * (C : ℤ) * ((t ^ b : ℕ) : ℤ) * ((u ^ c : ℕ) : ℤ) * ((v ^ e : ℕ) : ℤ) + 7 := by
    have h := hEq
    rw [hsig, hn] at h
    have hcast : ((16 * (sigma C * sigma (t ^ b) * sigma (u ^ c) * sigma (v ^ e)) : ℕ) : ℤ)
        = ((21 * (C * (t ^ b * u ^ c * v ^ e)) + 7 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hcast
    push_cast
    linear_combination hcast
  have hσt : (sigma (t ^ b) : ℤ) = ((t ^ b : ℕ) : ℤ) + (sigma (t ^ (b - 1)) : ℤ) := by
    have h := sigma_prime_pow_eq_add ht hb
    have hcast : ((sigma (t ^ b) : ℕ) : ℤ)
        = ((t ^ b + sigma (t ^ (b - 1)) : ℕ) : ℤ) :=
      congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hcast
    exact hcast
  have hσu : (sigma (u ^ c) : ℤ) = ((u ^ c : ℕ) : ℤ) + (sigma (u ^ (c - 1)) : ℤ) := by
    have h := sigma_prime_pow_eq_add hu hc
    have hcast : ((sigma (u ^ c) : ℕ) : ℤ)
        = ((u ^ c + sigma (u ^ (c - 1)) : ℕ) : ℤ) :=
      congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hcast
    exact hcast
  have hσv : (sigma (v ^ e) : ℤ) = ((v ^ e : ℕ) : ℤ) + (sigma (v ^ (e - 1)) : ℤ) := by
    have h := sigma_prime_pow_eq_add hv he
    have hcast : ((sigma (v ^ e) : ℕ) : ℤ)
        = ((v ^ e + sigma (v ^ (e - 1)) : ℕ) : ℤ) :=
      congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hcast
    exact hcast
  rw [hσt, hσu, hσv] at hEqZ
  push_cast at hEqZ
  have hA : delta4477 C = 21 * (C : ℤ) - 16 * (sigma C : ℤ) := by
    unfold delta4477
    ring
  rw [hA]
  push_cast
  linear_combination (-((21 * (C : ℤ) - 16 * (sigma C : ℤ)) ^ 2)) * hEqZ

end Erdos470
