import Erdos470.Qprime

/-!
Wave-6 W6-C scratch (#03): S-unit setup components for the stubborn
`(7, m=4)` family of q-prime Lemma42_RE (`a >= 5`, `e >= 4` remaining
after wave4_06; `a = 4` closed there, `a = 5` closed by the companion
script `wave6_03_check.py` S-C).

Contents:
1. `sunit_expansion_74`: the exact 8-term S-unit expansion identity
   (multiplied through by `l`) for `m = 4`, in integers.
2. `star1_identity`: the factorisation `(★1)`
   `(7ku - l(k+l-1))(kτ - 1) = (k+l)(k+l-1) + 3kr`,
   where `τ = (v-1)/(l-1)`, derived from equation `(K)` by a pure
   ring identity (multiplier `k`, resp. `2kX` for the `τ`-relation).
3. `star1_X_pos`: positivity of the first factor.
4. `mod9_f1_restriction`: the mod-9 restriction for the `f = 1` subcase:
   `9 ∣ (l+1)(7^(e+1)-1) + 3r` and `3 ∤ r` imply `3 ∤ l+1` and `3 ∤ e+1`.
   (In the application, `l ≡ 1 (mod 3)` follows since `3 ∤ l`.)
-/
namespace Erdos470

/-- **S-unit expansion identity (m = 4), multiplied by `l`.**
With `A = 3^(a+1)`, `B = 7^(e+1)`, `C = l^(f+1)`, the `m=4` master equation
`2(A-1)(B-1)(C-1) = 6(l-1)(3^a * B * l^f + r)` multiplied by `l`
(using `l * (3^a * B * l^f) = A*B*C/3`, i.e. `6(l-1)*3^a*B*l^f` times `l`
equals `2(l-1)*A*B*C`) is the 8-term identity below. -/
theorem sunit_expansion_74 {A B C l r : ℤ} :
    l * (2 * (A - 1) * (B - 1) * (C - 1)) - 2 * (l - 1) * A * B * C
        - 6 * l * (l - 1) * r
      = 2 * A * B * C - 2 * l * A * B - 2 * l * A * C + 2 * l * A
        - 2 * l * B * C + 2 * l * B + 2 * l * C - 6 * l * (l - 1) * r - 2 * l := by
  ring

/-- **Factorisation `(★1)` for the `(7, m=4)` family.**
Assume equation `(K)`: `14kuv = 2(k+l-1)(7u+lv-1) + 6r(l-1)`, and
`(l-1)τ = v-1` (i.e. `τ = (v-1)/(l-1)`). Then
`(7ku - l(k+l-1)) * (kτ - 1) = (k+l)(k+l-1) + 3kr`.
Pure algebra: `2(l-1) * (LHS - RHS) = k * (K LHS - RHS) + 2kX * ((l-1)τ - (v-1))`
where `X = 7ku - l(k+l-1)`, and `l ≠ 1` allows cancellation. -/
theorem star1_identity {k l u v r tau : ℤ} (hl : l ≠ 1)
    (hK : 14 * k * u * v - 2 * (k + l - 1) * (7 * u + l * v - 1)
        - 6 * r * (l - 1) = 0)
    (htau : (l - 1) * tau - (v - 1) = 0) :
    (7 * k * u - l * (k + l - 1)) * (k * tau - 1)
      = (k + l) * ((k + l) - 1) + 3 * k * r := by
  have hid : 2 * (l - 1)
        * ((7 * k * u - l * (k + l - 1)) * (k * tau - 1)
          - ((k + l) * ((k + l) - 1) + 3 * k * r))
      = k * (14 * k * u * v - 2 * (k + l - 1) * (7 * u + l * v - 1)
          - 6 * r * (l - 1))
        + 2 * k * (7 * k * u - l * (k + l - 1)) * ((l - 1) * tau - (v - 1)) := by
    ring
  rw [hK, htau] at hid
  simp only [mul_zero, add_zero] at hid
  have hne : (2 * (l - 1) : ℤ) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    intro h
    apply hl
    linarith
  have h0 := (mul_eq_zero.mp hid).resolve_left hne
  linarith

/-- Positivity of the first factor in `(★1)`: if `kτ - 1 > 0` and the
right-hand side `(k+l)(k+l-1) + 3kr > 0`, then `7ku - l(k+l-1) > 0`. -/
theorem star1_X_pos {k l u r tau : ℤ}
    (hY : 0 < k * tau - 1)
    (hR : 0 < (k + l) * ((k + l) - 1) + 3 * k * r)
    (hprod : (7 * k * u - l * (k + l - 1)) * (k * tau - 1)
      = (k + l) * ((k + l) - 1) + 3 * k * r) :
    0 < 7 * k * u - l * (k + l - 1) := by
  by_contra hle
  push_neg at hle
  have hnp := mul_nonpos_of_nonpos_of_nonneg hle hY.le
  linarith

/-- Auxiliary: `3 ∣ 7^n - 1` for all `n` (induction, `7 ≡ 1 (mod 3)`). -/
theorem three_dvd_seven_pow_sub_one : ∀ n : ℕ, 3 ∣ 7 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 7 ^ n := Nat.one_le_pow n 7 (by norm_num)
    have heq : 7 ^ (n + 1) - 1 = 7 * (7 ^ n - 1) + 6 := by
      rw [pow_succ]
      omega
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih 7) (by decide)

/-- Auxiliary: `9 ∣ 7^n - 1` when `3 ∣ n` (induction in steps of 3;
`7^3 = 343 ≡ 1 (mod 9)`). -/
theorem nine_dvd_seven_pow_sub_one_of_three_dvd {n : ℕ} (hn : 3 ∣ n) :
    9 ∣ 7 ^ n - 1 := by
  obtain ⟨q, rfl⟩ := hn
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : 1 ≤ 7 ^ (3 * q) := Nat.one_le_pow _ 7 (by norm_num)
    have heq : 7 ^ (3 * (q + 1)) - 1 = 343 * (7 ^ (3 * q) - 1) + 342 := by
      have hpow : 7 ^ (3 * (q + 1)) = 343 * 7 ^ (3 * q) := by
        rw [Nat.mul_succ, pow_add]
        norm_num
        ring
      omega
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih 343) (by decide)

/-- **Mod-9 restriction (`f = 1` subcase).** If `3 ∤ r` and
`9 ∣ (l+1)(7^(e+1)-1) + 3r`, then `3 ∤ l+1` and `3 ∤ e+1`.
Indeed, if `3 ∣ l+1` then (with `3 ∣ 7^(e+1)-1`) the first term is
divisible by `9`; if `3 ∣ e+1` then `9 ∣ 7^(e+1)-1` directly. Either way
`9 ∣ 3r`, forcing `3 ∣ r`, contradiction.
In the application `9 ∣ (l+1)(7^(e+1)-1) + 3r` because the `f=1` equation
`(K1''')` gives `(l+1)(7^(e+1)-1) + 3r = (7^(e+1)-l-1) * 3^(a+1)` and
`a ≥ 1` (see wave6_03_sunit.md §4). -/
theorem mod9_f1_restriction {l e r : ℕ} (hr : ¬ 3 ∣ r)
    (h9 : 9 ∣ (l + 1) * (7 ^ (e + 1) - 1) + 3 * r) :
    ¬ 3 ∣ l + 1 ∧ ¬ 3 ∣ e + 1 := by
  have hA3 : 3 ∣ 7 ^ (e + 1) - 1 := three_dvd_seven_pow_sub_one _
  have key : ∀ h9A : 9 ∣ (l + 1) * (7 ^ (e + 1) - 1), False := by
    intro h9A
    obtain ⟨t, ht⟩ := h9A
    obtain ⟨s, hs⟩ := h9
    apply hr
    exact ⟨3 * (s - t), by omega⟩
  constructor
  · intro hl1
    exact key (by
      have h := Nat.mul_dvd_mul hl1 hA3
      simpa using h)
  · intro he1
    exact key (dvd_mul_of_dvd_right
      (nine_dvd_seven_pow_sub_one_of_three_dvd he1) (l + 1))

end Erdos470
