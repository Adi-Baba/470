import Erdos470.PrimForcing

/-!
Wave-8 W8-D scratch: strip formula for the largest prime power in a
(4,7,7) solution `16σ(n) = 21n + 7`.

For a coprime split `n = C * s^d` (`s` prime, `d ≥ 1`), `δ = delta4477 C`:
* `a4477_strip_formula`: `s^d * (16σ(C) - δ(s-1)) = 16σ(C) + 7(s-1)` in ℤ.
  (split identity `s^d·δ+7 = 16σ(C)·σ(s^(d-1))` times `(s-1)`, using
  `(s-1)σ(s^(d-1)) = s^d-1`.)
* `a4477_strip_interval`: `δ > 0`, `δ·s ≥ 16σ(C)-7`, `δ(s-1) < 16σ(C)`.
  So `s` lies in the short explicit interval
  `[(16σ(C)-7)/δ, 1+16σ(C)/δ)` of length `1+7/δ` used by the exact DFS
  in `wave8_04_dfs.py` (Template A/B/C/D leaf enumeration).
-/
namespace Erdos470

/-- `σ(s^d) - s^d = σ(s^(d-1))` for `d ≥ 1`: the top term of the sum. -/
theorem sigma_prime_pow_sub_self {s d : ℕ} (hs : s.Prime) (hd : 1 ≤ d) :
    sigma (s ^ d) - s ^ d = sigma (s ^ (d - 1)) := by
  have h1 : (d - 1) + 1 = d := by omega
  have h2 := sigma_prime_pow_sum (p := s) (a := d - 1) hs
  rw [h1] at h2
  rw [sigma_prime_pow_sum hs, Finset.sum_range_succ, ← h2]
  exact Nat.add_sub_cancel _ _

/-- **Strip formula.** For a coprime split `n = C * s^d` of a (4,7,7)
solution, `s^d * K = 16σ(C) + 7(s-1)` in ℤ, where
`K = 16σ(C) - δ(C)(s-1)`. -/
theorem a4477_strip_formula {C s d n : ℕ} (hs : s.Prime) (hd : 1 ≤ d)
    (hcop : Nat.Coprime C (s ^ d)) (hn : n = C * s ^ d)
    (hEq : 16 * sigma n = 21 * n + 7) :
    (s ^ d : ℤ) * (16 * (sigma C : ℤ) - delta4477 C * ((s : ℤ) - 1))
      = 16 * (sigma C : ℤ) + 7 * ((s : ℤ) - 1) := by
  have hid := a4477_split_identity hcop hn hEq
  -- ((s^d : ℤ)) * δ + 7 = 16σ(C)(σ(s^d) - s^d)
  have hle : s ^ d ≤ sigma (s ^ d) :=
    le_sigma_self (pow_ne_zero d hs.ne_zero)
  have hsubZ : (sigma (s ^ d) : ℤ) - ((s ^ d : ℕ) : ℤ) = (sigma (s ^ (d - 1)) : ℤ) := by
    have h := sigma_prime_pow_sub_self hs hd
    have hcast : ((sigma (s ^ d) - s ^ d : ℕ) : ℤ) = (sigma (s ^ (d - 1)) : ℕ) := by
      exact_mod_cast congrArg (fun x : ℕ => (x : ℤ)) h
    rw [Nat.cast_sub hle] at hcast
    push_cast at hcast
    exact hcast
  rw [hsubZ] at hid
  have hgeom := prime_pow_sigma_mul hs (d - 1)
  have h1 : (d - 1) + 1 = d := by omega
  rw [h1] at hgeom
  have hpowcast : ((s ^ d : ℕ) : ℤ) = (s : ℤ) ^ d := by push_cast; ring
  rw [hpowcast] at hid
  linear_combination -((s : ℤ) - 1) * hid - (16 * (sigma C : ℤ)) * hgeom

/-- **Strip interval.** With `δ = delta4477 C > 0`:
`16σ(C) - 7 ≤ δ·s` and `δ(s-1) < 16σ(C)` (equivalently `K > 0`). -/
theorem a4477_strip_interval {C s d n : ℕ} (hs : s.Prime) (hd : 1 ≤ d)
    (hC : C ≠ 0)
    (hcop : Nat.Coprime C (s ^ d)) (hn : n = C * s ^ d)
    (hEq : 16 * sigma n = 21 * n + 7) :
    0 < delta4477 C ∧ 16 * (sigma C : ℤ) - 7 ≤ delta4477 C * (s : ℤ)
      ∧ delta4477 C * ((s : ℤ) - 1) < 16 * (sigma C : ℤ) := by
  have hδ : 0 < delta4477 C := by
    apply a4477_delta_pos_of_split hcop hn hEq hC
    have hs2 : 2 ≤ s := hs.two_le
    calc (1 : ℕ) < s := by omega
      _ ≤ s ^ d := Nat.le_self_pow (by omega) s
  have hform := a4477_strip_formula hs hd hcop hn hEq
  have hσC : (1 : ℤ) ≤ (sigma C : ℤ) := by
    have hpos : 0 < sigma C := sigma_pos C hC
    exact_mod_cast hpos
  have hs2Z : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs.two_le
  have hpowpos : (0 : ℤ) < (s ^ d : ℤ) := by
    have : (0 : ℤ) < (s : ℤ) ^ d := pow_pos (by exact_mod_cast hs.pos) d
    exact this
  have hK : 0 < 16 * (sigma C : ℤ) - delta4477 C * ((s : ℤ) - 1) := by
    have hprod : (0 : ℤ) < (s ^ d : ℤ)
        * (16 * (sigma C : ℤ) - delta4477 C * ((s : ℤ) - 1)) := by
      rw [hform]; linarith
    exact (mul_pos_iff_of_pos_left hpowpos).mp hprod
  have hupper : delta4477 C * ((s : ℤ) - 1) < 16 * (sigma C : ℤ) := by linarith
  refine ⟨hδ, ?_, hupper⟩
  -- lower bound from the split identity and σ(s^(d-1)) ≥ s^(d-1)
  have hid := a4477_split_identity hcop hn hEq
  have hle : s ^ d ≤ sigma (s ^ d) :=
    le_sigma_self (pow_ne_zero d hs.ne_zero)
  have hsubZ : (sigma (s ^ d) : ℤ) - ((s ^ d : ℕ) : ℤ) = (sigma (s ^ (d - 1)) : ℤ) := by
    have h := sigma_prime_pow_sub_self hs hd
    have hcast : ((sigma (s ^ d) - s ^ d : ℕ) : ℤ) = (sigma (s ^ (d - 1)) : ℕ) := by
      exact_mod_cast congrArg (fun x : ℕ => (x : ℤ)) h
    rw [Nat.cast_sub hle] at hcast
    push_cast at hcast
    exact hcast
  rw [hsubZ] at hid
  have hσge : (s : ℤ) ^ (d - 1) ≤ (sigma (s ^ (d - 1)) : ℤ) := by
    have h := le_sigma_self (C := s ^ (d - 1)) (pow_ne_zero (d - 1) hs.ne_zero)
    have hcast : ((s ^ (d - 1) : ℕ) : ℤ) ≤ (sigma (s ^ (d - 1)) : ℕ) := by exact_mod_cast h
    push_cast at hcast
    exact hcast
  have hge : 16 * (sigma C : ℤ) * (s : ℤ) ^ (d - 1)
      ≤ (s ^ d : ℤ) * delta4477 C + 7 := by
    have hpowcast : ((s ^ d : ℕ) : ℤ) = (s : ℤ) ^ d := by push_cast; ring
    rw [hpowcast] at hid
    have h16 : (0 : ℤ) ≤ 16 * (sigma C : ℤ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hσge h16
    -- hmul : 16σ(C) * s^(d-1) ≤ 16σ(C) * σ(s^(d-1))
    linarith [hid, hmul]
  -- suppose δ·s < 16σ(C)-7; multiply by s^(d-1) ≥ 1
  by_contra hlt
  simp only [not_le] at hlt
  have hpow1 : (1 : ℤ) ≤ (s : ℤ) ^ (d - 1) := by
    have hpos : (0 : ℤ) < (s : ℤ) ^ (d - 1) :=
      pow_pos (by exact_mod_cast hs.pos) (d - 1)
    omega
  have hpowpos' : (0 : ℤ) ≤ (s : ℤ) ^ (d - 1) := le_trans zero_le_one hpow1
  have hmul := mul_le_mul_of_nonneg_left (show delta4477 C * (s : ℤ) - 16 * (sigma C : ℤ) ≤ -8 by omega)
    hpowpos'
  have hpowrel : (s : ℤ) ^ d = (s : ℤ) ^ (d - 1) * (s : ℤ) := by
    have h1 : (d - 1) + 1 = d := by omega
    conv_lhs => rw [← h1]
    rw [pow_succ]
  -- hmul : s^(d-1) * (δs - 16σ) ≤ s^(d-1)*(-8) ≤ -8
  have hle8 : (s : ℤ) ^ (d - 1) * (delta4477 C * (s : ℤ) - 16 * (sigma C : ℤ)) ≤ -8 := by
    calc (s : ℤ) ^ (d - 1) * (delta4477 C * (s : ℤ) - 16 * (sigma C : ℤ))
        ≤ (s : ℤ) ^ (d - 1) * (-8) := hmul
      _ = -8 * (s : ℤ) ^ (d - 1) := by ring
      _ ≤ -8 := by linarith [hpow1]
  rw [hpowrel] at hge
  -- expand hle8: s^(d-1)*δs - 16σ*s^(d-1) ≤ -8, while hge: 16σ*s^(d-1) ≤ s^(d-1)*s*δ+7
  have hexp : (s : ℤ) ^ (d - 1) * (delta4477 C * (s : ℤ) - 16 * (sigma C : ℤ))
      = (s : ℤ) ^ (d - 1) * (s : ℤ) * delta4477 C - 16 * (sigma C : ℤ) * (s : ℤ) ^ (d - 1) := by ring
  rw [hexp] at hle8
  linarith [hge, hle8]

end Erdos470
