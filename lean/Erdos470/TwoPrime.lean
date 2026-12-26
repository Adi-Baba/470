import Erdos470.Strip4477

namespace Erdos470

/-- **Two-prime strip identity (wave9).** For a squarefree two-prime tail
`n = C * (q * s)` of a (4,7,7) solution `16σ(n) = 21n + 7`, with
`A = δ(C) = 21C - 16σ(C)` and `B = 16σ(C)`:
`(A*q - B) * (A*s - B) = B * (21*C) - 7*A` in ℤ.
Hence, when also `A*q - B > 0` (e.g. `q > B/A` from `δ(C*q) > 0`) and
`q < s`, the positive integer `A*q - B` is a divisor of the explicit
integer `D0 = B*(21*C) - 7*A` not exceeding `√D0`; enumerating its
divisors (exact factorisation) replaces scanning the interval for `q`. -/
theorem a4477_two_prime_strip {C q s n : ℕ} (hq : q.Prime) (hs : s.Prime)
    (hcopC : Nat.Coprime C (q * s)) (hqs : Nat.Coprime q s)
    (hn : n = C * (q * s))
    (hEq : 16 * sigma n = 21 * n + 7) :
    (delta4477 C * (q : ℤ) - 16 * (sigma C : ℤ))
      * (delta4477 C * (s : ℤ) - 16 * (sigma C : ℤ))
      = (16 * (sigma C : ℤ)) * (21 * (C : ℤ)) - 7 * delta4477 C := by
  have hsig : sigma n = sigma C * (q + 1) * (s + 1) := by
    rw [hn, sigma_mul_of_coprime hcopC, sigma_mul_of_coprime hqs,
      sigma_prime q hq, sigma_prime s hs]
    ring
  have hEqZ : (16 : ℤ) * (sigma C : ℤ) * ((q : ℤ) + 1) * ((s : ℤ) + 1)
      = 21 * (C : ℤ) * (q : ℤ) * (s : ℤ) + 7 := by
    have h := hEq
    rw [hsig, hn] at h
    have hcast : ((16 * (sigma C * (q + 1) * (s + 1)) : ℕ) : ℤ)
        = ((21 * (C * (q * s)) + 7 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hcast
    linear_combination hcast
  have hA : delta4477 C = 21 * (C : ℤ) - 16 * (sigma C : ℤ) := by
    unfold delta4477
    ring
  rw [hA]
  linear_combination -(21 * (C : ℤ) - 16 * (sigma C : ℤ)) * hEqZ

end Erdos470
