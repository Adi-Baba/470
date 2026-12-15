import Mathlib.Data.Nat.Factorization.Divisors

/-!
# Erdős Problem 470 — definitions

Question: does any **odd weird number** exist?  `n` is *weird* if it is abundant
(`σ(n) > 2n`) and not *pseudoperfect*.

The mathematical reduction lives in `research/ANALYSIS_and_PROOF/` (files
`05`–`19`); this package re-formalises it in Lean 4.  Every module carries only
the statements and proofs that are actually established; whatever is still open
is an explicit `sorry`, and `Erdos470/Main.lean` lists all of them together with
the corresponding entry of `todo.md`.

## Module map

| module | content |
|---|---|
| `Erdos470.Defs` | the objects: `sigma`, `deficiency`, `I`, `Pseudoperfect`, `Weird`, `QuasiMiss` |
| `Erdos470.Sigma` | elementary σ-facts, multiplicativity, `σ(p·n) = (p+1)·σ(n)` |
| `Erdos470.Fringe` | the coverage core: `Psi`, `lemma_W1/W2`, `I x ≤ I M`, `E(Mq) = 2M − d(q+1)`, the complement trick |
| `Erdos470.Parity` | Lemma 2.1 of `18_gap6.md`: parity of `σ(p^a)`, of `σ` on squares |
| `Erdos470.QuasiMiss` | the quasi-miss equation `m·σ(M) = (2m−1)M + r` and its consequences |
| `Erdos470.Lemma42` | Lemma 4.2 (`19_lemma42b.md`) and the `a₁ = 1` reduction |
| `Erdos470.Main` | the Main Lemma and the final statement, with the list of open steps |
-/

namespace Erdos470

/-- `σ(n)` = sum of the (positive) divisors of `n`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- The deficiency `2n - σ(n)` (an integer; positive iff `n` is deficient). -/
def deficiency (n : ℕ) : ℤ := (2 * n : ℤ) - (sigma n : ℤ)

/-- `n` is deficient iff its deficiency is positive. -/
def Deficient (n : ℕ) : Prop := 0 < deficiency n

/-- The abundancy index `σ(n)/n`. -/
def I (n : ℕ) : ℚ := (sigma n : ℚ) / n

/-- `n` is **pseudoperfect**: some subset of *proper* divisors sums to `n`. -/
def Pseudoperfect (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ n ∧ d < n) ∧ S.sum id = n

/-- `n` is **weird**: abundant and not pseudoperfect. -/
def Weird (n : ℕ) : Prop := ¬ Pseudoperfect n ∧ (2 * n : ℤ) < (sigma n : ℤ)

/-
The quasi-miss equation of `18_gap6.md §1`: writing `m = (q+1)/2` and
`E' = E(Mq)/2`, one has `E(Mq) = 2E' ⟺ m·σ(M) = q·M + E'` with `q = 2m - 1`.
-/
def QuasiMiss (M E' m : ℕ) : Prop :=
  M ≠ 0 ∧ m * sigma M = (2 * m - 1) * M + E'

@[simp] theorem sigma_one : sigma 1 = 1 := by unfold sigma; simp

end Erdos470
