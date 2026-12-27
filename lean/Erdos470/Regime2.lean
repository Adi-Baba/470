import Erdos470.Fringe
import Mathlib.Data.Finset.Basic

/-!
# Regime II (`p_min(M) ≥ 29`): the subset-sum machinery

`PROOF_STATUS.md` §1.2c.  When `p_min(M) ≥ 29` the divisors of `N = Mq` below 26 are just
`{1}`, so `Σ(N)` has **no fringe at all** and the coverage route of Regime I is unavailable
(counterexample: `verification/gap5/admissible_large_pmin.py`).  The tool is the
**complement trick** (Lemma 4, `PROOF_STATUS.md` §1.1):

```
E(N) = σ(N) − 2N = 2M − d(q+1) = M + ( cap M − d·q ),        cap M = σ(M) − M = M − d .
```

If `cap M − d·q` is a sum of distinct proper divisors of `M`, then `E(N)` is a sum of distinct
proper divisors of `N = Mq` (add the divisor `M`, which is proper because `q ≥ 2`).
`Erdos470.Fringe.excess_decomp` supplies the identity; this module proves the *combinatorial*
half:

* `Sumset.extend`   — the coverage-extension lemma.  **The condition is `K + d ≤ W + 1`, not
  `d ≤ W + 1`**: the weaker, widely-mistaken version is false — `Σ{1,3,9}` covers `[1,4]`, yet
  adding `5` (with `5 ≤ 4+1`) leaves `7` uncovered.
* `Sumset.complete` — the complete-sequence criterion (the Stewart–Sierpiński mechanism).
* `Sumset.compl`    — complementation: `t ∈ Σ(S) ⟹ (∑ S) − t ∈ Σ(S)`.  This turns the
  Regime-II target `cap M − d·q ∈ Σ(M)` into the equivalent `d·q ∈ Σ(M)`: a question about a
  *small* number instead of a large one.

What remains is arithmetic, not combinatorial: the subset sums of the proper divisors of `M`
must contain a centre interval `[A, cap M − A]` with `A` small compared to `d·q`.  That single
statement is `centre_hypothesis`, the one `sorry` of this module.
-/
namespace Erdos470

open Finset

/-- `Sumset S` = the set of sums of *sub*-finsets of `S`. -/
def Sumset (S : Finset ℕ) : Set ℕ := {n | ∃ T : Finset ℕ, T ⊆ S ∧ (∑ t ∈ T, t) = n}

/-- `asum a n = a 0 + … + a (n−1)`. -/
def asum (a : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range n).sum fun j => a j

theorem Sumset.zero (S : Finset ℕ) : (0 : ℕ) ∈ Sumset S := by
  simp only [Sumset, Set.mem_setOf_eq]
  exact ⟨∅, Finset.empty_subset S, by simp⟩

theorem Sumset.single {S : Finset ℕ} {e : ℕ} (h : e ∈ S) : e ∈ Sumset S := by
  simp only [Sumset, Set.mem_setOf_eq]
  exact ⟨{e}, Finset.singleton_subset_iff.mpr h, by simp⟩

theorem Sumset.mono {S T : Finset ℕ} (h : S ⊆ T) : Sumset S ⊆ Sumset T := by
  intro n hn
  simp only [Sumset, Set.mem_setOf_eq] at hn ⊢
  obtain ⟨U, hU, hsum⟩ := hn
  exact ⟨U, hU.trans h, hsum⟩

/-- **Adding a fresh divisor.**  If `[K,W] ⊆ Σ(S)`, `d ∉ S` and `K + d ≤ W + 1`, then
`[K, W+d] ⊆ Σ(S ∪ {d})`. -/
theorem Sumset.extend {S : Finset ℕ} {K W d : ℕ} (hK : Set.Icc K W ⊆ Sumset S)
    (hd : d ∉ S) (hfit : K + d ≤ W + 1) :
    Set.Icc K (W + d) ⊆ Sumset (insert d S) := by
  intro x hx
  have hx1 : K ≤ x := hx.1
  have hx2 : x ≤ W + d := hx.2
  by_cases hxw : x ≤ W
  · exact Sumset.mono (fun e he => Finset.mem_insert_of_mem he) (hK ⟨hx1, hxw⟩)
  · have hKdx : K + d ≤ x := by omega
    have hxd : K ≤ x - d := by omega
    have hdx : x - d ≤ W := by omega
    have hmem : x - d ∈ Sumset S := hK ⟨hxd, hdx⟩
    simp only [Sumset, Set.mem_setOf_eq] at hmem ⊢
    obtain ⟨U, hU, hU_sum⟩ := hmem
    refine ⟨insert d U, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_insert] at he
      rcases he with heq | he
      · rw [heq]; exact Finset.mem_insert_self d S
      · exact Finset.mem_insert_of_mem (hU he)
    rw [Finset.sum_insert (fun hmemU => hd (hU hmemU))]
    omega

/-- **Complete-sequence criterion.**  Let `a : ℕ → ℕ` be strictly increasing.  If the subset sums
of `a 0, …, a i₀` cover `[a i₀, ∑_{j ≤ i₀} a j]`, and each later term `a m` fits into the
interval covered before it (`a m + a i₀ ≤ 1 + ∑_{j < m} a j`), then the subset sums of
`a 0, …, a (n−1)` cover `[a i₀, ∑_{j < n} a j]`. -/
theorem Sumset.complete (ha : StrictMono a) :
    ∀ n : ℕ, ∀ i₀ : ℕ, i₀ < n →
      (Set.Icc (a i₀) (asum a (i₀ + 1)) ⊆ Sumset ((Finset.range (i₀ + 1)).image a)) →
      (∀ m : ℕ, i₀ < m → m < n → a m + a i₀ ≤ asum a m + 1) →
      Set.Icc (a i₀) (asum a n) ⊆ Sumset ((Finset.range n).image a) := by
  intro n
  induction n with
  | zero =>
    intro i₀ h; omega
  | succ k ih =>
    intro i₀ h₀ hs hstep
    by_cases hik : i₀ < k
    · have hprev : Set.Icc (a i₀) (asum a k) ⊆ Sumset ((Finset.range k).image a) := by
        refine ih i₀ hik ?_ ?_
        · simpa [asum] using hs
        · intro m hm hmk; exact hstep m hm (by omega)
      have hnotmem : a k ∉ (Finset.range k).image a := by
        intro hmem
        obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hmem
        have hj' : j < k := Finset.mem_range.mp hj
        have hjk' : j = k := ha.injective hjk
        omega
      have hstepk : a k + a i₀ ≤ asum a k + 1 := by
        have h := hstep k (by omega) (by omega)
        simpa [asum] using h
      have hfit : a i₀ + a k ≤ asum a k + 1 := by omega
      have hcover : Set.Icc (a i₀) (asum a k + a k) ⊆
          Sumset (insert (a k) ((Finset.range k).image a)) :=
        Sumset.extend hprev hnotmem hfit
      have hstep1 : (Finset.range (k + 1)).image a = insert (a k) ((Finset.range k).image a) := by
        have hrng : Finset.range (k + 1) = insert k (Finset.range k) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_range]; omega
        rw [hrng]; exact Finset.image_insert a k _
      rw [← hstep1] at hcover
      rintro x hx
      refine hcover ⟨hx.1, ?_⟩
      have hasum : asum a (k + 1) = asum a k + a k := by
        simp only [asum, Finset.sum_range_succ]
      exact hx.2.trans_eq hasum
    · have hieq : i₀ = k := by omega
      simpa [hieq, asum] using hs

/-- **Complementation.**  `t` is a subset sum of `S` iff `(∑ S) − t` is (take the complement of
the witnessing subfinset). -/
theorem Sumset.compl {S : Finset ℕ} {t : ℕ} (ht : t ∈ Sumset S) : (∑ s ∈ S, s) - t ∈ Sumset S := by
  simp only [Sumset, Set.mem_setOf_eq] at ht ⊢
  obtain ⟨U, hU, hU_sum⟩ := ht
  refine ⟨S \ U, Finset.sdiff_subset, ?_⟩
  have hsd := Finset.sum_sdiff (f := fun x : ℕ => x) hU
  omega

theorem Sumset.compl_iff {S : Finset ℕ} {t : ℕ} (ht : t ≤ (∑ s ∈ S, s)) :
    t ∈ Sumset S ↔ (∑ s ∈ S, s) - t ∈ Sumset S :=
  ⟨Sumset.compl, fun h => by
    have h2 : (∑ s ∈ S, s) - ((∑ s ∈ S, s) - t) ∈ Sumset S := Sumset.compl h
    simp only [Sumset, Set.mem_setOf_eq] at h2 ⊢
    obtain ⟨U, hU, hU_sum⟩ := h2
    refine ⟨U, hU, ?_⟩
    omega⟩

/-- `dnat M` = the deficiency `2M − σ(M)` as a natural number (it is `0` unless `M` is
deficient).  `Int.toNat`-based so that casting is automatic. -/
def dnat (M : ℕ) : ℕ := (deficiency M).toNat

/-- For a deficient `M`, `dnat M` is exactly the integer deficiency. -/
theorem dnat_cast (M : ℕ) (h : (deficiency M : ℤ) > 0) : (dnat M : ℤ) = deficiency M := by
  unfold dnat
  omega

/-!
## The Regime-II statement

Everything but the last hypotheses is proved; `centre_hypothesis` is the arithmetic heart of
Regime II and is the *only* `sorry` of this module.
-/

/-- **The arithmetic heart of Regime II (OPEN, `E ≥ M` branch).**  For `M > 1` odd and
deficient, with `p_min(M) ≥ 29`, `I(M) > 2 − 2/(p_max(M)+1)` (equivalently: `M` is admissible
for some prime `q > p_max(M)`), and `d·q ≤ cap M` (equivalently `E(Mq) ≥ M`, the complement
trick range), the subset sums of the proper divisors of `M` contain a centre interval
`[A, cap M − A]` for some `A` with `A ≤ d·q` and `A ≤ cap M − d·q`.

The index hypothesis forces `M` to have very many distinct prime factors — enough for the
complete-sequence condition `a m + a i₀ ≤ 1 + ∑_{j<m} a j` of `Sumset.complete` to start — which
is the Regime-II analogue of the divisor-density lemma (R) of Regime I.  Unlike Regime I a
*uniformly small* `A` is not expected; `A ≈ p_min(M)²` suffices in all tested cases.

**Correction (wave-1 swarm, `reduction.md` §5):** the `d·q ≤ cap M` hypothesis is essential.
Without it the statement is FALSE: the squarefree product of 353 primes `≥ 29` (largest
`2971`) with `q = 2999` satisfies `2q/(q+1) < I(M) < 2 − 1/(q+1) < 2` (exact rational check),
so `d·q > cap M`, but then `A ≤ cap M − d·q = 0` in `ℕ` forces `A = 0`, while
`2 ∉ Σ(M.properDivisors)` (proper divisors are `1` and `≥ 29`).  The `E(Mq) < M` leaf is a
separate open target (reduction target T4), not part of this statement.

**Correction 2 (2026-12-26, wave-1 #04, compiled `centre_A_ge_29` in
`CentreNecessity.lean`):** even on the `E ≥ M` branch, `cap M − d·q ≥ 29` is necessary: any
valid `A` satisfies `A ≥ 29` (subset sums of the proper divisors below `29` are only `0, 1`),
so `cap M − d·q < 29` (the `|t| < A` leaf, `t = cap M − d·q`) admits no witness.  Hypothesis
`ht` added; that leaf belongs with T4/tiny.

**Correction 3 (2026-12-26, wave-3 #02):** `ht` strengthened to `88 ≤ cap M − d·q`: universally
for `p_min(M) ≥ 29`, `87 ∉ Σ(M.properDivisors)` (subset sums `< 88` are `0, 1` and `1 + p`,
`p + p'` with distinct prime divisors — `87` unattainable; math proof in
`wave3_02_seed.md` Lemma 3), so any witness has `A ≥ 88`.  The `t < 88` leaf is part of the
open boundary window (freak-leaf existence over all admissible `M` open; 0 hits in 48-core
**⚠ AUDIT 2026-12-27: WARNING: statement is (conditionally) FALSE on GEND instances (ht88 form; wave13#03 Thm F1/F2, conditional on odd almost-perfect U) and remains sorried. Repaired forms: Final.w13CentreTopJ' + mixed GEND leaf (pending). Do not rely on this form.**
search). -/
theorem centre_hypothesis (M q : ℕ) (hM1 : 1 < M) (hM : Odd M)
    (hd : 0 < deficiency M) (hmin : ∀ p, p.Prime → p ∣ M → 29 ≤ p) (hq : q.Prime)
    (hadm : (2 * q : ℚ) / (q + 1) < I M) (hE : dnat M * q ≤ cap M)
    (ht : 88 ≤ cap M - dnat M * q) :
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q := by
  sorry

/-- **Regime II: the Main Lemma, given `centre_hypothesis`.**  Let `M > 1` be odd, deficient
(`d = dnat M > 0`), and let `q` be a prime not dividing `M`.  Assume the subset sums of the
proper divisors of `M` cover the centre interval `[A, cap M − A]`, and that the leftover
`cap M − d·q` of the complement trick lies in that interval.  Then `N = M·q` is
**pseudoperfect**: `E(N) = σ(N) − 2N` is a sum of distinct proper divisors of `N`.

By `Sumset.compl_iff` the last two hypotheses may equivalently be stated as `d·q ∈ Σ(M)` with
`A ≤ d·q` and `d·q + A ≤ cap M`. -/
theorem RegimeII_mainLemma {M q : ℕ} (hM1 : 1 < M) (hq : q.Prime) (hq1 : ¬ (q ∣ M))
    (hq2 : 2 ≤ q) (hd : 0 < dnat M)
    (A : ℕ) (hc : Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors)
    (hlow : dnat M * q ≤ cap M) (hA : A ≤ cap M - dnat M * q)
    (hA' : cap M - dnat M * q ≤ cap M - A) :
    ∃ T : Finset ℕ, T ⊆ (M * q).properDivisors ∧
      (∑ t ∈ T, (t : ℤ)) = (sigma (M * q) : ℤ) - 2 * (M * q : ℕ) := by
  -- Step 0: `M` deficient, so `dnat M` is the integer deficiency.
  have hdef : (deficiency M : ℤ) > 0 := by
    have h1 : (0 : ℤ) < (dnat M : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt hd
    unfold dnat at h1
    omega
  have hdZ : (dnat M : ℤ) = deficiency M := dnat_cast M hdef
  -- Step 1: the excess identity, `E(N) = 2M − d(q+1) = M + (cap M − d·q)`.
  obtain ⟨hE1, hE2⟩ := excess_decomp M q hq hq1
  -- Step 2: the leftover `cap M − d·q` is a subset sum of the proper divisors of M.
  have hmem0 : cap M - dnat M * q ∈ Sumset M.properDivisors := hc ⟨hA, hA'⟩
  simp only [Sumset, Set.mem_setOf_eq] at hmem0
  obtain ⟨S, hS, hS_sum⟩ := hmem0
  -- Step 3: the complement trick; `insert M S` consists of proper divisors of M*q.
  refine ⟨insert M S, ?_, ?_⟩
  · have hMq : M < M * q := by
      have h2 : M * 2 ≤ M * q := by
        have h := Nat.mul_le_mul hq2 (le_refl M)
        simpa [Nat.mul_comm] using h
      have h3 : M < M + M := by omega
      have h4 : M + M = M * 2 := by omega
      omega
    intro e he
    rw [Finset.mem_insert] at he
    rcases he with heq | he
    · rw [heq]
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.dvd_mul_right M q, hMq⟩
    · rw [Nat.mem_properDivisors]
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hS he)
      exact ⟨Nat.dvd_trans hdvd (Nat.dvd_mul_right M q), by omega⟩  -- `e < M ≤ M*q`
  · have hMnotS : M ∉ S := fun hmemS => absurd hmemS (by simpa using hS hmemS)
    rw [Finset.sum_insert hMnotS]
    have hcast : (∑ t ∈ S, (t : ℤ)) = (cap M : ℤ) - (dnat M : ℤ) * q := by
      have hcast' : ((∑ t ∈ S, t : ℕ) : ℤ) = ∑ t ∈ S, (t : ℤ) := by push_cast; rfl
      rw [← hcast', hS_sum, Nat.cast_sub (m := dnat M * q) (n := cap M) hlow]
      push_cast
      ring
    rw [hcast, hdZ]
    linarith [hE1, hE2]

end Erdos470
