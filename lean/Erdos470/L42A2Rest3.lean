import Erdos470.Qprime
import Erdos470.Fringe
import Mathlib.Tactic.LinearCombination

/-!
Wave-10 W10-F scratch: q-prime a>=2 cells.
- (B) a>=3, omega(n)>=3 fmin-window closures: m=4 pmin=7 (p2<=29 all a>=3,
  p2=31,37 for a>=4, p2=41,43 for a>=5, p2=47 for a>=6), m=4 pmin=11 p2=13,
  m=7 pmin=7 p2=11 (a>=3). RE exponent lower bounds (alpha>=emin) are
  hypotheses (paper step from MasterEq.re_sigma_not_dvd +
  L42Bal2.even_of_sigma_prime_pow_not_dvd_three /
  ne_two_of_sigma_prime_pow_not_dvd_three, as in wave8_05).
- (A) a=2,m=4,pmin=7,q2=19, p3<=139 slice (omega>=3, in particular omega>=5).
- (C) (7,4) f=2 min-descent divisibility bound.
All proved, no sorry/admit/native_decide/custom axiom.
-/
namespace Erdos470

/-- `fmin(p,e) >= 0` in ℚ. -/
theorem w1005_fmin_nonneg {p e : ℕ} (hp : p.Prime) :
    0 ≤ ((p : ℚ) ^ (e + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e) := by
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ (e + 1) := by
    calc (1 : ℚ) = 1 ^ (e + 1) := by simp
      _ ≤ (p : ℚ) ^ (e + 1) := pow_le_pow_left₀ (by norm_num) hp1 _
  apply div_nonneg (by linarith)
  exact mul_nonneg (by linarith) (by positivity)

/-- Monotonicity of `I(p^α)` in `α`: for `e ≤ α`,
`fmin(p,e) := σ(p^e)/p^e ≤ σ(p^α)/p^α` (ℚ). -/
theorem w1005_fmin_ge {p α e : ℕ} (hp : p.Prime) (hα : e ≤ α) :
    ((p : ℚ) ^ (e + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e)
      ≤ (sigma (p ^ α) : ℚ) / ((p : ℚ) ^ α) := by
  have hp2Z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hgeom := prime_pow_sigma_mul hp α
  have hpowZ : (p : ℤ) ^ e ≤ (p : ℤ) ^ α :=
    pow_le_pow_right₀ (by linarith) hα
  have hexp : (p : ℤ) ^ (e + 1) * (p : ℤ) ^ α = (p : ℤ) ^ e * (p : ℤ) ^ (α + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have h1 : ((p : ℤ) - 1) * (p : ℤ) ^ e * (sigma (p ^ α) : ℤ)
      = (p : ℤ) ^ e * ((p : ℤ) ^ (α + 1) - 1) := by
    linear_combination ((p : ℤ) ^ e) * hgeom
  have hdiff : (p : ℤ) ^ e * ((p : ℤ) ^ (α + 1) - 1)
      - ((p : ℤ) ^ (e + 1) - 1) * (p : ℤ) ^ α = (p : ℤ) ^ α - (p : ℤ) ^ e := by
    linear_combination -hexp
  have hintZ : ((p : ℤ) ^ (e + 1) - 1) * (p : ℤ) ^ α
      ≤ ((p : ℤ) - 1) * (p : ℤ) ^ e * (sigma (p ^ α) : ℤ) := by
    rw [h1]; linarith [hdiff, hpowZ]
  have hintQ : ((p : ℚ) ^ (e + 1) - 1) * (p : ℚ) ^ α
      ≤ ((p : ℚ) - 1) * (p : ℚ) ^ e * (sigma (p ^ α) : ℚ) := by
    have hcast : ((((p : ℤ) ^ (e + 1) - 1) * (p : ℤ) ^ α : ℤ) : ℚ)
        ≤ ((((p : ℤ) - 1) * (p : ℤ) ^ e * (sigma (p ^ α) : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast hintZ
    push_cast at hcast
    linarith [hcast]
  have hp1Q : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have hp2Q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hb : (0 : ℚ) < ((p : ℚ) - 1) * (p : ℚ) ^ e :=
    mul_pos (by linarith) (by positivity)
  have hd : (0 : ℚ) < (p : ℚ) ^ α := by positivity
  rw [div_le_div_iff₀ hb hd]
  linarith [hintQ]

/-- `1 ≤ I(C)` for `C > 0`. -/
theorem w1005_one_le_index {C : ℕ} (hC : 0 < C) :
    (1 : ℚ) ≤ (sigma C : ℚ) / (C : ℚ) := by
  have hCposQ : (0 : ℚ) < (C : ℚ) := by exact_mod_cast hC
  rw [le_div_iff₀ hCposQ]
  have hcast : (C : ℚ) ≤ (sigma C : ℚ) := by exact_mod_cast sigma_ge_self C
  linarith

/-- Coprime split of the index: `I(p^α * C) = I(p^α) * I(C)`. -/
theorem w1005_index_eq_split {n C p α : ℕ} (hp : p.Prime) (hC : 0 < C)
    (hcop : Nat.Coprime (p ^ α) C) (hn : n = p ^ α * C) :
    (sigma n : ℚ) / (n : ℚ)
      = ((sigma (p ^ α) : ℚ) / ((p : ℚ) ^ α)) * ((sigma C : ℚ) / (C : ℚ)) := by
  have hsig : sigma n = sigma (p ^ α) * sigma C := by
    rw [hn, sigma_mul_of_coprime hcop]
  have hnQ : (n : ℚ) = (p : ℚ) ^ α * (C : ℚ) := by
    rw [hn]; push_cast; ring
  rw [hsig, hnQ, div_mul_div_comm, Nat.cast_mul]

/-- Two-prime fmin lower bound (with the complementary index kept):
`fmin(p,e1) * fmin(q,e2) * I(C) ≤ I(n)`. -/
theorem w1005_index_ge_two_split_aux {n C p q α β e1 e2 : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hcop1 : Nat.Coprime (p ^ α) (q ^ β * C)) (hcop2 : Nat.Coprime (q ^ β) C)
    (hn : n = p ^ α * (q ^ β * C)) (hα : e1 ≤ α) (hβ : e2 ≤ β) (hC : 0 < C) :
    (((p : ℚ) ^ (e1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e1))
      * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2))
      * ((sigma C : ℚ) / (C : ℚ))
    ≤ (sigma n : ℚ) / (n : ℚ) := by
  have hqCpos : 0 < q ^ β * C := Nat.mul_pos (pow_pos hq.pos _) hC
  have hEq1 := w1005_index_eq_split hp hqCpos hcop1 hn
  have hEq2 := w1005_index_eq_split hq hC hcop2 rfl
  have hFp := w1005_fmin_ge hp hα
  have hFq := w1005_fmin_ge hq hβ
  have hFp0 := w1005_fmin_nonneg hp (e := e1)
  have hFq0 := w1005_fmin_nonneg hq (e := e2)
  have hIC1 := w1005_one_le_index hC
  have hIC0 : (0 : ℚ) ≤ (sigma C : ℚ) / (C : ℚ) := by linarith
  have hIp0 : (0 : ℚ) ≤ (sigma (p ^ α) : ℚ) / ((p : ℚ) ^ α) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hIq0 : (0 : ℚ) ≤ (sigma (q ^ β) : ℚ) / ((q : ℚ) ^ β) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  calc (((p : ℚ) ^ (e1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e1))
        * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2))
        * ((sigma C : ℚ) / (C : ℚ))
      ≤ ((sigma (p ^ α) : ℚ) / ((p : ℚ) ^ α))
        * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2))
        * ((sigma C : ℚ) / (C : ℚ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFp hFq0) hIC0
    _ ≤ ((sigma (p ^ α) : ℚ) / ((p : ℚ) ^ α))
        * ((sigma (q ^ β) : ℚ) / ((q : ℚ) ^ β)) * ((sigma C : ℚ) / (C : ℚ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFq hIp0) hIC0
    _ = ((sigma (p ^ α) : ℚ) / ((p : ℚ) ^ α))
        * (((sigma (q ^ β) : ℚ) / ((q : ℚ) ^ β)) * ((sigma C : ℚ) / (C : ℚ))) := by ring
    _ = (sigma n : ℚ) / (n : ℚ) := by rw [hEq1, hEq2]

/-- Three-prime fmin lower bound (with complementary index kept). -/
theorem w1005_index_ge_three_split_aux {n C p q s α β γ e1 e2 e3 : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hcop1 : Nat.Coprime (p ^ α) (q ^ β * (s ^ γ * C)))
    (hcop2 : Nat.Coprime (q ^ β) (s ^ γ * C)) (hcop3 : Nat.Coprime (s ^ γ) C)
    (hn : n = p ^ α * (q ^ β * (s ^ γ * C)))
    (hα : e1 ≤ α) (hβ : e2 ≤ β) (hγ : e3 ≤ γ) (hC : 0 < C) :
    (((p : ℚ) ^ (e1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e1))
      * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2))
      * (((s : ℚ) ^ (e3 + 1) - 1) / (((s : ℚ) - 1) * (s : ℚ) ^ e3))
      * ((sigma C : ℚ) / (C : ℚ))
    ≤ (sigma n : ℚ) / (n : ℚ) := by
  have hsCpos : 0 < s ^ γ * C := Nat.mul_pos (pow_pos hs.pos _) hC
  have hqCpos : 0 < q ^ β * (s ^ γ * C) := Nat.mul_pos (pow_pos hq.pos _) hsCpos
  have htwo := w1005_index_ge_two_split_aux hp hq hcop1 hcop2 hn hα hβ hsCpos
  have hEq3 := w1005_index_eq_split hs hC hcop3 rfl
  have hFs := w1005_fmin_ge hs hγ
  have hFq0 := w1005_fmin_nonneg hq (e := e2)
  have hFp0 := w1005_fmin_nonneg hp (e := e1)
  have hFs0 := w1005_fmin_nonneg hs (e := e3)
  have hIC1 := w1005_one_le_index hC
  have hIC0 : (0 : ℚ) ≤ (sigma C : ℚ) / (C : ℚ) := by linarith
  have hmid : (((s : ℚ) ^ (e3 + 1) - 1) / (((s : ℚ) - 1) * (s : ℚ) ^ e3))
        * ((sigma C : ℚ) / (C : ℚ))
      ≤ (sigma (s ^ γ * C) : ℚ) / ((s ^ γ * C : ℕ) : ℚ) := by
    rw [hEq3]
    exact mul_le_mul_of_nonneg_right hFs hIC0
  calc (((p : ℚ) ^ (e1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e1))
        * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2))
        * (((s : ℚ) ^ (e3 + 1) - 1) / (((s : ℚ) - 1) * (s : ℚ) ^ e3))
        * ((sigma C : ℚ) / (C : ℚ))
      = (((p : ℚ) ^ (e1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e1))
        * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2))
        * ((((s : ℚ) ^ (e3 + 1) - 1) / (((s : ℚ) - 1) * (s : ℚ) ^ e3))
          * ((sigma C : ℚ) / (C : ℚ))) := by ring
    _ ≤ (((p : ℚ) ^ (e1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e1))
        * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2))
        * ((sigma (s ^ γ * C) : ℚ) / ((s ^ γ * C : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left hmid (mul_nonneg hFp0 hFq0)
    _ ≤ (sigma n : ℚ) / (n : ℚ) := htwo

/-- `3^t0 ≤ 3^a` for `t0 ≤ a` (helper for instantiations). -/
theorem w1005_three_pow_ge {a a0 : ℕ} (h : a0 ≤ a) : 3 ^ a0 ≤ 3 ^ a :=
  pow_le_pow_right₀ (by norm_num) h

/-- `s0 ≤ σ(3^a)` from `t0 ≤ 3^a` and `2*s0 = 3*t0 - 1`. -/
theorem w1005_sigma_ge_of_pow_ge {a t0 s0 : ℕ} (ht : t0 ≤ 3 ^ a)
    (h2s0 : 2 * s0 = 3 * t0 - 1) : s0 ≤ sigma (3 ^ a) := by
  have h := sigma_three_pow_two_mul_nat a
  rw [pow_succ] at h
  omega

/-- **Generic window upper bound.** For `QuasiMiss (3^a*n) r m`, `r ≤ 11`,
`n ≥ nmin`, `t0 ≤ 3^a`, `s0 ≤ σ(3^a)`, `Q ≤ m*s0` and the cross inequality
`Q*(2m-1)*3^a ≤ P*m*σ(3^a)`:
`I(n) ≤ P/Q + 11/(Q*nmin)` (ℚ). -/
theorem w1005_index_le_gen {a n r m P Q s0 t0 nmin : ℕ}
    (hm : 1 ≤ m) (hQ : 0 < Q) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r m) (hr : r ≤ 11)
    (ht : t0 ≤ 3 ^ a) (hs : s0 ≤ sigma (3 ^ a)) (hQle : Q ≤ m * s0)
    (hcross : Q * ((2 * m - 1) * 3 ^ a) ≤ P * (m * sigma (3 ^ a)))
    (hnmin : nmin ≤ n) (hnpos : 0 < n) (hnminpos : 0 < nmin) :
    (sigma n : ℚ) / (n : ℚ) ≤ (P : ℚ) / (Q : ℚ) + 11 / ((Q : ℚ) * (nmin : ℚ)) := by
  obtain ⟨hMne, heq⟩ := h
  have hcop : Nat.Coprime (3 ^ a) n :=
    Nat.Coprime.pow_left a (coprime_of_prime_not_dvd Nat.prime_three hn3)
  have hsig : sigma (3 ^ a * n) = sigma (3 ^ a) * sigma n :=
    sigma_mul_of_coprime hcop
  rw [hsig] at heq
  set t : ℕ := 3 ^ a with ht_def
  set s : ℕ := sigma (3 ^ a) with hs_def
  have hsposN : 0 < s := sigma_pos _ (by positivity)
  have hQle_ms : Q ≤ m * s := le_trans hQle (Nat.mul_le_mul_left m hs)
  have hcrossQ : (Q : ℚ) * ((((2 * m - 1 : ℕ) : ℚ)) * (t : ℚ))
      ≤ (P : ℚ) * ((m : ℚ) * (s : ℚ)) := by
    have hcast : ((Q * ((2 * m - 1) * t) : ℕ) : ℚ)
        ≤ ((P * (m * s) : ℕ) : ℚ) := by exact_mod_cast hcross
    push_cast at hcast
    linarith [hcast]
  have hmasterQ : ((m : ℚ) * (s : ℚ)) * (sigma n : ℚ)
      = ((((2 * m - 1 : ℕ) : ℚ)) * (t : ℚ)) * (n : ℚ) + (r : ℚ) := by
    have hcast : (((m * (s * sigma n)) : ℕ) : ℚ)
        = ((((2 * m - 1) * (t * n) + r) : ℕ) : ℚ) := by exact_mod_cast heq
    push_cast at hcast
    linarith [hcast]
  have hrQ : (r : ℚ) ≤ 11 := by exact_mod_cast hr
  have hnQ : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hQleQ : (Q : ℚ) ≤ (m : ℚ) * (s : ℚ) := by exact_mod_cast hQle_ms
  have hQr : (r : ℚ) * (Q : ℚ) ≤ 11 * ((m : ℚ) * (s : ℚ)) :=
    mul_le_mul hrQ hQleQ (by positivity) (by norm_num)
  have hmasterQ' : (Q : ℚ) * (((m : ℚ) * (s : ℚ)) * (sigma n : ℚ))
      = (Q : ℚ) * (((((2 * m - 1 : ℕ) : ℚ)) * (t : ℚ)) * (n : ℚ) + (r : ℚ)) :=
    congrArg (fun x : ℚ => (Q : ℚ) * x) hmasterQ
  have hstep : (Q : ℚ) * ((((2 * m - 1 : ℕ) : ℚ)) * (t : ℚ)) * (n : ℚ)
      ≤ (P : ℚ) * ((m : ℚ) * (s : ℚ)) * (n : ℚ) :=
    mul_le_mul_of_nonneg_right hcrossQ hnQ
  have key : (Q : ℚ) * (sigma n : ℚ) ≤ (P : ℚ) * (n : ℚ) + 11 := by
    have hmspos : (0 : ℚ) < (m : ℚ) * (s : ℚ) := by
      have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
      have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hsposN
      exact mul_pos hmpos hspos
    have hle1 : ((m : ℚ) * (s : ℚ)) * ((Q : ℚ) * (sigma n : ℚ))
        ≤ ((m : ℚ) * (s : ℚ)) * ((P : ℚ) * (n : ℚ) + 11) := by
      nlinarith [hmasterQ', hstep, hQr]
    exact le_of_mul_le_mul_left hle1 hmspos
  have hQposQ : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
  have hnminQ : (nmin : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnmin
  have hnminposQ : (0 : ℚ) < (nmin : ℚ) := by exact_mod_cast hnminpos
  have hnposQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
  have hdiv2 : (sigma n : ℚ) ≤ ((P : ℚ) / (Q : ℚ)) * (n : ℚ) + 11 / (Q : ℚ) := by
    have hQne : (Q : ℚ) ≠ 0 := ne_of_gt hQposQ
    have heq2 : ((P : ℚ) / (Q : ℚ)) * (n : ℚ) + 11 / (Q : ℚ)
        = ((P : ℚ) * (n : ℚ) + 11) / (Q : ℚ) := by field_simp
    rw [heq2, le_div_iff₀ hQposQ]
    linarith [key]
  have h11 : (11 : ℚ) / (Q : ℚ) ≤ (n : ℚ) * (11 / ((Q : ℚ) * (nmin : ℚ))) := by
    have hQnmin : (0 : ℚ) < (Q : ℚ) * (nmin : ℚ) := mul_pos hQposQ hnminposQ
    have heq3 : (n : ℚ) * (11 / ((Q : ℚ) * (nmin : ℚ)))
        = (11 * (n : ℚ)) / ((Q : ℚ) * (nmin : ℚ)) := by ring
    rw [heq3, div_le_div_iff₀ hQposQ hQnmin]
    have hprod : (Q : ℚ) * (nmin : ℚ) ≤ (Q : ℚ) * (n : ℚ) :=
      mul_le_mul_of_nonneg_left hnminQ hQposQ.le
    nlinarith [hprod]
  rw [div_le_iff₀ hnposQ]
  push_cast
  nlinarith [hdiv2, h11]

/-- **Generic two-prime cell closure.** Window (generic) vs two-prime fmin
lower bound: contradictory under the explicit constant inequality `hconst`. -/
theorem w1005_cell_false {a n r m p q α β C e1 e2 P Q nmin s0 t0 : ℕ}
    (hm : 1 ≤ m) (hQ : 0 < Q) (hp : p.Prime) (hq : q.Prime)
    (hn3 : ¬ (3 ∣ n)) (h : QuasiMiss (3 ^ a * n) r m) (hr : r ≤ 11)
    (ht : t0 ≤ 3 ^ a) (hs : s0 ≤ sigma (3 ^ a)) (hQle : Q ≤ m * s0)
    (hcross : Q * ((2 * m - 1) * 3 ^ a) ≤ P * (m * sigma (3 ^ a)))
    (hnmin : nmin ≤ n) (hnpos : 0 < n) (hnminpos : 0 < nmin)
    (hcop1 : Nat.Coprime (p ^ α) (q ^ β * C)) (hcop2 : Nat.Coprime (q ^ β) C)
    (hn : n = p ^ α * (q ^ β * C)) (hα : e1 ≤ α) (hβ : e2 ≤ β) (hC : 0 < C)
    (hconst : (P : ℚ) / (Q : ℚ) + 11 / ((Q : ℚ) * (nmin : ℚ))
      < (((p : ℚ) ^ (e1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e1))
        * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2))) :
    False := by
  have haux := w1005_index_ge_two_split_aux hp hq hcop1 hcop2 hn hα hβ hC
  have hIC1 := w1005_one_le_index hC
  have hprod0 : (0 : ℚ) ≤ (((p : ℚ) ^ (e1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e1))
      * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2)) :=
    mul_nonneg (w1005_fmin_nonneg hp) (w1005_fmin_nonneg hq)
  have hge : (((p : ℚ) ^ (e1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e1))
        * (((q : ℚ) ^ (e2 + 1) - 1) / (((q : ℚ) - 1) * (q : ℚ) ^ e2))
      ≤ (sigma n : ℚ) / (n : ℚ) :=
    le_trans (le_mul_of_one_le_right hprod0 hIC1) haux
  have hle := w1005_index_le_gen hm hQ hn3 h hr ht hs hQle hcross hnmin hnpos hnminpos
  linarith [hge, hle, hconst]

-- ===== (B) m=4, a>=3, pmin=7 slices =====

theorem w1005_cell_m4_a3_p11_false {a n r α β C : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 1001 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (11 ^ β * C)) (hcop2 : Nat.Coprime (11 ^ β) C)
    (hn : n = 7 ^ α * (11 ^ β * C)) (hα : 1 ≤ α) (hβ : 2 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 11) (e1 := 1) (e2 := 2)
    (P := 189) (Q := 160) (nmin := 1001) (s0 := 40) (t0 := 27)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

theorem w1005_cell_m4_a3_p13_false {a n r α β C : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 1547 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (13 ^ β * C)) (hcop2 : Nat.Coprime (13 ^ β) C)
    (hn : n = 7 ^ α * (13 ^ β * C)) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 13) (e1 := 1) (e2 := 1)
    (P := 189) (Q := 160) (nmin := 1547) (s0 := 40) (t0 := 27)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

theorem w1005_cell_m4_a3_p17_false {a n r α β C : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 2261 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (17 ^ β * C)) (hcop2 : Nat.Coprime (17 ^ β) C)
    (hn : n = 7 ^ α * (17 ^ β * C)) (hα : 1 ≤ α) (hβ : 2 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 17) (e1 := 1) (e2 := 2)
    (P := 189) (Q := 160) (nmin := 2261) (s0 := 40) (t0 := 27)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

theorem w1005_cell_m4_a3_p19_false {a n r α β C : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 3059 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (19 ^ β * C)) (hcop2 : Nat.Coprime (19 ^ β) C)
    (hn : n = 7 ^ α * (19 ^ β * C)) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 19) (e1 := 1) (e2 := 1)
    (P := 189) (Q := 160) (nmin := 3059) (s0 := 40) (t0 := 27)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

theorem w1005_cell_m4_a3_p23_false {a n r α β C : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 4669 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (23 ^ β * C)) (hcop2 : Nat.Coprime (23 ^ β) C)
    (hn : n = 7 ^ α * (23 ^ β * C)) (hα : 1 ≤ α) (hβ : 2 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 23) (e1 := 1) (e2 := 2)
    (P := 189) (Q := 160) (nmin := 4669) (s0 := 40) (t0 := 27)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

theorem w1005_cell_m4_a3_p29_false {a n r α β C : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 6293 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (29 ^ β * C)) (hcop2 : Nat.Coprime (29 ^ β) C)
    (hn : n = 7 ^ α * (29 ^ β * C)) (hα : 1 ≤ α) (hβ : 2 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 29) (e1 := 1) (e2 := 2)
    (P := 189) (Q := 160) (nmin := 6293) (s0 := 40) (t0 := 27)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

-- ===== (B) m=4, a>=4, p2=31,37 =====

theorem w1005_cell_m4_a4_p31_false {a n r α β C : ℕ} (ha : 4 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 8029 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (31 ^ β * C)) (hcop2 : Nat.Coprime (31 ^ β) C)
    (hn : n = 7 ^ α * (31 ^ β * C)) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 31) (e1 := 1) (e2 := 1)
    (P := 567) (Q := 484) (nmin := 8029) (s0 := 121) (t0 := 81)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

theorem w1005_cell_m4_a4_p37_false {a n r α β C : ℕ} (ha : 4 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 10619 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (37 ^ β * C)) (hcop2 : Nat.Coprime (37 ^ β) C)
    (hn : n = 7 ^ α * (37 ^ β * C)) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 37) (e1 := 1) (e2 := 1)
    (P := 567) (Q := 484) (nmin := 10619) (s0 := 121) (t0 := 81)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

-- ===== (B) m=4, a>=5, p2=41,43 =====

theorem w1005_cell_m4_a5_p41_false {a n r α β C : ℕ} (ha : 5 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 12341 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (41 ^ β * C)) (hcop2 : Nat.Coprime (41 ^ β) C)
    (hn : n = 7 ^ α * (41 ^ β * C)) (hα : 1 ≤ α) (hβ : 2 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 41) (e1 := 1) (e2 := 2)
    (P := 243) (Q := 208) (nmin := 12341) (s0 := 364) (t0 := 243)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

theorem w1005_cell_m4_a5_p43_false {a n r α β C : ℕ} (ha : 5 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 14147 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (43 ^ β * C)) (hcop2 : Nat.Coprime (43 ^ β) C)
    (hn : n = 7 ^ α * (43 ^ β * C)) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 43) (e1 := 1) (e2 := 1)
    (P := 243) (Q := 208) (nmin := 14147) (s0 := 364) (t0 := 243)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

-- ===== (B) m=4, a>=6, p2=47 =====

theorem w1005_cell_m4_a6_p47_false {a n r α β C : ℕ} (ha : 6 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 17437 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (47 ^ β * C)) (hcop2 : Nat.Coprime (47 ^ β) C)
    (hn : n = 7 ^ α * (47 ^ β * C)) (hα : 1 ≤ α) (hβ : 2 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 7) (q := 47) (e1 := 1) (e2 := 2)
    (P := 5103) (Q := 4372) (nmin := 17437) (s0 := 1093) (t0 := 729)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

-- ===== (B) m=4, a>=3, pmin=11, p2=13 =====

theorem w1005_cell_m4_a3_p1113_false {a n r α β C : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hnmin : 2431 ≤ n)
    (hcop1 : Nat.Coprime (11 ^ α) (13 ^ β * C)) (hcop2 : Nat.Coprime (13 ^ β) C)
    (hn : n = 11 ^ α * (13 ^ β * C)) (hα : 2 ≤ α) (hβ : 1 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 4) (p := 11) (q := 13) (e1 := 2) (e2 := 1)
    (P := 189) (Q := 160) (nmin := 2431) (s0 := 40) (t0 := 27)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

-- ===== (B) m=7, a>=3, pmin=7, p2=11 =====

theorem w1005_cell_m7_a3_p11_false {a n r α β C : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 7) (hr : r ≤ 11) (hnmin : 1001 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (11 ^ β * C)) (hcop2 : Nat.Coprime (11 ^ β) C)
    (hn : n = 7 ^ α * (11 ^ β * C)) (hα : 1 ≤ α) (hβ : 2 ≤ β) (hC : 0 < C) :
    False :=
  w1005_cell_false (m := 7) (p := 7) (q := 11) (e1 := 1) (e2 := 2)
    (P := 351) (Q := 280) (nmin := 1001) (s0 := 40) (t0 := 27)
    (by norm_num) (by norm_num) (by decide) (by decide) hn3 h hr
    (w1005_three_pow_ge ha)
    (w1005_sigma_ge_of_pow_ge (w1005_three_pow_ge ha) (by norm_num)) (by norm_num)
    (by have ht := w1005_three_pow_ge ha
        have h2s := sigma_three_pow_two_mul_nat a; rw [pow_succ] at h2s; omega)
    hnmin (by omega) (by norm_num) hcop1 hcop2 hn hα hβ hC (by norm_num)

-- ===== (A) a=2, m=4, q2=19, p3<=139 =====

/-- Constant for (A): `63/52 + 11/(52*133*p) < (8/7)(20/19)(1+1/p)` for `1≤p≤139`
(in fmin form at e=1). Equivalent to `59p < 8309`. -/
theorem w1005_const_a2_q19 {p : ℕ} (hp2 : 2 ≤ p) (hp139 : p ≤ 139) :
    (63 / 52 : ℚ) + 11 / (52 * (133 * (p : ℚ)))
      < (((7 : ℚ) ^ (1 + 1) - 1) / (((7 : ℚ) - 1) * (7 : ℚ) ^ 1))
        * (((19 : ℚ) ^ (1 + 1) - 1) / (((19 : ℚ) - 1) * (19 : ℚ) ^ 1))
        * (((p : ℚ) ^ (1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ 1)) := by
  have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hp139Q : (p : ℚ) ≤ 139 := by exact_mod_cast hp139
  have hpne : (p : ℚ) ≠ 0 := ne_of_gt hppos
  have hp1ne : ((p : ℚ) - 1) ≠ 0 := by
    have h2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
    linarith
  have hF7 : (((7 : ℚ) ^ (1 + 1) - 1) / (((7 : ℚ) - 1) * (7 : ℚ) ^ 1)) = 8 / 7 := by
    norm_num
  have hF19 : (((19 : ℚ) ^ (1 + 1) - 1) / (((19 : ℚ) - 1) * (19 : ℚ) ^ 1)) = 20 / 19 := by
    norm_num
  have hFp : (((p : ℚ) ^ (1 + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ 1))
      = 1 + 1 / (p : ℚ) := by
    field_simp
    ring
  rw [hF7, hF19, hFp]
  have hkey : (59 : ℚ) * (p : ℚ) < 8309 := by nlinarith [hp139Q]
  field_simp
  nlinarith [hkey, hppos]

/-- **(A) slice closed.** `a=2, m=4`, `n = 7^α * (19^β * (p3^γ * C))` coprimely,
`α,β,γ ≥ 1`, prime `p3 ≤ 139` (paper: `p3` is the third prime divisor,
so `p3 ≥ 23` and `n ≥ 133*p3`; both taken as hypotheses), `r ≤ 11`:
impossible. In particular excludes `ω(n) ≥ 5` with `q2=19`, `p3 ≤ 139`. -/
theorem w1005_cell_a2_q19_false {n r α β γ C p3 : ℕ}
    (hp3 : p3.Prime) (hp3le : p3 ≤ 139) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ 2 * n) r 4) (hr : r ≤ 11) (hnmin : 133 * p3 ≤ n)
    (hcop1 : Nat.Coprime (7 ^ α) (19 ^ β * (p3 ^ γ * C)))
    (hcop2 : Nat.Coprime (19 ^ β) (p3 ^ γ * C))
    (hcop3 : Nat.Coprime (p3 ^ γ) C)
    (hn : n = 7 ^ α * (19 ^ β * (p3 ^ γ * C)))
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hC : 0 < C) :
    False := by
  have hp7 : Nat.Prime 7 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have haux := w1005_index_ge_three_split_aux hp7 hp19 hp3 hcop1 hcop2 hcop3 hn
    hα hβ hγ hC
  have hIC1 := w1005_one_le_index hC
  have hF7 := w1005_fmin_nonneg hp7 (e := 1)
  have hF19 := w1005_fmin_nonneg hp19 (e := 1)
  have hFp3 := w1005_fmin_nonneg hp3 (e := 1)
  have hprod0 : (0 : ℚ) ≤ (((7 : ℚ) ^ (1 + 1) - 1) / (((7 : ℚ) - 1) * (7 : ℚ) ^ 1))
      * (((19 : ℚ) ^ (1 + 1) - 1) / (((19 : ℚ) - 1) * (19 : ℚ) ^ 1))
      * (((p3 : ℚ) ^ (1 + 1) - 1) / (((p3 : ℚ) - 1) * (p3 : ℚ) ^ 1)) :=
    mul_nonneg (mul_nonneg hF7 hF19) hFp3
  have hge : (((7 : ℚ) ^ (1 + 1) - 1) / (((7 : ℚ) - 1) * (7 : ℚ) ^ 1))
        * (((19 : ℚ) ^ (1 + 1) - 1) / (((19 : ℚ) - 1) * (19 : ℚ) ^ 1))
        * (((p3 : ℚ) ^ (1 + 1) - 1) / (((p3 : ℚ) - 1) * (p3 : ℚ) ^ 1))
      ≤ (sigma n : ℚ) / (n : ℚ) :=
    le_trans (le_mul_of_one_le_right hprod0 hIC1) haux
  have hle := w1005_index_le_gen (a := 2) (m := 4) (P := 63) (Q := 52)
    (s0 := 13) (t0 := 9) (nmin := 133 * p3)
    (by norm_num) (by norm_num) hn3 h hr (by norm_num)
    (by rw [sigma_three_pow_two])
    (by norm_num) (by rw [sigma_three_pow_two]; norm_num)
    hnmin (by omega) (Nat.mul_pos (by norm_num) hp3.pos)
  have hconst := w1005_const_a2_q19 hp3.two_le hp3le
  have hle2 : (sigma n : ℚ) / (n : ℚ)
      ≤ 63 / 52 + 11 / (52 * (133 * (p3 : ℚ))) := by
    have hcast := hle
    push_cast at hcast
    linarith [hcast]
  linarith [hge, hle2, hconst]

-- ===== (C) (7,4) f=2 min-descent bound =====

/-- **(C) min-descent divisibility bound (pure ℤ).** Let `X,Y` be the wave9
`f=2` variables (`X=D-1`, `Y=K-1`), `m = min(X,Y) ≥ 3`, `Y = m + d` (or
symmetrically), `l ≥ 2`, `S` and `ρ` as in wave9_05 §3 with `1 ≤ ρ ≤ 11`.
The `f=2` system in the form
`(l+1)S = 2m+d+2l+1+3ρ` and `m(m+d) = l(l+1-S)+3ρ` implies
`S*((m+1)l+m) = l²+(2m+1)l+(m+1)(m+3ρ)`, and polynomial division gives
`((m+1)l+m) ∣ m²(m²+m+1) + 3ρ(m+1)³`, hence the displayed bound.
For fixed `m` this bounds `l`; uniformly it excludes `m ≲ l^(1/3)`. -/
theorem w1005_f2_min_le {l m d S ρ : ℤ}
    (hl : 1 < l) (hm : 3 ≤ m) (hd : 0 ≤ d) (hρ1 : 1 ≤ ρ) (hρ11 : ρ ≤ 11)
    (heq1 : (l + 1) * S = 2 * m + d + 2 * l + 1 + 3 * ρ)
    (heq2 : m * (m + d) = l * (l + 1 - S) + 3 * ρ) :
    (m + 1) * l + m ≤ m ^ 2 * (m ^ 2 + m + 1) + 3 * ρ * (m + 1) ^ 3 := by
  have hm0 : (0 : ℤ) < m := by omega
  have hρ0 : (0 : ℤ) < ρ := by omega
  have hSeq : S * ((m + 1) * l + m)
      = l ^ 2 + (2 * m + 1) * l + (m + 1) * (m + 3 * ρ) := by
    linear_combination m * heq1 + heq2
  set Dd : ℤ := (m + 1) * l + m with hDddef
  set R0 : ℤ := m ^ 2 * (m ^ 2 + m + 1) + 3 * ρ * (m + 1) ^ 3 with hR0def
  have hDdpos : 0 < Dd := by
    rw [hDddef]
    have h1 : (0 : ℤ) < (m + 1) * l := mul_pos (by omega) (by omega)
    omega
  have hR0pos : 0 < R0 := by
    rw [hR0def]
    have h1 : (0 : ℤ) < m ^ 2 * (m ^ 2 + m + 1) := by
      apply mul_pos (pow_pos hm0 2)
      nlinarith [sq_nonneg m]
    have h2 : (0 : ℤ) < 3 * ρ * (m + 1) ^ 3 := by
      apply mul_pos (mul_pos (by norm_num) hρ0)
      exact pow_pos (by omega) 3
    omega
  have hdvdRHS : Dd ∣ (l ^ 2 + (2 * m + 1) * l + (m + 1) * (m + 3 * ρ)) := by
    refine ⟨S, ?_⟩
    rw [← hSeq]; ring
  have hident : (m + 1) ^ 2 * (l ^ 2 + (2 * m + 1) * l + (m + 1) * (m + 3 * ρ))
      = Dd * ((m + 1) * l + (2 * m ^ 2 + 2 * m + 1)) + R0 := by
    rw [hDddef, hR0def]; ring
  have hdvdR0 : Dd ∣ R0 := by
    have h1 : Dd ∣ (m + 1) ^ 2 * (l ^ 2 + (2 * m + 1) * l + (m + 1) * (m + 3 * ρ)) :=
      Dvd.dvd.mul_left hdvdRHS _
    have h2 : Dd ∣ Dd * ((m + 1) * l + (2 * m ^ 2 + 2 * m + 1)) := dvd_mul_right Dd _
    have hsub := Int.dvd_sub h1 h2
    have heq0 : (m + 1) ^ 2 * (l ^ 2 + (2 * m + 1) * l + (m + 1) * (m + 3 * ρ))
        - Dd * ((m + 1) * l + (2 * m ^ 2 + 2 * m + 1)) = R0 := by
      linear_combination hident
    rwa [heq0] at hsub
  have hnat : Dd.natAbs ∣ R0.natAbs := Int.natAbs_dvd_natAbs.mpr hdvdR0
  have hleN : Dd.natAbs ≤ R0.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt hR0pos)) hnat
  have hleZ : ((Dd.natAbs : ℤ)) ≤ ((R0.natAbs : ℤ)) := by exact_mod_cast hleN
  rw [Int.natAbs_of_nonneg hDdpos.le, Int.natAbs_of_nonneg hR0pos.le] at hleZ
  exact hleZ

end Erdos470
