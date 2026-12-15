import Erdos470.Sigma
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The fringe / coverage core of the Main Lemma (`PROOF_STATUS.md §1.1`)

Every statement in this module is **proved** (no `sorry`).  This is the algebraic and
divisor-sum core of the coverage lemma:

* `sum_properDivisors`, `sum_div_lt_eq` — `∑_{d | x, d < x} d = σ(x) − x = cap x`;
* `Psi`, `psi_ge_sigma_sub_x` — `Ψ_M(x) ≥ σ(x) − x` whenever `x | M`;
* `sigma_mul_div_le`, `I_divisor_le` — `x | M ⟹ σ(x)·(M/x) ≤ σ(M)`, i.e. `I x ≤ I M`:
  the index is monotone on divisors;
* `lemma_W` — **Lemma W**: `x − Ψ_M(x) ≤ 2x − σ(x) ≤ x·(2 − I M)`, the analytic input of
  the coverage argument;
* `sigma_mul_of_not_dvd` — `σ(Mq) = (q+1) σ(M)` for a prime `q ∤ M`;
* `excess_decomp` — **`E(Mq) = 2M − d(M)(q+1) = M + (cap M − d(M)·q)`**, the exact identity
  behind the complement trick, and `E(Mq) = d(M)·q` iff `E(Mq) ≤ cap M` (`E ≥ M` case).
-/
namespace Erdos470

open Finset

/-- `cap n = σ(n) − n` — the sum of the proper divisors of `n`. -/
def cap (n : ℕ) : ℕ := sigma n - n

/-- `Ψ_M(x) = ∑_{d | M, d < x} d`, the "accumulated divisors below `x`". -/
def Psi (M x : ℕ) : ℕ := ∑ d ∈ M.divisors, (if d < x then d else 0)

/-- `M ≤ σ(M)` for every `M` (with `M > 0`, `M` itself is a divisor). -/
theorem sigma_ge_self (M : ℕ) : M ≤ sigma M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · simp [sigma]
  · have hmem : M ∈ M.divisors := by
      rw [Nat.mem_divisors]; exact ⟨Nat.dvd_refl M, ne_of_gt hM0⟩
    rw [sigma_eq_arith, ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hmem

/-- `properDivisors n = divisors n.filter (· < n)`. -/
theorem properDivisors_eq_filter (n : ℕ) : n.properDivisors = n.divisors.filter (· < n) := by
  ext d
  rw [Nat.mem_properDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, hlt⟩; exact ⟨⟨hd, ne_of_gt (Nat.zero_lt_of_lt hlt)⟩, hlt⟩
  · rintro ⟨⟨hd, _⟩, hlt⟩; exact ⟨hd, hlt⟩

/-- The proper-divisor sum is `cap n`. -/
theorem sum_properDivisors (n : ℕ) : ∑ d ∈ n.properDivisors, d = cap n := by
  simp only [cap]
  rw [sigma_eq_arith, ArithmeticFunction.sigma_one_apply]
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

/-- `∑_{d | x, d < x} d = σ(x) − x`, i.e. `cap x` in disguise. -/
theorem sum_div_lt_eq (x : ℕ) : ∑ d ∈ x.divisors, (if d < x then d else 0) = sigma x - x := by
  have h1 : ∑ d ∈ x.divisors, (if d < x then d else 0)
      = ∑ d ∈ (x.divisors.filter (· < x)), d := by
    exact (Finset.sum_filter (s := x.divisors) (p := fun d : ℕ => d < x) (f := id)).symm
  rw [h1, ← properDivisors_eq_filter x, sum_properDivisors]
  simp only [cap]

/-- **`Ψ_M(x) ≥ σ(x) − x` whenever `x | M`** (divisors of `x` are divisors of `M`). -/
theorem psi_ge_sigma_sub_x {x M : ℕ} (_h0 : 0 < x) (hM0 : 0 < M) (h : x ∣ M) :
    Psi M x ≥ sigma x - x := by
  classical
  have key : x.divisors ⊆ M.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_trans (Nat.dvd_of_mem_divisors hd) h, ne_of_gt hM0⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun d : ℕ => if d < x then d else 0) key (fun i _ _ => Nat.zero_le _)
  have hsumx : ∑ d ∈ x.divisors, (if d < x then d else 0) = sigma x - x := sum_div_lt_eq x
  rw [hsumx] at hsum
  simpa only [Psi] using hsum

/-- `σ(x)·(M/x) ≤ σ(M)` whenever `x | M`: the numbers `(M/x)·d` (`d | x`) are distinct
divisors of `M`. -/
theorem sigma_mul_div_le {x M : ℕ} (h0 : 0 < x) (hM0 : 0 < M) (h : x ∣ M) :
    sigma x * (M / x) ≤ sigma M := by
  classical
  have hx0 : x ≠ 0 := ne_of_gt h0
  have hMx : M ≠ 0 := ne_of_gt hM0
  have hxx : (M / x) * x = M := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' h
  have hkey : ∀ e ∈ x.divisors, (M / x) * e ∣ M := by
    intro e he
    have he' : e ∣ x := (Nat.mem_divisors.mp he).1
    exact Eq.mp (congrArg (fun z : ℕ => (M / x) * e ∣ z) hxx) (Nat.mul_dvd_mul_left (M / x) he')
  have himg : (x.divisors).image (fun d => (M / x) * d) ⊆ M.divisors := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨hkey e he, hMx⟩
  have htx : M / x ≠ 0 := ne_of_gt (Nat.div_pos (Nat.le_of_dvd (n := M) hM0 h) (Nat.pos_of_ne_zero hx0))
  have hinj : Set.InjOn (fun d : ℕ => (M / x) * d) ((x.divisors : Finset ℕ) : Set ℕ) :=
    fun a _ b _ hab => Nat.mul_left_cancel (Nat.pos_of_ne_zero htx) hab
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun _ : ℕ => _) himg
    (fun i _ _ => Nat.zero_le i)
  rw [Finset.sum_image (f := fun _ : ℕ => _) hinj] at hsum
  have hsumx : ∑ d ∈ x.divisors, (M / x) * d = (M / x) * sigma x := by
    rw [← Finset.mul_sum, sigma_eq_arith, ArithmeticFunction.sigma_one_apply]
  calc sigma x * (M / x) = (M / x) * sigma x := Nat.mul_comm _ _
    _ = ∑ d ∈ x.divisors, (M / x) * d := hsumx.symm
    _ ≤ ∑ d ∈ M.divisors, d := hsum
    _ = sigma M := by rw [sigma_eq_arith, ArithmeticFunction.sigma_one_apply]

/-- **`I x ≤ I M` whenever `x | M`** — the index is monotone along divisors. -/
theorem div_le_div_iff' {a b c d : ℚ} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [le_div_iff₀ hd, div_mul_eq_mul_div, div_le_iff₀ hb]

theorem I_divisor_le {x M : ℕ} (h0 : 0 < x) (hM0 : 0 < M) (h : x ∣ M) : I x ≤ I M := by
  have key : sigma x * (M / x) ≤ sigma M := sigma_mul_div_le h0 hM0 h
  have hxx : x * (M / x) = M := Nat.mul_div_cancel' h
  have hxq : (0 : ℚ) < x := by exact_mod_cast h0
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM0
  have hxxM : (((M / x) : ℕ) : ℚ) * (x : ℚ) = (M : ℚ) := by
    have hcast := congrArg (fun z : ℕ => (z : ℚ)) hxx
    rw [Nat.cast_mul] at hcast
    rw [mul_comm] at hcast
    exact hcast
  have hh : (sigma x : ℚ) * M ≤ (sigma M : ℚ) * x := by
    have hk : (sigma x : ℚ) * ((M / x : ℕ) : ℚ) ≤ (sigma M : ℚ) := by
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 key
    calc (sigma x : ℚ) * (M : ℚ) = (sigma x : ℚ) * ((((M / x) : ℕ) : ℚ) * (x : ℚ)) := by rw [hxxM]
      _ = ((sigma x : ℚ) * ((M / x : ℕ) : ℚ)) * (x : ℚ) := by ring
      _ ≤ (sigma M : ℚ) * (x : ℚ) := mul_le_mul_of_nonneg_right hk (by positivity)
  unfold I
  exact (div_le_div_iff' hxq hMq).mpr hh

/-- **Lemma W (first half).** For `x | M` with `0 < x`: `x − Ψ_M(x) ≤ 2x − σ(x)`, i.e. the
"gap function" of `M` below a divisor `x` is at most the deficiency `d(x) = 2x − σ(x)`. -/
theorem lemma_W1 {x M : ℕ} (h0 : 0 < x) (hM0 : 0 < M) (h : x ∣ M) :
    (x : ℚ) - (Psi M x : ℚ) ≤ 2 * x - (sigma x : ℚ) := by
  have hpsi : Psi M x ≥ sigma x - x := psi_ge_sigma_sub_x h0 hM0 h
  have h1n : sigma x ≤ x + Psi M x := by omega
  have h1 : (sigma x : ℚ) ≤ (x : ℚ) + (Psi M x : ℚ) := by exact_mod_cast h1n
  linarith

/-- **Lemma W (second half).** For `x | M`: `2x − σ(x) ≥ x·(2 − I M)`, equivalently
`d(x)/x ≥ d(M)/M` — the *relative* deficiency decreases along divisibility.  (The
corresponding `≤` is FALSE: `I x ≤ I M`, not `≥`; e.g. `I 105 = 1.829 < I 315 = 1.981`.) -/
theorem lemma_W2 {x M : ℕ} (h0 : 0 < x) (hM0 : 0 < M) (h : x ∣ M) :
    (2 : ℚ) * x - (sigma x : ℚ) ≥ (x : ℚ) * (2 - I M) := by
  have h2 := I_divisor_le h0 hM0 h
  have h2' : (sigma x : ℚ) * M ≤ (sigma M : ℚ) * x :=
    (div_le_div_iff' (by positivity) (by positivity)).mp h2
  have hxq : (x : ℚ) ≠ 0 := by positivity
  have hMq : (M : ℚ) ≠ 0 := by positivity
  unfold I
  field_simp
  linarith

/-- **Lemma W.** Both halves, bundled. -/
theorem lemma_W {x M : ℕ} (h0 : 0 < x) (hM0 : 0 < M) (h : x ∣ M) :
    (x : ℚ) - (Psi M x : ℚ) ≤ 2 * x - (sigma x : ℚ) ∧
      (2 : ℚ) * x - (sigma x : ℚ) ≥ (x : ℚ) * (2 - I M) := by
  have hpsi : Psi M x ≥ sigma x - x := psi_ge_sigma_sub_x h0 hM0 h
  have h1n : sigma x ≤ x + Psi M x := by omega
  have h1 : (sigma x : ℚ) ≤ (x : ℚ) + (Psi M x : ℚ) := by exact_mod_cast h1n
  have h2 := I_divisor_le h0 hM0 h
  have h2' : (sigma x : ℚ) * M ≤ (sigma M : ℚ) * x :=
    (div_le_div_iff' (by positivity) (by positivity)).mp h2
  have hxq : (x : ℚ) ≠ 0 := by positivity
  have hMq : (M : ℚ) ≠ 0 := by positivity
  constructor
  · linarith
  · unfold I
    field_simp
    linarith

/-- `σ(Mq) = (q+1) σ(M)` for a prime `q ∤ M`. -/
theorem sigma_mul_of_not_dvd {M q : ℕ} (hq : q.Prime) (hqn : ¬ (q ∣ M)) :
    sigma (M * q) = sigma M * (q + 1) := by
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    (sigma_mul_prime_of_not_dvd hq hqn)

/-- **The excess identity.** With `d = deficiency M = 2M − σ(M)`:
`E(Mq) = σ(Mq) − 2Mq = 2M − d(q+1) = M + (cap M − d·q)`. -/
theorem excess_decomp (M q : ℕ) (hq : q.Prime) (hqn : ¬ (q ∣ M)) :
    ((sigma (M * q) : ℤ) - 2 * (M * q : ℕ)) =
      (2 : ℤ) * M - (deficiency M) * (q + 1) ∧
      ((2 : ℤ) * M - (deficiency M) * (q + 1)) = (M : ℤ) + (cap M : ℤ) -
        (deficiency M) * q := by
  have hs := sigma_mul_of_not_dvd hq hqn
  have hdm : (deficiency M : ℤ) = (2 : ℤ) * M - (sigma M : ℤ) := by
    unfold deficiency; ring
  have hMle : M ≤ sigma M := sigma_ge_self M
  have hcap : (cap M : ℤ) = (sigma M : ℤ) - (M : ℤ) := by
    unfold cap; rw [Nat.cast_sub (m := M) (n := sigma M) hMle]
  have hsZ : (sigma (M * q) : ℤ) = (sigma M : ℤ) * ((q : ℤ) + 1) := by
    rw [hs]; push_cast; ring
  have hMqc : ((M * q : ℕ) : ℤ) = (M : ℤ) * (q : ℤ) := by norm_cast
  constructor
  · rw [hsZ, hMqc, hdm]; ring
  · rw [hdm, hcap]; ring

/-- **`E ≥ M ⟺ d(M)·q ≤ σ(M) − M`** — the dichotomy of the complement trick, in `ℤ`. -/
theorem excess_ge_M_iff (M q : ℕ) :
    ((2 : ℤ) * M - (deficiency M) * (q + 1)) ≥ (M : ℤ) ↔
      (deficiency M : ℤ) * q ≤ (sigma M : ℤ) - (M : ℤ) := by
  have hdm : (deficiency M : ℤ) = (2 : ℤ) * M - (sigma M : ℤ) := by
    unfold deficiency; ring
  constructor <;> intro h <;> linarith

/-- **The complement trick, formalized.**  If `d(M)·q ≤ cap M` and the "leftover"
`cap M − d(M)·q` is a sum of distinct *proper* divisors of `M`, then the excess
`E(Mq) = M + (cap M − d(M)·q)` is a sum of distinct proper divisors of `Mq` — i.e.
`Mq` is pseudoperfect.

(The set `insert M S` is still a set of proper divisors of `Mq`: `M < M·q` because
`q` is prime, and every proper divisor of `M` is a proper divisor of `Mq`.) -/
theorem excess_repr_of_complement {M q : ℕ} (hq : q.Prime) (hqn : ¬ (q ∣ M))
    (_hcap : (deficiency M : ℤ) * q ≤ (cap M : ℤ)) {S : Finset ℕ}
    (hS : S ⊆ M.properDivisors)
    (hsum : (∑ a ∈ S, a : ℤ) = (cap M : ℤ) - (deficiency M : ℤ) * q) :
    (sigma (M * q) : ℤ) - 2 * (M * q : ℕ) = ∑ a ∈ insert M S, (a : ℤ) := by
  have hdec := excess_decomp M q hq hqn
  have hMnot : M ∉ S := by
    intro hMem
    have hMem' : M ∈ M.properDivisors := hS hMem
    have hlt : M < M := (Nat.mem_properDivisors.mp hMem').2
    omega
  have hsum' : (∑ a ∈ insert M S, (a : ℤ)) = (M : ℤ) + ∑ a ∈ S, (a : ℤ) := by
    rw [Finset.sum_insert hMnot]
  have hE : (sigma (M * q) : ℤ) - 2 * (M * q : ℕ) =
      (M : ℤ) + (cap M : ℤ) - (deficiency M : ℤ) * q := by
    have h2 := hdec.2
    have hdm : (deficiency M : ℤ) = (2 : ℤ) * M - (sigma M : ℤ) := by
      unfold deficiency; ring
    have hcap' : (cap M : ℤ) = (sigma M : ℤ) - (M : ℤ) := by
      unfold cap
      rw [Nat.cast_sub (m := M) (n := sigma M) (sigma_ge_self M)]
    have hMqc : ((M * q : ℕ) : ℤ) = (M : ℤ) * (q : ℤ) := by norm_cast
    rw [hcap', hdm] at h2
    rw [hMqc]
    linarith [hdec.1]
  rw [hE, hsum', hsum]
  ring

end Erdos470
