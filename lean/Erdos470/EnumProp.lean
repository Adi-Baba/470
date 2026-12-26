import Erdos470.Final
import Erdos470.Base47
import Erdos470.Discharge
import Erdos470.Base47Prime
import Erdos470.BaseEnum
import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

set_option maxRecDepth 8192

/-! Wave-14 W14-C: discharge `w12EnumProp` (BaseEnum.lean:752).

Route:
1. Pattern-code determination. For `M` odd with prime factors `≤23`, and any
   `d ≤ 47`, `d ∣ M*q ↔ d ∣ C(code M)*q` where `C(code)` is the canonical
   product of prime powers from the code digits (factorization argument:
   exponents of `d ≤ 47` at the 8 primes are bounded by the caps, at other
   primes both factorizations vanish, at `q` both totals are `1`).
   Then a kernel `decide` over `code < 768`, 15 representatives
   `qr ∈ {odd primes ≤47, 53}`, `d ≤ 47` checks
   `d ∣ C(code)*qr ↔ d ∈ explicitList(code,qr)`.
   For `q > 47`, `d ∣ C*q ↔ d ∣ C*53` by coprimality, and the explicit
   finsets for `q` and `53` coincide.
2. Band-24 for explicit sets. Subset sums are computed by a Nat bitset DP
   (`w14Bits`, proved correct against `subsums`), and the interval
   `[24, W-24]` is checked by one masked `&&&` equality. A kernel `decide`
   over codes × representatives, restricted by the `I`-window filter
   `Ilo(code) < 2 ∧ 2qr/(qr+1) < Ihi(code)` (plus `code ≠ 181`,
   `¬(code=699∧qr=29)`, `qr ∤ C(code)`), verifies band-24 + `W ≥ 94` for all
   surviving cases. The `I`-window bounds `Ilo(code) ≤ I M ≤ Ihi(code)` are
   proved from `w508_I_eq_prod` and per-prime factor bounds.
3. `47 < M*q` from admissibility by bounding `M ≤ 15` interval cases.
-/

namespace Erdos470

open Finset

/-! ## 1. Canonical number, digits, explicit list -/

def w14Canon (code : ℕ) : ℕ :=
  3 ^ (code % 4) * 5 ^ ((code / 4) % 3) * 7 ^ ((code / 12) % 2) * 11 ^ ((code / 24) % 2) *
    13 ^ ((code / 48) % 2) * 17 ^ ((code / 96) % 2) * 19 ^ ((code / 192) % 2) *
    23 ^ ((code / 384) % 2)

theorem w14Canon_pos (code : ℕ) : 0 < w14Canon code := by
  unfold w14Canon; positivity

def w14Cap (p : ℕ) : ℕ := if p = 3 then 3 else if p = 5 then 2 else 1

def w14Digit (code p : ℕ) : ℕ :=
  if p = 3 then code % 4
  else if p = 5 then (code / 4) % 3
  else if p = 7 then (code / 12) % 2
  else if p = 11 then (code / 24) % 2
  else if p = 13 then (code / 48) % 2
  else if p = 17 then (code / 96) % 2
  else if p = 19 then (code / 192) % 2
  else if p = 23 then (code / 384) % 2
  else 0

def w14ExplList (code q : ℕ) : List ℕ :=
  w12PatternDivisors code ++ ((w12PatternDivisors code).map (q * ·)).filter (· ≤ 47)

theorem w14Explicit_eq (code q : ℕ) :
    w12ExplicitB47 code q = (w14ExplList code q).toFinset := rfl

theorem w14_code_digit3 (M : ℕ) :
    min (M.factorization 3) 3 = (w12PatternCode M) % 4 := by
  have b3 : min (M.factorization 3) 3 ≤ 3 := Nat.min_le_right _ _
  have b5 : min (M.factorization 5) 2 ≤ 2 := Nat.min_le_right _ _
  have b7 : min (M.factorization 7) 1 ≤ 1 := Nat.min_le_right _ _
  have b11 : min (M.factorization 11) 1 ≤ 1 := Nat.min_le_right _ _
  have b13 : min (M.factorization 13) 1 ≤ 1 := Nat.min_le_right _ _
  have b17 : min (M.factorization 17) 1 ≤ 1 := Nat.min_le_right _ _
  have b19 : min (M.factorization 19) 1 ≤ 1 := Nat.min_le_right _ _
  have b23 : min (M.factorization 23) 1 ≤ 1 := Nat.min_le_right _ _
  unfold w12PatternCode; omega

theorem w14_code_digit5 (M : ℕ) :
    min (M.factorization 5) 2 = ((w12PatternCode M) / 4) % 3 := by
  have b3 : min (M.factorization 3) 3 ≤ 3 := Nat.min_le_right _ _
  have b5 : min (M.factorization 5) 2 ≤ 2 := Nat.min_le_right _ _
  have b7 : min (M.factorization 7) 1 ≤ 1 := Nat.min_le_right _ _
  have b11 : min (M.factorization 11) 1 ≤ 1 := Nat.min_le_right _ _
  have b13 : min (M.factorization 13) 1 ≤ 1 := Nat.min_le_right _ _
  have b17 : min (M.factorization 17) 1 ≤ 1 := Nat.min_le_right _ _
  have b19 : min (M.factorization 19) 1 ≤ 1 := Nat.min_le_right _ _
  have b23 : min (M.factorization 23) 1 ≤ 1 := Nat.min_le_right _ _
  unfold w12PatternCode; omega

theorem w14_code_digit7 (M : ℕ) :
    min (M.factorization 7) 1 = ((w12PatternCode M) / 12) % 2 := by
  have b3 : min (M.factorization 3) 3 ≤ 3 := Nat.min_le_right _ _
  have b5 : min (M.factorization 5) 2 ≤ 2 := Nat.min_le_right _ _
  have b7 : min (M.factorization 7) 1 ≤ 1 := Nat.min_le_right _ _
  have b11 : min (M.factorization 11) 1 ≤ 1 := Nat.min_le_right _ _
  have b13 : min (M.factorization 13) 1 ≤ 1 := Nat.min_le_right _ _
  have b17 : min (M.factorization 17) 1 ≤ 1 := Nat.min_le_right _ _
  have b19 : min (M.factorization 19) 1 ≤ 1 := Nat.min_le_right _ _
  have b23 : min (M.factorization 23) 1 ≤ 1 := Nat.min_le_right _ _
  unfold w12PatternCode; omega

theorem w14_code_digit11 (M : ℕ) :
    min (M.factorization 11) 1 = ((w12PatternCode M) / 24) % 2 := by
  have b3 : min (M.factorization 3) 3 ≤ 3 := Nat.min_le_right _ _
  have b5 : min (M.factorization 5) 2 ≤ 2 := Nat.min_le_right _ _
  have b7 : min (M.factorization 7) 1 ≤ 1 := Nat.min_le_right _ _
  have b11 : min (M.factorization 11) 1 ≤ 1 := Nat.min_le_right _ _
  have b13 : min (M.factorization 13) 1 ≤ 1 := Nat.min_le_right _ _
  have b17 : min (M.factorization 17) 1 ≤ 1 := Nat.min_le_right _ _
  have b19 : min (M.factorization 19) 1 ≤ 1 := Nat.min_le_right _ _
  have b23 : min (M.factorization 23) 1 ≤ 1 := Nat.min_le_right _ _
  unfold w12PatternCode; omega

theorem w14_code_digit13 (M : ℕ) :
    min (M.factorization 13) 1 = ((w12PatternCode M) / 48) % 2 := by
  have b3 : min (M.factorization 3) 3 ≤ 3 := Nat.min_le_right _ _
  have b5 : min (M.factorization 5) 2 ≤ 2 := Nat.min_le_right _ _
  have b7 : min (M.factorization 7) 1 ≤ 1 := Nat.min_le_right _ _
  have b11 : min (M.factorization 11) 1 ≤ 1 := Nat.min_le_right _ _
  have b13 : min (M.factorization 13) 1 ≤ 1 := Nat.min_le_right _ _
  have b17 : min (M.factorization 17) 1 ≤ 1 := Nat.min_le_right _ _
  have b19 : min (M.factorization 19) 1 ≤ 1 := Nat.min_le_right _ _
  have b23 : min (M.factorization 23) 1 ≤ 1 := Nat.min_le_right _ _
  unfold w12PatternCode; omega

theorem w14_code_digit17 (M : ℕ) :
    min (M.factorization 17) 1 = ((w12PatternCode M) / 96) % 2 := by
  have b3 : min (M.factorization 3) 3 ≤ 3 := Nat.min_le_right _ _
  have b5 : min (M.factorization 5) 2 ≤ 2 := Nat.min_le_right _ _
  have b7 : min (M.factorization 7) 1 ≤ 1 := Nat.min_le_right _ _
  have b11 : min (M.factorization 11) 1 ≤ 1 := Nat.min_le_right _ _
  have b13 : min (M.factorization 13) 1 ≤ 1 := Nat.min_le_right _ _
  have b17 : min (M.factorization 17) 1 ≤ 1 := Nat.min_le_right _ _
  have b19 : min (M.factorization 19) 1 ≤ 1 := Nat.min_le_right _ _
  have b23 : min (M.factorization 23) 1 ≤ 1 := Nat.min_le_right _ _
  unfold w12PatternCode; omega

theorem w14_code_digit19 (M : ℕ) :
    min (M.factorization 19) 1 = ((w12PatternCode M) / 192) % 2 := by
  have b3 : min (M.factorization 3) 3 ≤ 3 := Nat.min_le_right _ _
  have b5 : min (M.factorization 5) 2 ≤ 2 := Nat.min_le_right _ _
  have b7 : min (M.factorization 7) 1 ≤ 1 := Nat.min_le_right _ _
  have b11 : min (M.factorization 11) 1 ≤ 1 := Nat.min_le_right _ _
  have b13 : min (M.factorization 13) 1 ≤ 1 := Nat.min_le_right _ _
  have b17 : min (M.factorization 17) 1 ≤ 1 := Nat.min_le_right _ _
  have b19 : min (M.factorization 19) 1 ≤ 1 := Nat.min_le_right _ _
  have b23 : min (M.factorization 23) 1 ≤ 1 := Nat.min_le_right _ _
  unfold w12PatternCode; omega

theorem w14_code_digit23 (M : ℕ) :
    min (M.factorization 23) 1 = ((w12PatternCode M) / 384) % 2 := by
  have b3 : min (M.factorization 3) 3 ≤ 3 := Nat.min_le_right _ _
  have b5 : min (M.factorization 5) 2 ≤ 2 := Nat.min_le_right _ _
  have b7 : min (M.factorization 7) 1 ≤ 1 := Nat.min_le_right _ _
  have b11 : min (M.factorization 11) 1 ≤ 1 := Nat.min_le_right _ _
  have b13 : min (M.factorization 13) 1 ≤ 1 := Nat.min_le_right _ _
  have b17 : min (M.factorization 17) 1 ≤ 1 := Nat.min_le_right _ _
  have b19 : min (M.factorization 19) 1 ≤ 1 := Nat.min_le_right _ _
  have b23 : min (M.factorization 23) 1 ≤ 1 := Nat.min_le_right _ _
  unfold w12PatternCode; omega

theorem w14_code_digits (M : ℕ) :
    min (M.factorization 3) 3 = (w12PatternCode M) % 4 ∧
    min (M.factorization 5) 2 = ((w12PatternCode M) / 4) % 3 ∧
    min (M.factorization 7) 1 = ((w12PatternCode M) / 12) % 2 ∧
    min (M.factorization 11) 1 = ((w12PatternCode M) / 24) % 2 ∧
    min (M.factorization 13) 1 = ((w12PatternCode M) / 48) % 2 ∧
    min (M.factorization 17) 1 = ((w12PatternCode M) / 96) % 2 ∧
    min (M.factorization 19) 1 = ((w12PatternCode M) / 192) % 2 ∧
    min (M.factorization 23) 1 = ((w12PatternCode M) / 384) % 2 :=
  ⟨w14_code_digit3 M, w14_code_digit5 M, w14_code_digit7 M, w14_code_digit11 M,
    w14_code_digit13 M, w14_code_digit17 M, w14_code_digit19 M, w14_code_digit23 M⟩

theorem w14Canon_fac_mem {code p : ℕ}
    (hmem : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ)) :
    (w14Canon code).factorization p = w14Digit code p := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [w14Canon, w14Digit, Nat.factorization_mul, Finsupp.add_apply, Finsupp.single_apply,
      Nat.Prime.factorization_pow (show Nat.Prime 3 by norm_num),
      Nat.Prime.factorization_pow (show Nat.Prime 5 by norm_num),
      Nat.Prime.factorization_pow (show Nat.Prime 7 by norm_num),
      Nat.Prime.factorization_pow (show Nat.Prime 11 by norm_num),
      Nat.Prime.factorization_pow (show Nat.Prime 13 by norm_num),
      Nat.Prime.factorization_pow (show Nat.Prime 17 by norm_num),
      Nat.Prime.factorization_pow (show Nat.Prime 19 by norm_num),
      Nat.Prime.factorization_pow (show Nat.Prime 23 by norm_num)]

theorem w14Canon_fac_notmem {code p : ℕ} (hp : p.Prime)
    (hnot : p ∉ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ)) :
    (w14Canon code).factorization p = 0 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hnot
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hnot
  have hb3 : ¬ ((3 : ℕ) = p) := fun h => h3 h.symm
  have hb5 : ¬ ((5 : ℕ) = p) := fun h => h5 h.symm
  have hb7 : ¬ ((7 : ℕ) = p) := fun h => h7 h.symm
  have hb11 : ¬ ((11 : ℕ) = p) := fun h => h11 h.symm
  have hb13 : ¬ ((13 : ℕ) = p) := fun h => h13 h.symm
  have hb17 : ¬ ((17 : ℕ) = p) := fun h => h17 h.symm
  have hb19 : ¬ ((19 : ℕ) = p) := fun h => h19 h.symm
  have hb23 : ¬ ((23 : ℕ) = p) := fun h => h23 h.symm
  simp [w14Canon, Nat.factorization_mul, Finsupp.add_apply, Finsupp.single_apply,
    Nat.Prime.factorization_pow (show Nat.Prime 3 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 5 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 7 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 11 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 13 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 17 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 19 by norm_num),
    Nat.Prime.factorization_pow (show Nat.Prime 23 by norm_num),
    hb3, hb5, hb7, hb11, hb13, hb17, hb19, hb23]

theorem w14_digit_code_mem {M p : ℕ}
    (hmem : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ)) :
    w14Digit (w12PatternCode M) p = min (M.factorization p) (w14Cap p) := by
  obtain ⟨d3, d5, d7, d11, d13, d17, d19, d23⟩ := w14_code_digits M
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [w14Digit, w14Cap, d3, d5, d7, d11, d13, d17, d19, d23]

/-- Exponents at the 8 primes of a number `≤ 47` are bounded by the caps
(otherwise `p^(c+1) ∣ d` forces `p^(c+1) ≤ 47`, false). -/
theorem w14_fac_le_cap {d p : ℕ} (hd0 : d ≠ 0) (hd47 : d ≤ 47)
    (hmem : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ)) :
    d.factorization p ≤ w14Cap p := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hle : d.factorization 3 ≤ 3 := by
      by_contra h; push_neg at h
      have hdvd : (3 : ℕ) ^ 4 ∣ d :=
        ((by norm_num : (3 : ℕ).Prime).pow_dvd_iff_le_factorization hd0).mpr (by omega)
      have h2 := Nat.le_of_dvd hdpos hdvd; norm_num at h2; omega
    simpa [w14Cap] using hle
  · have hle : d.factorization 5 ≤ 2 := by
      by_contra h; push_neg at h
      have hdvd : (5 : ℕ) ^ 3 ∣ d :=
        ((by norm_num : (5 : ℕ).Prime).pow_dvd_iff_le_factorization hd0).mpr (by omega)
      have h2 := Nat.le_of_dvd hdpos hdvd; norm_num at h2; omega
    simpa [w14Cap] using hle
  · have hle : d.factorization 7 ≤ 1 := by
      by_contra h; push_neg at h
      have hdvd : (7 : ℕ) ^ 2 ∣ d :=
        ((by norm_num : (7 : ℕ).Prime).pow_dvd_iff_le_factorization hd0).mpr (by omega)
      have h2 := Nat.le_of_dvd hdpos hdvd; norm_num at h2; omega
    simpa [w14Cap] using hle
  · have hle : d.factorization 11 ≤ 1 := by
      by_contra h; push_neg at h
      have hdvd : (11 : ℕ) ^ 2 ∣ d :=
        ((by norm_num : (11 : ℕ).Prime).pow_dvd_iff_le_factorization hd0).mpr (by omega)
      have h2 := Nat.le_of_dvd hdpos hdvd; norm_num at h2; omega
    simpa [w14Cap] using hle
  · have hle : d.factorization 13 ≤ 1 := by
      by_contra h; push_neg at h
      have hdvd : (13 : ℕ) ^ 2 ∣ d :=
        ((by norm_num : (13 : ℕ).Prime).pow_dvd_iff_le_factorization hd0).mpr (by omega)
      have h2 := Nat.le_of_dvd hdpos hdvd; norm_num at h2; omega
    simpa [w14Cap] using hle
  · have hle : d.factorization 17 ≤ 1 := by
      by_contra h; push_neg at h
      have hdvd : (17 : ℕ) ^ 2 ∣ d :=
        ((by norm_num : (17 : ℕ).Prime).pow_dvd_iff_le_factorization hd0).mpr (by omega)
      have h2 := Nat.le_of_dvd hdpos hdvd; norm_num at h2; omega
    simpa [w14Cap] using hle
  · have hle : d.factorization 19 ≤ 1 := by
      by_contra h; push_neg at h
      have hdvd : (19 : ℕ) ^ 2 ∣ d :=
        ((by norm_num : (19 : ℕ).Prime).pow_dvd_iff_le_factorization hd0).mpr (by omega)
      have h2 := Nat.le_of_dvd hdpos hdvd; norm_num at h2; omega
    simpa [w14Cap] using hle
  · have hle : d.factorization 23 ≤ 1 := by
      by_contra h; push_neg at h
      have hdvd : (23 : ℕ) ^ 2 ∣ d :=
        ((by norm_num : (23 : ℕ).Prime).pow_dvd_iff_le_factorization hd0).mpr (by omega)
      have h2 := Nat.le_of_dvd hdpos hdvd; norm_num at h2; omega
    simpa [w14Cap] using hle

/-! ## 2. Determination: `d ∣ M*q ↔ d ∣ C(code M)*q` for `d ≤ 47` -/

theorem w14_dvd_Mq_iff {M q d : ℕ} (hpmax : w606PmaxLE23 M) (hodd : Odd M)
    (hM0 : 0 < M) (hq : q.Prime) (hqn : ¬ q ∣ M) (hd0 : d ≠ 0) (hd47 : d ≤ 47) :
    d ∣ M * q ↔ d ∣ w14Canon (w12PatternCode M) * q := by
  have hMne : M ≠ 0 := by omega
  have hMqne : M * q ≠ 0 := mul_ne_zero hMne hq.ne_zero
  have hCne : w14Canon (w12PatternCode M) ≠ 0 := (w14Canon_pos _).ne'
  have hCqne : w14Canon (w12PatternCode M) * q ≠ 0 := mul_ne_zero hCne hq.ne_zero
  have hpt : ∀ p : ℕ, d.factorization p ≤ (M * q).factorization p ↔
      d.factorization p ≤ (w14Canon (w12PatternCode M) * q).factorization p := by
    intro p
    by_cases hp : p.Prime
    · have hMqfac : (M * q).factorization p =
          M.factorization p + (if p = q then 1 else 0) := by
        rw [Nat.factorization_mul hMne hq.ne_zero, Finsupp.add_apply, hq.factorization,
          Finsupp.single_apply]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hqp : q ≠ p := Ne.symm hpq; simp [hpq, hqp]
      have hCqfac : (w14Canon (w12PatternCode M) * q).factorization p =
          (w14Canon (w12PatternCode M)).factorization p + (if p = q then 1 else 0) := by
        rw [Nat.factorization_mul hCne hq.ne_zero, Finsupp.add_apply, hq.factorization,
          Finsupp.single_apply]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hqp : q ≠ p := Ne.symm hpq; simp [hpq, hqp]
      by_cases hpq : p = q
      · have hMq0 : M.factorization q = 0 := w12_fac_eq_zero_of_not_dvd hq hMne hqn
        have hCq0 : (w14Canon (w12PatternCode M)).factorization q = 0 := by
          by_cases hmem : q ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ)
          · rw [w14Canon_fac_mem hmem, w14_digit_code_mem hmem, hMq0]; simp
          · exact w14Canon_fac_notmem hq hmem
        rw [hpq] at hMqfac hCqfac ⊢
        rw [hMqfac, hCqfac, hMq0, hCq0]
      · rw [hMqfac, hCqfac]; simp only [hpq, if_false, add_zero]
        by_cases hmem : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ)
        · have hcapd := w14_fac_le_cap hd0 hd47 hmem
          have hcanon : (w14Canon (w12PatternCode M)).factorization p =
              min (M.factorization p) (w14Cap p) := by
            rw [w14Canon_fac_mem hmem, w14_digit_code_mem hmem]
          rw [hcanon]; omega
        · have hM0p : M.factorization p = 0 := w12_fac_eq_zero_outside hpmax hodd hp hmem
          have hC0p : (w14Canon (w12PatternCode M)).factorization p = 0 :=
            w14Canon_fac_notmem hp hmem
          rw [hM0p, hC0p]
    · have e1 : d.factorization p = 0 := w12_fac_eq_zero_of_not_prime hp
      have e2 : (M * q).factorization p = 0 := w12_fac_eq_zero_of_not_prime hp
      have e3 : (w14Canon (w12PatternCode M) * q).factorization p = 0 :=
        w12_fac_eq_zero_of_not_prime hp
      rw [e1, e2, e3]
  rw [← Nat.factorization_le_iff_dvd hd0 hMqne, ← Nat.factorization_le_iff_dvd hd0 hCqne]
  exact ⟨fun h p => (hpt p).mp (h p), fun h p => (hpt p).mpr (h p)⟩

/-! ## 3. Bitset subset-sum DP -/

def w14BitsFrom (B : ℕ) : List ℕ → ℕ
  | [] => B
  | (d :: r) => w14BitsFrom (B ||| (B <<< d)) r

def w14Bits (L : List ℕ) : ℕ := w14BitsFrom 1 L

theorem w14_testBit_bitsFrom {B : ℕ} {L : List ℕ} {x : ℕ} :
    (w14BitsFrom B L).testBit x = true ↔
      ∃ y z : ℕ, B.testBit y = true ∧ z ∈ subsums L ∧ y + z = x := by
  induction L generalizing B x with
  | nil =>
    simp [w14BitsFrom, subsums]
  | cons d r ih =>
    have hdef : subsums (d :: r) = subsums r ++ (subsums r).map (· + d) := rfl
    show (w14BitsFrom (B ||| (B <<< d)) r).testBit x = true ↔ _
    rw [ih]
    simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨y, z, hy, hz, rfl⟩
      rcases hy with hy | ⟨hyge, hy⟩
      · refine ⟨y, z, hy, ?_, rfl⟩
        rw [hdef]; exact List.mem_append_left _ hz
      · refine ⟨y - d, z + d, hy, ?_, by omega⟩
        rw [hdef]; exact List.mem_append_right _ (List.mem_map_of_mem hz)
    · rintro ⟨Y, Z, hY, hZ, rfl⟩
      rw [hdef] at hZ
      simp only [List.mem_append, List.mem_map] at hZ
      rcases hZ with hZ | ⟨z, hz, hzeq⟩
      · exact ⟨Y, Z, Or.inl hY, hZ, rfl⟩
      · subst hzeq
        refine ⟨Y + d, z, Or.inr ⟨by omega, ?_⟩, hz, by omega⟩
        rwa [Nat.add_sub_cancel]

theorem w14_mem_subsums_iff {L : List ℕ} {x : ℕ} :
    x ∈ subsums L ↔ (w14Bits L).testBit x = true := by
  unfold w14Bits
  rw [w14_testBit_bitsFrom]
  constructor
  · intro hz
    exact ⟨0, x, by simp [Nat.testBit_one_eq_true_iff_self_eq_zero], hz, by simp⟩
  · rintro ⟨y, z, hy, hz, rfl⟩
    have hy0 : y = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hy
    subst hy0; simpa using hz

/-! ## 4. Explicit-list basics -/

theorem w14DivsAux_pos {L : List (ℕ × ℕ)} (hL : ∀ pe ∈ L, 0 < pe.1)
    {d : ℕ} (hd : d ∈ w12DivsAux L) : 0 < d := by
  induction L generalizing d with
  | nil =>
    simp [w12DivsAux] at hd; omega
  | cons pe r ih =>
    simp only [w12DivsAux, List.mem_flatMap, List.mem_map, List.mem_range] at hd
    obtain ⟨e, he, k, _hk, rfl⟩ := hd
    have hepos : 0 < e := ih (fun pe' hpe' => hL pe' (List.mem_cons_of_mem pe hpe')) he
    have hppos : 0 < pe.1 := hL pe List.mem_cons_self
    exact mul_pos hepos (pow_pos hppos k)

theorem w14PatternDivisors_pos {code d : ℕ} (hd : d ∈ w12PatternDivisors code) : 0 < d := by
  unfold w12PatternDivisors at hd
  have hd' : d ∈ w12DivsAux [(3, code % 4), (5, (code / 4) % 3), (7, (code / 12) % 2),
      (11, (code / 24) % 2), (13, (code / 48) % 2), (17, (code / 96) % 2),
      (19, (code / 192) % 2), (23, (code / 384) % 2)] :=
    (List.mem_filter.mp hd).1
  refine w14DivsAux_pos ?_ hd'
  intro pe hpe
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem w14ExplList_pos {code q d : ℕ} (hq : 0 < q) (hd : d ∈ w14ExplList code q) : 0 < d := by
  unfold w14ExplList at hd
  simp only [List.mem_append, List.mem_filter, List.mem_map] at hd
  rcases hd with hd | ⟨⟨e, he, rfl⟩, _⟩
  · exact w14PatternDivisors_pos hd
  · exact mul_pos hq (w14PatternDivisors_pos he)

theorem w14ExplList_le47 {code q d : ℕ} (hd : d ∈ w14ExplList code q) : d ≤ 47 := by
  unfold w14ExplList at hd
  simp only [List.mem_append, List.mem_filter, List.mem_map] at hd
  rcases hd with hd | ⟨_, hd47⟩
  · exact of_decide_eq_true (List.mem_filter.mp hd).2
  · exact of_decide_eq_true hd47

theorem w14Explicit_gt47 {code q : ℕ} (hq : 47 < q) :
    w12ExplicitB47 code q = (w12PatternDivisors code).toFinset := by
  unfold w12ExplicitB47
  have hempty : ((w12PatternDivisors code).map (q * ·)).filter (· ≤ 47) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨e, he, rfl⟩ := ha
    have hepos : 0 < e := w14PatternDivisors_pos he
    have hle : q ≤ q * e := Nat.le_mul_of_pos_right q hepos
    intro hdec
    have hle47 : q * e ≤ 47 := of_decide_eq_true hdec
    omega
  rw [hempty]; simp

/-! ## 5. `I`-window factors -/

def w14LoFactor (p e : ℕ) : ℚ := ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) ^ e * ((p : ℚ) - 1))

def w14HiFactor (p c e : ℕ) : ℚ :=
  if e < c then w14LoFactor p e else (p : ℚ) / ((p : ℚ) - 1)

def w14Ilo (code : ℕ) : ℚ :=
  [w14LoFactor 3 (code % 4), w14LoFactor 5 ((code / 4) % 3), w14LoFactor 7 ((code / 12) % 2),
    w14LoFactor 11 ((code / 24) % 2), w14LoFactor 13 ((code / 48) % 2),
    w14LoFactor 17 ((code / 96) % 2), w14LoFactor 19 ((code / 192) % 2),
    w14LoFactor 23 ((code / 384) % 2)].prod

def w14Ihi (code : ℕ) : ℚ :=
  [w14HiFactor 3 3 (code % 4), w14HiFactor 5 2 ((code / 4) % 3),
    w14HiFactor 7 1 ((code / 12) % 2), w14HiFactor 11 1 ((code / 24) % 2),
    w14HiFactor 13 1 ((code / 48) % 2), w14HiFactor 17 1 ((code / 96) % 2),
    w14HiFactor 19 1 ((code / 192) % 2), w14HiFactor 23 1 ((code / 384) % 2)].prod

theorem w14LoFactor_eq {p a : ℕ} (hp : p.Prime) :
    w14LoFactor p a = (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hpa : (0 : ℚ) < (p ^ a : ℚ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hgeom : ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i)) * ((p : ℚ) - 1)
      = (p : ℚ) ^ (a + 1) - 1 := geom_sum_mul (p : ℚ) (a + 1)
  have hcast : ((∑ i ∈ Finset.range (a + 1), p ^ i : ℕ) : ℚ)
      = ∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i := by push_cast; rfl
  unfold w14LoFactor
  rw [sigma_prime_pow_sum hp, hcast, div_eq_div_iff (mul_pos hpa hpm1).ne' hpa.ne']
  have hrearr : (∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i) * ((p : ℚ) ^ a * ((p : ℚ) - 1))
      = (((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i)) * ((p : ℚ) - 1)) * (p : ℚ) ^ a := by ring
  rw [hrearr, hgeom]

theorem w14LoFactor_pos {p e : ℕ} (hp : p.Prime) : 0 < w14LoFactor p e := by
  rw [w14LoFactor_eq hp]
  apply div_pos _ (by exact_mod_cast Nat.pow_pos hp.pos)
  have h1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hsig : (1 : ℚ) ≤ (sigma (p ^ e) : ℚ) := by
    rw [sigma_prime_pow_sum hp]
    have hmem : (0 : ℕ) ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i : ℕ => p ^ i) (fun i _ => Nat.zero_le _) hmem
    simp only [pow_zero] at hle
    exact_mod_cast hle
  linarith

theorem w14ratio_pos {p a : ℕ} (hp : p.Prime) :
    0 < (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) := by
  rw [← w14LoFactor_eq hp]; exact w14LoFactor_pos hp

theorem w14LoFactor_mono_step {p a : ℕ} (hp : p.Prime) :
    w14LoFactor p a ≤ w14LoFactor p (a + 1) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hpa : (0 : ℚ) < (p : ℚ) ^ a := pow_pos (by linarith) a
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  unfold w14LoFactor
  rw [div_le_div_iff₀ (mul_pos hpa hpm1) (mul_pos (pow_pos (by linarith) (a + 1)) hpm1)]
  have e1 : (p : ℚ) ^ (a + 1) = (p : ℚ) * (p : ℚ) ^ a := by rw [pow_succ']
  have e2 : (p : ℚ) ^ (a + 1 + 1) = (p : ℚ) * (p : ℚ) * (p : ℚ) ^ a := by
    rw [pow_succ', pow_succ']; ring
  rw [e1, e2]
  have hdiff : (0 : ℚ) ≤ ((p : ℚ) - 1) ^ 2 * (p : ℚ) ^ a :=
    mul_nonneg (sq_nonneg _) hpa.le
  nlinarith [hdiff, hpa, hp2]

theorem w14LoFactor_mono {p : ℕ} (hp : p.Prime) {a b : ℕ} (h : a ≤ b) :
    w14LoFactor p a ≤ w14LoFactor p b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := w14LoFactor_mono_step hp (a := a + k)
    exact le_trans (ih (by omega)) hstep

theorem w14_lo_le_ratio {p c v : ℕ} (hp : p.Prime) :
    w14LoFactor p (min v c) ≤ (sigma (p ^ v) : ℚ) / (p ^ v : ℚ) := by
  rw [← w14LoFactor_eq hp]
  exact w14LoFactor_mono hp (Nat.min_le_left v c)

theorem w14_ratio_le_hi {p c v : ℕ} (hp : p.Prime) :
    (sigma (p ^ v) : ℚ) / (p ^ v : ℚ) ≤ w14HiFactor p c (min v c) := by
  unfold w14HiFactor
  by_cases h : min v c < c
  · rw [if_pos h]
    have hv : min v c = v := by omega
    rw [hv]
    exact (w14LoFactor_eq hp).ge
  · rw [if_neg h]
    exact w508_sigma_prime_pow_div_le hp

/-- Right-associated 8-factor product monotonicity. -/
theorem w14_mul_le_8 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : ℚ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8)
    (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5)
    (ha6 : 0 ≤ a6) (ha7 : 0 ≤ a7) (ha8 : 0 ≤ a8)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4)
    (hb5 : 0 ≤ b5) (hb6 : 0 ≤ b6) (hb7 : 0 ≤ b7) :
    a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * a8)))))) ≤
      b1 * (b2 * (b3 * (b4 * (b5 * (b6 * (b7 * b8)))))) := by
  have s1 : a7 * a8 ≤ b7 * b8 := mul_le_mul h7 h8 ha8 hb7
  have s2 : a6 * (a7 * a8) ≤ b6 * (b7 * b8) :=
    mul_le_mul h6 s1 (mul_nonneg ha7 ha8) hb6
  have s3 : a5 * (a6 * (a7 * a8)) ≤ b5 * (b6 * (b7 * b8)) :=
    mul_le_mul h5 s2 (mul_nonneg ha6 (mul_nonneg ha7 ha8)) hb5
  have s4 : a4 * (a5 * (a6 * (a7 * a8))) ≤ b4 * (b5 * (b6 * (b7 * b8))) :=
    mul_le_mul h4 s3 (mul_nonneg ha5 (mul_nonneg ha6 (mul_nonneg ha7 ha8))) hb4
  have s5 : a3 * (a4 * (a5 * (a6 * (a7 * a8)))) ≤ b3 * (b4 * (b5 * (b6 * (b7 * b8)))) :=
    mul_le_mul h3 s4 (mul_nonneg ha4 (mul_nonneg ha5 (mul_nonneg ha6 (mul_nonneg ha7 ha8)))) hb3
  have s6 : a2 * (a3 * (a4 * (a5 * (a6 * (a7 * a8))))) ≤
      b2 * (b3 * (b4 * (b5 * (b6 * (b7 * b8))))) :=
    mul_le_mul h2 s5
      (mul_nonneg ha3 (mul_nonneg ha4 (mul_nonneg ha5 (mul_nonneg ha6 (mul_nonneg ha7 ha8))))) hb2
  exact mul_le_mul h1 s6
    (mul_nonneg ha2 (mul_nonneg ha3 (mul_nonneg ha4
      (mul_nonneg ha5 (mul_nonneg ha6 (mul_nonneg ha7 ha8)))))) hb1

theorem w14_I_eq_explicit {M : ℕ} (hM0 : 0 < M) (hpmax : w606PmaxLE23 M) (hodd : Odd M) :
    I M = [(sigma (3 ^ M.factorization 3) : ℚ) / (3 ^ M.factorization 3 : ℚ),
      (sigma (5 ^ M.factorization 5) : ℚ) / (5 ^ M.factorization 5 : ℚ),
      (sigma (7 ^ M.factorization 7) : ℚ) / (7 ^ M.factorization 7 : ℚ),
      (sigma (11 ^ M.factorization 11) : ℚ) / (11 ^ M.factorization 11 : ℚ),
      (sigma (13 ^ M.factorization 13) : ℚ) / (13 ^ M.factorization 13 : ℚ),
      (sigma (17 ^ M.factorization 17) : ℚ) / (17 ^ M.factorization 17 : ℚ),
      (sigma (19 ^ M.factorization 19) : ℚ) / (19 ^ M.factorization 19 : ℚ),
      (sigma (23 ^ M.factorization 23) : ℚ) / (23 ^ M.factorization 23 : ℚ)].prod := by
  have hMne : M ≠ 0 := by omega
  rw [w508_I_eq_prod hMne]
  have hsub : M.primeFactors ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hle : p ≤ 23 := hpmax p hpprime hpdvd
    have hne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := hpdvd
      omega
    have h2le : 2 ≤ p := hpprime.two_le
    interval_cases p <;> first
      | exact absurd rfl hne2
      | exact absurd hpprime (by decide)
      | simp
  have hprod : (∏ p ∈ M.primeFactors, (sigma (p ^ M.factorization p) : ℚ) /
        (p ^ M.factorization p : ℚ))
      = ∏ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ),
        (sigma (p ^ M.factorization p) : ℚ) / (p ^ M.factorization p : ℚ) := by
    refine Finset.prod_subset hsub (fun p _ hpnot => ?_)
    have hfac0 : M.factorization p = 0 := by
      by_cases hp : p.Prime
      · apply w12_fac_eq_zero_of_not_dvd hp hMne
        intro hdvd
        exact hpnot (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hMne⟩)
      · exact w12_fac_eq_zero_of_not_prime hp
    simp [hfac0]
  rw [hprod]
  rw [Finset.prod_insert (show (3 : ℕ) ∉ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) by simp),
    Finset.prod_insert (show (5 : ℕ) ∉ ({7, 11, 13, 17, 19, 23} : Finset ℕ) by simp),
    Finset.prod_insert (show (7 : ℕ) ∉ ({11, 13, 17, 19, 23} : Finset ℕ) by simp),
    Finset.prod_insert (show (11 : ℕ) ∉ ({13, 17, 19, 23} : Finset ℕ) by simp),
    Finset.prod_insert (show (13 : ℕ) ∉ ({17, 19, 23} : Finset ℕ) by simp),
    Finset.prod_insert (show (17 : ℕ) ∉ ({19, 23} : Finset ℕ) by simp),
    Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by simp),
    Finset.prod_singleton]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  ring

theorem w14_Ilo_le {M : ℕ} (hpmax : w606PmaxLE23 M) (hodd : Odd M) (hM0 : 0 < M) :
    w14Ilo (w12PatternCode M) ≤ I M := by
  obtain ⟨d3, d5, d7, d11, d13, d17, d19, d23⟩ := w14_code_digits M
  have h3 := w14_lo_le_ratio (p := 3) (c := 3) (v := M.factorization 3) (by norm_num)
  have h5 := w14_lo_le_ratio (p := 5) (c := 2) (v := M.factorization 5) (by norm_num)
  have h7 := w14_lo_le_ratio (p := 7) (c := 1) (v := M.factorization 7) (by norm_num)
  have h11 := w14_lo_le_ratio (p := 11) (c := 1) (v := M.factorization 11) (by norm_num)
  have h13 := w14_lo_le_ratio (p := 13) (c := 1) (v := M.factorization 13) (by norm_num)
  have h17 := w14_lo_le_ratio (p := 17) (c := 1) (v := M.factorization 17) (by norm_num)
  have h19 := w14_lo_le_ratio (p := 19) (c := 1) (v := M.factorization 19) (by norm_num)
  have h23 := w14_lo_le_ratio (p := 23) (c := 1) (v := M.factorization 23) (by norm_num)
  have hp3 := (w14LoFactor_pos (p := 3) (e := min (M.factorization 3) 3) (by norm_num)).le
  have hp5 := (w14LoFactor_pos (p := 5) (e := min (M.factorization 5) 2) (by norm_num)).le
  have hp7 := (w14LoFactor_pos (p := 7) (e := min (M.factorization 7) 1) (by norm_num)).le
  have hp11 := (w14LoFactor_pos (p := 11) (e := min (M.factorization 11) 1) (by norm_num)).le
  have hp13 := (w14LoFactor_pos (p := 13) (e := min (M.factorization 13) 1) (by norm_num)).le
  have hp17 := (w14LoFactor_pos (p := 17) (e := min (M.factorization 17) 1) (by norm_num)).le
  have hp19 := (w14LoFactor_pos (p := 19) (e := min (M.factorization 19) 1) (by norm_num)).le
  have hp23 := (w14LoFactor_pos (p := 23) (e := min (M.factorization 23) 1) (by norm_num)).le
  have hr3 := (w14ratio_pos (p := 3) (a := M.factorization 3) (by norm_num)).le
  have hr5 := (w14ratio_pos (p := 5) (a := M.factorization 5) (by norm_num)).le
  have hr7 := (w14ratio_pos (p := 7) (a := M.factorization 7) (by norm_num)).le
  have hr11 := (w14ratio_pos (p := 11) (a := M.factorization 11) (by norm_num)).le
  have hr13 := (w14ratio_pos (p := 13) (a := M.factorization 13) (by norm_num)).le
  have hr17 := (w14ratio_pos (p := 17) (a := M.factorization 17) (by norm_num)).le
  have hr19 := (w14ratio_pos (p := 19) (a := M.factorization 19) (by norm_num)).le
  have hr23 := (w14ratio_pos (p := 23) (a := M.factorization 23) (by norm_num)).le
  rw [w14_I_eq_explicit hM0 hpmax hodd]
  unfold w14Ilo
  rw [← d3, ← d5, ← d7, ← d11, ← d13, ← d17, ← d19, ← d23]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  exact w14_mul_le_8 h3 h5 h7 h11 h13 h17 h19 h23
    hp5 hp7 hp11 hp13 hp17 hp19 hp23 hr3 hr5 hr7 hr11 hr13 hr17 hr19

theorem w14_I_le_Ihi {M : ℕ} (hpmax : w606PmaxLE23 M) (hodd : Odd M) (hM0 : 0 < M) :
    I M ≤ w14Ihi (w12PatternCode M) := by
  obtain ⟨d3, d5, d7, d11, d13, d17, d19, d23⟩ := w14_code_digits M
  have h3 := w14_ratio_le_hi (p := 3) (c := 3) (v := M.factorization 3) (by norm_num)
  have h5 := w14_ratio_le_hi (p := 5) (c := 2) (v := M.factorization 5) (by norm_num)
  have h7 := w14_ratio_le_hi (p := 7) (c := 1) (v := M.factorization 7) (by norm_num)
  have h11 := w14_ratio_le_hi (p := 11) (c := 1) (v := M.factorization 11) (by norm_num)
  have h13 := w14_ratio_le_hi (p := 13) (c := 1) (v := M.factorization 13) (by norm_num)
  have h17 := w14_ratio_le_hi (p := 17) (c := 1) (v := M.factorization 17) (by norm_num)
  have h19 := w14_ratio_le_hi (p := 19) (c := 1) (v := M.factorization 19) (by norm_num)
  have h23 := w14_ratio_le_hi (p := 23) (c := 1) (v := M.factorization 23) (by norm_num)
  have hr3 := (w14ratio_pos (p := 3) (a := M.factorization 3) (by norm_num)).le
  have hr5 := (w14ratio_pos (p := 5) (a := M.factorization 5) (by norm_num)).le
  have hr7 := (w14ratio_pos (p := 7) (a := M.factorization 7) (by norm_num)).le
  have hr11 := (w14ratio_pos (p := 11) (a := M.factorization 11) (by norm_num)).le
  have hr13 := (w14ratio_pos (p := 13) (a := M.factorization 13) (by norm_num)).le
  have hr17 := (w14ratio_pos (p := 17) (a := M.factorization 17) (by norm_num)).le
  have hr19 := (w14ratio_pos (p := 19) (a := M.factorization 19) (by norm_num)).le
  have hr23 := (w14ratio_pos (p := 23) (a := M.factorization 23) (by norm_num)).le
  have hh3 : (0 : ℚ) ≤ w14HiFactor 3 3 (min (M.factorization 3) 3) :=
    le_trans hr3 h3
  have hh5 : (0 : ℚ) ≤ w14HiFactor 5 2 (min (M.factorization 5) 2) :=
    le_trans hr5 h5
  have hh7 : (0 : ℚ) ≤ w14HiFactor 7 1 (min (M.factorization 7) 1) :=
    le_trans hr7 h7
  have hh11 : (0 : ℚ) ≤ w14HiFactor 11 1 (min (M.factorization 11) 1) :=
    le_trans hr11 h11
  have hh13 : (0 : ℚ) ≤ w14HiFactor 13 1 (min (M.factorization 13) 1) :=
    le_trans hr13 h13
  have hh17 : (0 : ℚ) ≤ w14HiFactor 17 1 (min (M.factorization 17) 1) :=
    le_trans hr17 h17
  have hh19 : (0 : ℚ) ≤ w14HiFactor 19 1 (min (M.factorization 19) 1) :=
    le_trans hr19 h19
  have hh23 : (0 : ℚ) ≤ w14HiFactor 23 1 (min (M.factorization 23) 1) :=
    le_trans hr23 h23
  rw [w14_I_eq_explicit hM0 hpmax hodd]
  unfold w14Ihi
  rw [← d3, ← d5, ← d7, ← d11, ← d13, ← d17, ← d19, ← d23]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  exact w14_mul_le_8 h3 h5 h7 h11 h13 h17 h19 h23
    hr5 hr7 hr11 hr13 hr17 hr19 hr23 hh3 hh5 hh7 hh11 hh13 hh17 hh19

/-! ## 6. Finite kernel checks: determination and band -/

def w14Reps : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

@[reducible] def w14Filter (code qr : ℕ) : Prop :=
  w14Ilo code < 2 ∧ (2 * qr : ℚ) / (qr + 1) < w14Ihi code ∧ code ≠ 181 ∧
    ¬ (code = 699 ∧ qr = 29) ∧ ¬ qr ∣ w14Canon code

/-- Numerator/denominator parts of `w14LoFactor` over ℕ (kernel-`decide`-friendly;
`Rat.mul` is irreducible, so the finite check must avoid Rat arithmetic). -/
def w14LoNum (p e : ℕ) : ℕ := p ^ (e + 1) - 1

def w14LoDen (p e : ℕ) : ℕ := p ^ e * (p - 1)

theorem w14LoFactor_eq_div {p e : ℕ} (hp : p.Prime) :
    w14LoFactor p e = ((w14LoNum p e : ℕ) : ℚ) / ((w14LoDen p e : ℕ) : ℚ) := by
  have h1 : (1 : ℕ) ≤ p ^ (e + 1) := pow_pos hp.pos _
  have h2 : (1 : ℕ) ≤ p := le_trans one_le_two hp.two_le
  unfold w14LoFactor w14LoNum w14LoDen
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  ring_nf

def w14HiNum (p c e : ℕ) : ℕ := if e < c then p ^ (e + 1) - 1 else p

def w14HiDen (p c e : ℕ) : ℕ := if e < c then p ^ e * (p - 1) else p - 1

theorem w14HiFactor_eq_div {p c e : ℕ} (hp : p.Prime) :
    w14HiFactor p c e = ((w14HiNum p c e : ℕ) : ℚ) / ((w14HiDen p c e : ℕ) : ℚ) := by
  unfold w14HiFactor w14HiNum w14HiDen
  split_ifs with h
  · exact w14LoFactor_eq_div hp
  · rw [Nat.cast_sub (le_trans one_le_two hp.two_le), Nat.cast_one]

def w14IloNum (code : ℕ) : ℕ :=
  w14LoNum 3 (code % 4) * w14LoNum 5 ((code / 4) % 3) * w14LoNum 7 ((code / 12) % 2) *
    w14LoNum 11 ((code / 24) % 2) * w14LoNum 13 ((code / 48) % 2) *
    w14LoNum 17 ((code / 96) % 2) * w14LoNum 19 ((code / 192) % 2) *
    w14LoNum 23 ((code / 384) % 2)

def w14IloDen (code : ℕ) : ℕ :=
  w14LoDen 3 (code % 4) * w14LoDen 5 ((code / 4) % 3) * w14LoDen 7 ((code / 12) % 2) *
    w14LoDen 11 ((code / 24) % 2) * w14LoDen 13 ((code / 48) % 2) *
    w14LoDen 17 ((code / 96) % 2) * w14LoDen 19 ((code / 192) % 2) *
    w14LoDen 23 ((code / 384) % 2)

def w14IhiNum (code : ℕ) : ℕ :=
  w14HiNum 3 3 (code % 4) * w14HiNum 5 2 ((code / 4) % 3) * w14HiNum 7 1 ((code / 12) % 2) *
    w14HiNum 11 1 ((code / 24) % 2) * w14HiNum 13 1 ((code / 48) % 2) *
    w14HiNum 17 1 ((code / 96) % 2) * w14HiNum 19 1 ((code / 192) % 2) *
    w14HiNum 23 1 ((code / 384) % 2)

def w14IhiDen (code : ℕ) : ℕ :=
  w14HiDen 3 3 (code % 4) * w14HiDen 5 2 ((code / 4) % 3) * w14HiDen 7 1 ((code / 12) % 2) *
    w14HiDen 11 1 ((code / 24) % 2) * w14HiDen 13 1 ((code / 48) % 2) *
    w14HiDen 17 1 ((code / 96) % 2) * w14HiDen 19 1 ((code / 192) % 2) *
    w14HiDen 23 1 ((code / 384) % 2)

theorem w14Ilo_eq (code : ℕ) :
    w14Ilo code = ((w14IloNum code : ℕ) : ℚ) / ((w14IloDen code : ℕ) : ℚ) := by
  unfold w14Ilo w14IloNum w14IloDen
  simp only [List.prod_cons, List.prod_nil, mul_one, w14LoNum, w14LoDen,
    w14LoFactor_eq_div (show Nat.Prime 3 by norm_num),
    w14LoFactor_eq_div (show Nat.Prime 5 by norm_num),
    w14LoFactor_eq_div (show Nat.Prime 7 by norm_num),
    w14LoFactor_eq_div (show Nat.Prime 11 by norm_num),
    w14LoFactor_eq_div (show Nat.Prime 13 by norm_num),
    w14LoFactor_eq_div (show Nat.Prime 17 by norm_num),
    w14LoFactor_eq_div (show Nat.Prime 19 by norm_num),
    w14LoFactor_eq_div (show Nat.Prime 23 by norm_num),
    div_mul_div_comm]
  push_cast
  ring

theorem w14Ihi_eq (code : ℕ) :
    w14Ihi code = ((w14IhiNum code : ℕ) : ℚ) / ((w14IhiDen code : ℕ) : ℚ) := by
  unfold w14Ihi w14IhiNum w14IhiDen
  simp only [List.prod_cons, List.prod_nil, mul_one, w14HiNum, w14HiDen,
    w14HiFactor_eq_div (show Nat.Prime 3 by norm_num),
    w14HiFactor_eq_div (show Nat.Prime 5 by norm_num),
    w14HiFactor_eq_div (show Nat.Prime 7 by norm_num),
    w14HiFactor_eq_div (show Nat.Prime 11 by norm_num),
    w14HiFactor_eq_div (show Nat.Prime 13 by norm_num),
    w14HiFactor_eq_div (show Nat.Prime 17 by norm_num),
    w14HiFactor_eq_div (show Nat.Prime 19 by norm_num),
    w14HiFactor_eq_div (show Nat.Prime 23 by norm_num),
    div_mul_div_comm]
  push_cast
  ring

/-- The filter conditions over ℕ (kernel-`decide`-friendly form). -/
@[reducible] def w14FilterNat (code qr : ℕ) : Prop :=
  w14IloNum code < 2 * w14IloDen code ∧
    2 * qr * w14IhiDen code < w14IhiNum code * (qr + 1) ∧
    code ≠ 181 ∧ ¬ (code = 699 ∧ qr = 29) ∧ ¬ qr ∣ w14Canon code

theorem w14FilterNat_of_filter {code qr : ℕ} (h : w14Filter code qr) :
    w14FilterNat code qr := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hDlo : 0 < w14IloDen code := by
    unfold w14IloDen w14LoDen; positivity
  have hDhi : 0 < w14IhiDen code := by
    unfold w14IhiDen w14HiDen; positivity
  refine ⟨?_, ?_, h3, h4, h5⟩
  · rw [w14Ilo_eq] at h1
    rw [div_lt_iff₀ (by exact_mod_cast hDlo : (0 : ℚ) < (w14IloDen code : ℚ))] at h1
    exact_mod_cast h1
  · rw [w14Ihi_eq] at h2
    rw [div_lt_div_iff₀ (by positivity : (0 : ℚ) < (qr : ℚ) + 1)
      (by exact_mod_cast hDhi : (0 : ℚ) < (w14IhiDen code : ℚ))] at h2
    exact_mod_cast h2

def w14FilterBool (code qr : ℕ) : Bool := decide (w14FilterNat code qr)

def w14BandBool (code qr : ℕ) : Bool :=
  let L := (w14ExplList code qr).dedup
  let W := L.sum
  let B := w14Bits L
  decide (47 < w14Canon code * qr) && decide (94 ≤ W) &&
    ((B &&& ((2 ^ (W - 47) - 1) <<< 24)) == ((2 ^ (W - 47) - 1) <<< 24))

/-- Insertion sort (structural recursion, kernel-reducible). -/
def w14Ins (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | (y :: r) => if x ≤ y then x :: y :: r else y :: w14Ins x r

def w14ISort : List ℕ → List ℕ
  | [] => []
  | (x :: r) => w14Ins x (w14ISort r)

theorem w14_mem_ins {x a : ℕ} {l : List ℕ} : a ∈ w14Ins x l ↔ a = x ∨ a ∈ l := by
  induction l generalizing a with
  | nil => simp [w14Ins]
  | cons y r ih =>
    simp only [w14Ins, List.mem_cons]
    split_ifs with h
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

theorem w14_mem_isort {a : ℕ} {l : List ℕ} : a ∈ w14ISort l ↔ a ∈ l := by
  induction l with
  | nil => simp [w14ISort]
  | cons x r ih => simp [w14ISort, w14_mem_ins, ih]

/-- Finite determination check, pattern part only: for every code, the
divisors `≤47` of `C(code)` are exactly the pattern divisors. -/
def w14PatternDetBool : Bool :=
  (List.range 768).all fun code =>
    decide ((List.range 48).filter (fun d => decide (d ∣ w14Canon code)) =
      w14ISort (w12PatternDivisors code))

def w14BandAllBool : Bool :=
  (List.range 768).all fun code => w14Reps.all fun qr =>
    !(w14FilterBool code qr) || w14BandBool code qr

theorem w14_pattern_det_check : w14PatternDetBool = true := by decide

theorem w14_band_check : w14BandAllBool = true := by decide

theorem w14_pattern_det_apply {code d : ℕ} (hcode : code < 768) (hd : d ≤ 47) :
    d ∣ w14Canon code ↔ d ∈ w12PatternDivisors code := by
  have hcheck := w14_pattern_det_check
  unfold w14PatternDetBool at hcheck
  have h1 := List.all_eq_true.mp hcheck code (List.mem_range.mpr hcode)
  have heq := of_decide_eq_true h1
  have hmemFilter : d ∈ (List.range 48).filter (fun d => decide (d ∣ w14Canon code)) ↔
      d ∣ w14Canon code := by
    simp only [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨-, hdec⟩; exact of_decide_eq_true hdec
    · intro hdvd
      refine ⟨by omega, ?_⟩
      rw [decide_eq_true_eq]; exact hdvd
  have h2 : d ∈ (List.range 48).filter (fun d => decide (d ∣ w14Canon code)) ↔
      d ∈ w14ISort (w12PatternDivisors code) := by rw [heq]
  rw [w14_mem_isort] at h2
  exact hmemFilter.symm.trans h2

theorem w14PatternDivisors_le47 {code d : ℕ} (hd : d ∈ w12PatternDivisors code) :
    d ≤ 47 := by
  unfold w12PatternDivisors at hd
  exact of_decide_eq_true (List.mem_filter.mp hd).2

/-- Analytic `q`-extension: for prime `q`, `d ∣ C(code)*q ↔ d ∈ explicitList(code,q)`
for `d ≤ 47`. If `q ∤ d`, coprimality gives `d ∣ C(code)`; if `q ∣ d`, cancel `q`. -/
theorem w14_explList_dvd {code q d : ℕ} (hcode : code < 768) (hq : q.Prime)
    (hd47 : d ≤ 47) :
    d ∣ w14Canon code * q ↔ d ∈ w14ExplList code q := by
  unfold w14ExplList
  simp only [List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · intro hdvd
    by_cases hqd : q ∣ d
    · obtain ⟨e, rfl⟩ := hqd
      have he47 : e ≤ 47 := le_trans (Nat.le_mul_of_pos_left e hq.pos) hd47
      have heC : e ∣ w14Canon code := by
        have h1 : q * e ∣ q * w14Canon code := by
          rw [mul_comm q (w14Canon code)]; exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h1
      have heP : e ∈ w12PatternDivisors code :=
        (w14_pattern_det_apply hcode he47).mp heC
      refine Or.inr ⟨⟨e, heP, rfl⟩, ?_⟩
      rw [decide_eq_true_eq]; exact hd47
    · have hcop : Nat.Coprime d q :=
        Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr hqd)
      have hdC : d ∣ w14Canon code := hcop.dvd_of_dvd_mul_right hdvd
      exact Or.inl ((w14_pattern_det_apply hcode hd47).mp hdC)
  · rintro (hdP | ⟨⟨e, heP, rfl⟩, _⟩)
    · exact dvd_trans ((w14_pattern_det_apply hcode hd47).mpr hdP) (Dvd.intro q rfl)
    · have he47 : e ≤ 47 := w14PatternDivisors_le47 heP
      have heC : e ∣ w14Canon code := (w14_pattern_det_apply hcode he47).mpr heP
      have h1 : q * e ∣ q * w14Canon code := Nat.mul_dvd_mul_left q heC
      rwa [mul_comm q (w14Canon code)] at h1

theorem w14_band_apply {code qr : ℕ} (hcode : code < 768) (hqr : qr ∈ w14Reps)
    (hf : w14Filter code qr) : w14BandBool code qr = true := by
  have hcheck := w14_band_check
  unfold w14BandAllBool at hcheck
  have h1 := List.all_eq_true.mp hcheck code (List.mem_range.mpr hcode)
  have h2 := List.all_eq_true.mp h1 qr hqr
  have hfbool : w14FilterBool code qr = true := by
    unfold w14FilterBool
    rw [decide_eq_true_eq]; exact w14FilterNat_of_filter hf
  simpa [hfbool] using h2

theorem w14_band_of_bool {code qr : ℕ} (h : w14BandBool code qr = true) :
    47 < w14Canon code * qr ∧
    94 ≤ ∑ d ∈ w12ExplicitB47 code qr, d ∧
    Set.Icc 24 ((∑ d ∈ w12ExplicitB47 code qr, d) - 24) ⊆
      Sumset (w12ExplicitB47 code qr) := by
  have hfin : (w14ExplList code qr).dedup.toFinset = w12ExplicitB47 code qr := by
    rw [w14Explicit_eq]
    ext x
    simp [List.mem_dedup]
  have hsumEq : ∑ d ∈ w12ExplicitB47 code qr, d =
      (w14ExplList code qr).dedup.sum := by
    rw [← hfin, w12_sum_toFinset (List.nodup_dedup _)]
  have h47 : 47 < w14Canon code * qr :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have hW : 94 ≤ (w14ExplList code qr).dedup.sum :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have hMask : (w14Bits (w14ExplList code qr).dedup) &&&
      ((2 ^ ((w14ExplList code qr).dedup.sum - 47) - 1) <<< 24) =
      ((2 ^ ((w14ExplList code qr).dedup.sum - 47) - 1) <<< 24) :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  refine ⟨h47, by rw [hsumEq]; exact hW, ?_⟩
  intro x hx
  obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
  rw [hsumEq] at hx2
  have htestMask : (((2 ^ ((w14ExplList code qr).dedup.sum - 47) - 1) <<< 24)).testBit x = true := by
    rw [Nat.testBit_shiftLeft]
    simp only [Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hx1, by omega⟩
  have htestB : (w14Bits (w14ExplList code qr).dedup).testBit x = true := by
    have hcong := congrArg (fun n : ℕ => n.testBit x) hMask
    simp only [Nat.testBit_land] at hcong
    rw [htestMask] at hcong
    simpa using hcong
  have hxsub : x ∈ subsums (w14ExplList code qr).dedup :=
    w14_mem_subsums_iff.mpr htestB
  have hxsum := w12_mem_sumset_of_mem_subsums (List.nodup_dedup _) hxsub
  rwa [hfin] at hxsum

/-! ## 7. `47 < M*q` from admissibility -/

theorem w14_Mq_gt47 {M q : ℕ} (hadm : w606Adm M q) : 47 < M * q := by
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, hthr, -⟩ := hadm
  have hq3 : 3 ≤ q := by
    obtain ⟨k, hk⟩ := hqodd
    have h2 := hq.two_le
    omega
  by_contra hle
  push_neg at hle
  have hMle : M ≤ 15 := by
    have h1 : 3 * M ≤ M * q := by
      rw [mul_comm M q]
      exact mul_le_mul_of_nonneg_right hq3 (Nat.zero_le _)
    omega
  have hthr32 : (3 : ℚ) / 2 ≤ (2 * q : ℚ) / (q + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hq3q : (3 : ℚ) ≤ q := by exact_mod_cast hq3
    linarith
  interval_cases M <;> first
    | exact absurd hModd (by decide)
    | skip
  · have hIM : I 1 = 1 := by norm_num [I, sigma]
    rw [hIM] at hthr; linarith
  · have hIM : I 3 = 4 / 3 := by norm_num [I, sigma]
    rw [hIM] at hthr; linarith
  · have hIM : I 5 = 6 / 5 := by norm_num [I, sigma]
    rw [hIM] at hthr; linarith
  · have hIM : I 7 = 8 / 7 := by norm_num [I, sigma]
    rw [hIM] at hthr; linarith
  · have hIM : I 9 = 13 / 9 := by
      have hsig : sigma 9 = 13 := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
          sigma_prime_pow_sum (by norm_num : (3 : ℕ).Prime)]
        norm_num [Finset.sum_range_succ]
      unfold I; rw [hsig]; norm_num
    rw [hIM] at hthr; linarith
  · have hIM : I 11 = 12 / 11 := by norm_num [I, sigma]
    rw [hIM] at hthr; linarith
  · have hIM : I 13 = 14 / 13 := by norm_num [I, sigma]
    rw [hIM] at hthr; linarith
  · have hIM : I 15 = 8 / 5 := by
      have hsig : sigma 15 = 24 := by
        rw [show (15 : ℕ) = 3 * 5 by norm_num, sigma_mul_of_coprime (by decide)]
        norm_num [sigma]
      unfold I; rw [hsig]; norm_num
    rw [hIM] at hthr
    rw [div_lt_iff₀ (show (0 : ℚ) < (q : ℚ) + 1 by positivity)] at hthr
    have hq4 : (q : ℚ) < 4 := by linarith
    have hq4' : q < 4 := by exact_mod_cast hq4
    interval_cases q
    exact hqn (by decide)

/-! ## 8. Determination of `B47 (M*q)` -/

theorem w14_q_mem_reps {q : ℕ} (hq : q.Prime) (hqodd : Odd q) (hq47 : q ≤ 47) :
    q ∈ w14Reps := by
  have h2 : 2 ≤ q := hq.two_le
  interval_cases q <;> first
    | exact absurd hq (by decide)
    | exact absurd hqodd (by decide)
    | (unfold w14Reps; decide)

theorem w14_not_dvd_canon {M r : ℕ} (hpmax : w606PmaxLE23 M) (hodd : Odd M)
    (hM0 : 0 < M) (hr : r.Prime) (hrn : ¬ r ∣ M) :
    ¬ r ∣ w14Canon (w12PatternCode M) := by
  have hMne : M ≠ 0 := by omega
  have hMfac0 : M.factorization r = 0 := w12_fac_eq_zero_of_not_dvd hr hMne hrn
  have hCfac0 : (w14Canon (w12PatternCode M)).factorization r = 0 := by
    by_cases hmem : r ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ)
    · rw [w14Canon_fac_mem hmem, w14_digit_code_mem hmem, hMfac0]; simp
    · exact w14Canon_fac_notmem hr hmem
  intro hdvd
  have h1le : 1 ≤ (w14Canon (w12PatternCode M)).factorization r :=
    (hr.dvd_iff_one_le_factorization (w14Canon_pos _).ne').mp hdvd
  omega

theorem w14_B47_eq {M q : ℕ} (hpmax : w606PmaxLE23 M) (hodd : Odd M) (hM0 : 0 < M)
    (hq : q.Prime) (hqn : ¬ q ∣ M) (hMq47 : 47 < M * q) :
    w606B47 (M * q) = w12ExplicitB47 (w12PatternCode M) q := by
  have hcode : w12PatternCode M < 768 := w12PatternCode_lt M
  ext d
  simp only [w606B47, Nat.mem_properDivisors, Finset.mem_filter, w14Explicit_eq,
    List.mem_toFinset]
  constructor
  · rintro ⟨⟨hdvd, _hdlt⟩, hd47⟩
    have hd0 : d ≠ 0 := by
      have hpos : 0 < M * q := Nat.mul_pos hM0 hq.pos
      exact (Nat.pos_of_dvd_of_pos hdvd hpos).ne'
    exact (w14_explList_dvd hcode hq hd47).mp
      ((w14_dvd_Mq_iff hpmax hodd hM0 hq hqn hd0 hd47).mp hdvd)
  · intro hdmem
    have hd47 : d ≤ 47 := w14ExplList_le47 hdmem
    have hdpos : 0 < d := w14ExplList_pos hq.pos hdmem
    have hdvdC : d ∣ w14Canon (w12PatternCode M) * q :=
      (w14_explList_dvd hcode hq hd47).mpr hdmem
    have hdvd : d ∣ M * q :=
      (w14_dvd_Mq_iff hpmax hodd hM0 hq hqn hdpos.ne' hd47).mpr hdvdC
    exact ⟨⟨hdvd, by omega⟩, hd47⟩

/-! ## 9. βa/βb from code values, threshold monotonicity -/

theorem w14_betaA_of_code {M : ℕ} (h : w12PatternCode M = 181) : w8BetaA M := by
  obtain ⟨d3, d5, d7, d11, d13, d17, d19, d23⟩ := w14_code_digits M
  rw [h] at d3 d5 d7 d11 d13 d17 d19 d23
  unfold w8BetaA
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem w14_betaB_of_code {M : ℕ} (h : w12PatternCode M = 699) : w8BetaB M := by
  obtain ⟨d3, d5, d7, d11, d13, d17, d19, d23⟩ := w14_code_digits M
  rw [h] at d3 d5 d7 d11 d13 d17 d19 d23
  unfold w8BetaB
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem w14_thr_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    (2 * a : ℚ) / (a + 1) ≤ (2 * b : ℚ) / (b + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hab : (a : ℚ) ≤ b := by exact_mod_cast h
  nlinarith

/-! ## 10. Main theorem -/

theorem w14_w12EnumProp : w12EnumProp := by
  intro M q hadm hpmax hA hB29
  have hq : q.Prime := hadm.1
  have hqn : ¬ q ∣ M := hadm.2.1
  have hqodd : Odd q := hadm.2.2.1
  have hM0 : 0 < M := hadm.2.2.2.1
  have hModd : Odd M := hadm.2.2.2.2.1
  have hthr : (2 * q : ℚ) / (q + 1) < I M := hadm.2.2.2.2.2.2.1
  have hIlt2 : I M < 2 := hadm.2.2.2.2.2.2.2
  have hMq47 : 47 < M * q := w14_Mq_gt47 hadm
  have hBeq : w606B47 (M * q) = w12ExplicitB47 (w12PatternCode M) q :=
    w14_B47_eq hpmax hModd hM0 hq hqn hMq47
  have hcode : w12PatternCode M < 768 := w12PatternCode_lt M
  have hIlolt2 : w14Ilo (w12PatternCode M) < 2 :=
    lt_of_le_of_lt (w14_Ilo_le hpmax hModd hM0) hIlt2
  have hIhi : I M ≤ w14Ihi (w12PatternCode M) := w14_I_le_Ihi hpmax hModd hM0
  have hcode181 : w12PatternCode M ≠ 181 :=
    fun h => hA (w14_betaA_of_code h)
  have hcode699 : ¬ (w12PatternCode M = 699 ∧ q = 29) :=
    fun h => hB29 ⟨w14_betaB_of_code h.1, h.2⟩
  have hband2 : 94 ≤ ∑ d ∈ w12ExplicitB47 (w12PatternCode M) q, d ∧
      Set.Icc 24 ((∑ d ∈ w12ExplicitB47 (w12PatternCode M) q, d) - 24) ⊆
        Sumset (w12ExplicitB47 (w12PatternCode M) q) := by
    by_cases hq47 : q ≤ 47
    · have hqr : q ∈ w14Reps := w14_q_mem_reps hq hqodd hq47
      have hf : w14Filter (w12PatternCode M) q :=
        ⟨hIlolt2, lt_of_lt_of_le hthr hIhi, hcode181, hcode699,
          w14_not_dvd_canon hpmax hModd hM0 hq hqn⟩
      obtain ⟨-, h94, hsub⟩ := w14_band_of_bool (w14_band_apply hcode hqr hf)
      exact ⟨h94, hsub⟩
    · have hqgt : 47 < q := by omega
      have hqr53 : (53 : ℕ) ∈ w14Reps := by unfold w14Reps; decide
      have h53ndvdM : ¬ (53 : ℕ) ∣ M := by
        intro h53
        have hle := hpmax 53 (by norm_num) h53
        omega
      have h53le : 53 ≤ q := by
        by_contra hlt
        push_neg at hlt
        interval_cases q <;> norm_num at hq
      have hthr53 : (2 * (53 : ℕ) : ℚ) / ((53 : ℕ) + 1) < w14Ihi (w12PatternCode M) := by
        have hmono : (2 * (53 : ℕ) : ℚ) / ((53 : ℕ) + 1) ≤ (2 * q : ℚ) / (q + 1) :=
          w14_thr_mono (by norm_num) h53le
        exact lt_of_le_of_lt hmono (lt_of_lt_of_le hthr hIhi)
      have hf : w14Filter (w12PatternCode M) 53 :=
        ⟨hIlolt2, hthr53, hcode181, by simp,
          w14_not_dvd_canon hpmax hModd hM0 (by norm_num) h53ndvdM⟩
      have hband53 := w14_band_of_bool (w14_band_apply hcode hqr53 hf)
      have hexpEq : w12ExplicitB47 (w12PatternCode M) q =
          w12ExplicitB47 (w12PatternCode M) 53 := by
        rw [w14Explicit_gt47 hqgt, w14Explicit_gt47 (by norm_num)]
      rw [hexpEq]
      obtain ⟨-, h94, hsub⟩ := hband53
      exact ⟨h94, hsub⟩
  refine ⟨hBeq, hband2.2, by have h94 := hband2.1; omega, by omega⟩

/-- Headline corollary: `w8BaseEnum` unconditional. -/
theorem w14_w8BaseEnum : w8BaseEnum := w12_w8BaseEnum_of_enumProp w14_w12EnumProp

end Erdos470
