import Erdos470.CheckerPrimeFull
import Erdos470.StarFin
import Erdos470.WindowGrid7
import Erdos470.Delta1QD
import Mathlib.Tactic

/-!
# Wave19_02 (H2 plumbing, final assembly): discharge CoreR + DeltaWindowQ

Integrated headline (`CheckerPrimeFull.lean:1399`)
`w21_w8FitExc_of_checkerprime_f` is modulo `w18ExactSumCoreR_cpf`
(renamed copy), the six Checker′ tuple cores, and `w17DeltaWindowQ`;
its sibling `w21_w8FitExc_of_cores` (`CheckerPrimeFull.lean:1384`)
takes the six primed cores directly.

Now proved in tree:
* native CoreR unconditional: `StarFin.w19_exactSumCoreR_unconditional :
  w18ExactSumCoreR` (`StarFin.lean:617`), where `w18ExactSumCoreR` is
  `ExactSumFinal.lean:47`.
* `w17DeltaWindowQ` unconditional: `WindowGrid7.w20grid_w17DeltaWindowQ_proved`
  (`WindowGrid7.lean:112`); `w17DeltaWindowQ` is the single def at
  `StepCost53c.lean:104`, used by both files.

Shape match (CoreR): `w18ExactSumCoreR_cpf` (`CheckerPrimeFull.lean:255`)
vs `w18ExactSumCoreR` (`ExactSumFinal.lean:47`) — after renaming the
constant, the bodies are textually identical (verified by a normalized
diff: `K=53` both branches, `276<D`, explicit `1≤D.factorization p`,
explicit support existential, same sum). Hence the Props are equal by
`rfl` up to unfolding the two defs, and the StarFin term transports
definitionally (`w22_coreR_cpf_proved` below; `w22_coreR_cpf_eq`).

Result: `w22_w8FitExc_of_cores` — `w8FitExc` modulo exactly the six
primed tuple cores `w18MidTuple{Gap,Window,Delta1}{A,B}'_f`.
`w22_w8FitExc_of_components` is the §11-component form (eight
hypotheses Gap1000′/BMID′/WindowGrid′/Delta1Tuple′ × A/B), via the
integrated `w21_w8FitExc_of_checkerprime_f`. The Bonus section below
further proves the two Delta1′ cores directly, leaving exactly four
cores (`w22_w8FitExc_of_gap_window`, `w22_w8FitExc_of_components_noDelta1`).

Delta1Tuple′ vs Delta1QD: shapes do **not** align (see the .md §3 for
the exact mismatch table). `w18Delta1QD` (`StepCost53e.lean:60`, proved
as `Delta1QD.w18Delta1QD_proved`) is the `q∣D`, `D>10^8`, square
(`∀p, Even (D.factorization p)`) branch; the tuple cores
`w18MidTupleDelta1{A,B}'_f` / `w18Delta1TuplePrime{A,B}` are the
`¬q∣D`, `D≤10^8`, no-square branch at explicit β tuples. The two
antecedent sets are disjoint, so no transport from `w18Delta1QD_proved`
exists. (Inside CheckerPrimeFull §3/§7 the complementary `q∣D` tuple
case is vacuous by the `v_q` cap.) The Bonus section proves
Delta1Tuple′ directly by the β I-sentinel bound instead, reducing the
six cores to four.
-/

namespace Erdos470

open Finset

/-- Shape match: the `_cpf` copy and the ExactSumFinal original are
definitionally equal Props (bodies identical after renaming). -/
theorem w22_coreR_cpf_eq : w18ExactSumCoreR_cpf = w18ExactSumCoreR := rfl

/-- Native CoreR in the `_cpf` shape needed by `CheckerPrimeFull`,
discharged by the integrated StarFin theorem. -/
theorem w22_coreR_cpf_proved : w18ExactSumCoreR_cpf :=
  w19_exactSumCoreR_unconditional

/-- `w17DeltaWindowQ` in the (single, shared) integrated shape,
discharged by the WindowGrid7 theorem. -/
theorem w22_w17DeltaWindowQ_proved : w17DeltaWindowQ :=
  w20grid_w17DeltaWindowQ_proved

/-- **Final assembly (six primed cores only)**: `w8FitExc` from exactly
`w18MidTuple{Gap,Window,Delta1}{A,B}'_f`. CoreR is discharged by
`w22_coreR_cpf_proved`, `w17DeltaWindowQ` by
`w22_w17DeltaWindowQ_proved`; everything else is the integrated
headline `w21_w8FitExc_of_cores`. -/
theorem w22_w8FitExc_of_cores (hgapA : w18MidTupleGapA'_f)
    (hwinA : w18MidTupleWindowA'_f) (hdelA : w18MidTupleDelta1A'_f)
    (hgapB : w18MidTupleGapB'_f) (hwinB : w18MidTupleWindowB'_f)
    (hdelB : w18MidTupleDelta1B'_f) : w8FitExc :=
  w21_w8FitExc_of_cores w22_coreR_cpf_proved hgapA hwinA hdelA
    hgapB hwinB hdelB w22_w17DeltaWindowQ_proved

/-- **Final assembly (§11 components form)**: `w8FitExc` from exactly
Gap1000′/BMID′/WindowGrid′/Delta1Tuple′ × A/B (eight hypotheses), via
the integrated `w21_w8FitExc_of_checkerprime_f` with CoreR and
DeltaWindowQ discharged as above. -/
theorem w22_w8FitExc_of_components (hgap1000A : w18Gap1000PrimeA)
    (hbmidA : w18BMIDPrimeA) (hwinA : w18WindowGridPrimeA)
    (hdelA : w18Delta1TuplePrimeA) (hgap1000B : w18Gap1000PrimeB)
    (hbmidB : w18BMIDPrimeB) (hwinB : w18WindowGridPrimeB)
    (hdelB : w18Delta1TuplePrimeB) : w8FitExc :=
  w21_w8FitExc_of_checkerprime_f w22_coreR_cpf_proved hgap1000A hbmidA
    hwinA hdelA hgap1000B hbmidB hwinB hdelB w22_w17DeltaWindowQ_proved

/-! ## Bonus: Delta1Tuple′ cores proved directly (not via `w18Delta1QD`)

`w18Delta1QD` does not apply (disjoint branch/range/square hypothesis;
see header and .md §3). Instead the tuple Δ=1 cores are proved by the
`StepCost53e` I-bound mechanism (`w18_delta1_false_of_not_dvd`) with the
explicit β sentinels `w12_I_le_betaA/B` in place of the generic
`B < 2 - 10⁻⁸`: at tuple range `D > 276` already gives
`B·D < 2D - 1` (βa: `2 - 17017/8640 = 263/8640`, `263·277 > 8640`;
βb: `2 - 7429/3840 = 251/3840`, `251·277 > 3840`), contradicting
`σ(D) + 1 = 2D` via `I(D) ≤ I(Mc)`. Only `D ∣ Mc·q`, `¬q∣D`, `276<D`,
`σ(D)+1=2D` and the exponent ranges are used. -/

/-- Generic Δ=1 exclusion from an `I(M) ≤ B` bound with `B·D < 2D-1`
(the `StepCost53e:29` argument with the size hypothesis replaced by the
explicit product bound). -/
theorem w22_delta1_false_of_I_le {M D : ℕ} {B : ℚ} (hMne : M ≠ 0)
    (hDne : D ≠ 0) (hDM : D ∣ M) (hI : I M ≤ B)
    (hBD : B * (D : ℚ) < 2 * (D : ℚ) - 1) (hΔ : sigma D + 1 = 2 * D) :
    False := by
  have hIle : I D ≤ I M := w17_I_le_of_dvd hMne hDne hDM
  have hσeq : (sigma D : ℚ) = (D : ℚ) * I D := by
    unfold I
    field_simp
  have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hDne
  have hσlt : (sigma D : ℚ) < 2 * (D : ℚ) - 1 := by
    rw [hσeq]
    calc (D : ℚ) * I D ≤ B * (D : ℚ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_trans hIle hI) hDpos.le
      _ < 2 * (D : ℚ) - 1 := hBD
  have hΔQ : (sigma D : ℚ) + 1 = 2 * (D : ℚ) := by exact_mod_cast hΔ
  linarith

/-- βa tuple is `w8BetaA` (factorisations of the explicit product). -/
theorem w22_tupleA_beta {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    w8BetaA (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) := by
  have hsp : ∀ p : ℕ, p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 →
      p.Prime := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hf3 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 3 = 1 := by
    simp [Nat.factorization_mul, Nat.factorization_pow,
      hsp 3 (Or.inl rfl), hsp 7 (Or.inr (Or.inl rfl)),
      hsp 11 (Or.inr (Or.inr (Or.inl rfl))),
      hsp 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hsp 17 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have hf5 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 5 = 0 := by
    simp [Nat.factorization_mul, Nat.factorization_pow,
      hsp 3 (Or.inl rfl), hsp 7 (Or.inr (Or.inl rfl)),
      hsp 11 (Or.inr (Or.inr (Or.inl rfl))),
      hsp 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hsp 17 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have hf7 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 7 = a := by
    simp [Nat.factorization_mul, Nat.factorization_pow,
      hsp 3 (Or.inl rfl), hsp 7 (Or.inr (Or.inl rfl)),
      hsp 11 (Or.inr (Or.inr (Or.inl rfl))),
      hsp 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hsp 17 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have hf11 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 11 = b := by
    simp [Nat.factorization_mul, Nat.factorization_pow,
      hsp 3 (Or.inl rfl), hsp 7 (Or.inr (Or.inl rfl)),
      hsp 11 (Or.inr (Or.inr (Or.inl rfl))),
      hsp 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hsp 17 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have hf13 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 13 = c := by
    simp [Nat.factorization_mul, Nat.factorization_pow,
      hsp 3 (Or.inl rfl), hsp 7 (Or.inr (Or.inl rfl)),
      hsp 11 (Or.inr (Or.inr (Or.inl rfl))),
      hsp 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hsp 17 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have hf17 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 17 = d := by
    simp [Nat.factorization_mul, Nat.factorization_pow,
      hsp 3 (Or.inl rfl), hsp 7 (Or.inr (Or.inl rfl)),
      hsp 11 (Or.inr (Or.inr (Or.inl rfl))),
      hsp 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hsp 17 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have hf19 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 19 = 0 := by
    simp [Nat.factorization_mul, Nat.factorization_pow,
      hsp 3 (Or.inl rfl), hsp 7 (Or.inr (Or.inl rfl)),
      hsp 11 (Or.inr (Or.inr (Or.inl rfl))),
      hsp 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hsp 17 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have hf23 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 23 = 0 := by
    simp [Nat.factorization_mul, Nat.factorization_pow,
      hsp 3 (Or.inl rfl), hsp 7 (Or.inr (Or.inl rfl)),
      hsp 11 (Or.inr (Or.inr (Or.inl rfl))),
      hsp 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hsp 17 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf3]; omega
  · rw [hf5]; omega
  · rw [hf7]; omega
  · rw [hf11]; omega
  · rw [hf13]; omega
  · rw [hf17]; omega
  · rw [hf19]; omega
  · rw [hf23]; omega

/-- βb tuple is `w8BetaB` (factorisations of the explicit product). -/
theorem w22_tupleB_beta {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    w8BetaB (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
  have hsp : ∀ p : ℕ, p = 3 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 23 →
      p.Prime := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h3' := hsp 3 (Or.inl rfl)
  have h11' := hsp 11 (Or.inr (Or.inl rfl))
  have h17' := hsp 17 (Or.inr (Or.inr (Or.inl rfl)))
  have h19' := hsp 19 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h23' := hsp 23 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hf3 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 3 = a := by
    simp [Nat.factorization_mul, Nat.factorization_pow, h3', h11', h17', h19', h23']
  have hf5 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 5 = 0 := by
    simp [Nat.factorization_mul, Nat.factorization_pow, h3', h11', h17', h19', h23']
  have hf7 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 7 = 0 := by
    simp [Nat.factorization_mul, Nat.factorization_pow, h3', h11', h17', h19', h23']
  have hf11 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 11 = b := by
    simp [Nat.factorization_mul, Nat.factorization_pow, h3', h11', h17', h19', h23']
  have hf13 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 13 = 0 := by
    simp [Nat.factorization_mul, Nat.factorization_pow, h3', h11', h17', h19', h23']
  have hf17 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 17 = c := by
    simp [Nat.factorization_mul, Nat.factorization_pow, h3', h11', h17', h19', h23']
  have hf19 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 19 = d := by
    simp [Nat.factorization_mul, Nat.factorization_pow, h3', h11', h17', h19', h23']
  have hf23 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 23 = e := by
    simp [Nat.factorization_mul, Nat.factorization_pow, h3', h11', h17', h19', h23']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf3]; omega
  · rw [hf5]; omega
  · rw [hf7]; omega
  · rw [hf11]; omega
  · rw [hf13]; omega
  · rw [hf17]; omega
  · rw [hf19]; omega
  · rw [hf23]; omega

/-- βa tuple has `w606PmaxLE23` (prime divisors of the product are
among `{3,7,11,13,17}`). -/
theorem w22_tupleA_pmaxLE23 {a b c d : ℕ} :
    w606PmaxLE23 (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) := by
  intro p hp hpD
  rcases hp.dvd_mul.mp hpD with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · have hp3 : p = 3 :=
            w18_eq_of_prime_dvd_prime_f hp (by norm_num) h
          omega
        · have hp7 : p = 7 :=
            w18_eq_of_prime_dvd_prime_f hp (by norm_num) (hp.dvd_of_dvd_pow h)
          omega
      · have hp11 : p = 11 :=
          w18_eq_of_prime_dvd_prime_f hp (by norm_num) (hp.dvd_of_dvd_pow h)
        omega
    · have hp13 : p = 13 :=
        w18_eq_of_prime_dvd_prime_f hp (by norm_num) (hp.dvd_of_dvd_pow h)
      omega
  · have hp17 : p = 17 :=
      w18_eq_of_prime_dvd_prime_f hp (by norm_num) (hp.dvd_of_dvd_pow h)
    omega

/-- βb tuple has `w606PmaxLE23` (prime divisors among `{3,11,17,19,23}`). -/
theorem w22_tupleB_pmaxLE23 {a b c d e : ℕ} :
    w606PmaxLE23 (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
  intro p hp hpD
  rcases hp.dvd_mul.mp hpD with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · have hp3 : p = 3 :=
            w18_eq_of_prime_dvd_prime_f hp (by norm_num) (hp.dvd_of_dvd_pow h)
          omega
        · have hp11 : p = 11 :=
            w18_eq_of_prime_dvd_prime_f hp (by norm_num) (hp.dvd_of_dvd_pow h)
          omega
      · have hp17 : p = 17 :=
          w18_eq_of_prime_dvd_prime_f hp (by norm_num) (hp.dvd_of_dvd_pow h)
        omega
    · have hp19 : p = 19 :=
        w18_eq_of_prime_dvd_prime_f hp (by norm_num) (hp.dvd_of_dvd_pow h)
      omega
  · have hp23 : p = 23 :=
      w18_eq_of_prime_dvd_prime_f hp (by norm_num) (hp.dvd_of_dvd_pow h)
    omega

/-- **Delta1′ βa core proved**: tuple Δ=1, `q∤D` exclusion via the
βa I-sentinel (not via `w18Delta1QD`, whose branch is disjoint). -/
theorem w22_MidTupleDelta1A'_proved : w18MidTupleDelta1A'_f := by
  intro a b c d q D ha hb hc hdd hqmem hDdvd h276 _hle1e8 _hDlt _hres hσ hqnD
  have ha1 : 1 ≤ a := by obtain ⟨i, -, hi⟩ := List.mem_range'.mp ha; omega
  have hb1 : 1 ≤ b := by obtain ⟨i, -, hi⟩ := List.mem_range'.mp hb; omega
  have hc1 : 1 ≤ c := by obtain ⟨i, -, hi⟩ := List.mem_range'.mp hc; omega
  have hd1 : 1 ≤ d := by obtain ⟨i, -, hi⟩ := List.mem_range'.mp hdd; omega
  have hq : q.Prime := w18_prime_of_mem_QsA_f hqmem
  have hDM : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := by
    have hcop : Nat.Coprime D q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqnD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvd
  have hodd : Odd (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) :=
    (((by norm_num : Odd 3).mul (by norm_num : Odd 7).pow).mul
      (by norm_num : Odd 11).pow).mul (by norm_num : Odd 13).pow |>.mul
        (by norm_num : Odd 17).pow
  have hI : I (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) ≤ 17017 / 8640 :=
    w12_I_le_betaA (by positivity) hodd w22_tupleA_pmaxLE23
      (w22_tupleA_beta ha1 hb1 hc1 hd1)
  have hD276Q : (276 : ℚ) < (D : ℚ) := by exact_mod_cast h276
  have hBD : (17017 / 8640 : ℚ) * (D : ℚ) < 2 * (D : ℚ) - 1 := by linarith
  exact w22_delta1_false_of_I_le (by positivity) (by omega) hDM hI hBD hσ

/-- **Delta1′ βb core proved**: tuple Δ=1, `q∤D` exclusion via the
βb I-sentinel (not via `w18Delta1QD`, whose branch is disjoint). -/
theorem w22_MidTupleDelta1B'_proved : w18MidTupleDelta1B'_f := by
  intro a b c d e q D ha hb hc hdd he hqmem hDdvd h276 _hle1e8 _hDlt _hres hσ hqnD
  have ha3 : 3 ≤ a := by obtain ⟨i, -, hi⟩ := List.mem_range'.mp ha; omega
  have hb1 : 1 ≤ b := by obtain ⟨i, -, hi⟩ := List.mem_range'.mp hb; omega
  have hc1 : 1 ≤ c := by obtain ⟨i, -, hi⟩ := List.mem_range'.mp hc; omega
  have hd1 : 1 ≤ d := by obtain ⟨i, -, hi⟩ := List.mem_range'.mp hdd; omega
  have he1 : 1 ≤ e := by obtain ⟨i, -, hi⟩ := List.mem_range'.mp he; omega
  have hq : q.Prime := w18_prime_of_mem_QsB_f hqmem
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
    have hcop : Nat.Coprime D q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqnD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvd
  have hodd : Odd (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) :=
    ((((by norm_num : Odd 3).pow).mul (by norm_num : Odd 11).pow).mul
      (by norm_num : Odd 17).pow).mul (by norm_num : Odd 19).pow |>.mul
        (by norm_num : Odd 23).pow
  have hI : I (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) ≤ 7429 / 3840 :=
    w12_I_le_betaB (by positivity) hodd w22_tupleB_pmaxLE23
      (w22_tupleB_beta ha3 hb1 hc1 hd1 he1)
  have hD276Q : (276 : ℚ) < (D : ℚ) := by exact_mod_cast h276
  have hBD : (7429 / 3840 : ℚ) * (D : ℚ) < 2 * (D : ℚ) - 1 := by linarith
  exact w22_delta1_false_of_I_le (by positivity) (by omega) hDM hI hBD hσ

/-- **Final assembly, four cores only**: `w8FitExc` from exactly
Gap′/Window′ × A/B, the Delta1′ cores now discharged above. -/
theorem w22_w8FitExc_of_gap_window (hgapA : w18MidTupleGapA'_f)
    (hwinA : w18MidTupleWindowA'_f)
    (hgapB : w18MidTupleGapB'_f) (hwinB : w18MidTupleWindowB'_f) :
    w8FitExc :=
  w22_w8FitExc_of_cores hgapA hwinA w22_MidTupleDelta1A'_proved
    hgapB hwinB w22_MidTupleDelta1B'_proved

/-- **Final assembly, component form, Delta1Tuple′ discharged**:
`w8FitExc` from exactly Gap1000′/BMID′/WindowGrid′ × A/B (six
hypotheses). The Delta1Tuple′ components are the same Props as the
Delta1′ cores (identical bodies), supplied by
`w22_MidTupleDelta1{A,B}'_proved`. -/
theorem w22_w8FitExc_of_components_noDelta1 (hgap1000A : w18Gap1000PrimeA)
    (hbmidA : w18BMIDPrimeA) (hwinA : w18WindowGridPrimeA)
    (hgap1000B : w18Gap1000PrimeB) (hbmidB : w18BMIDPrimeB)
    (hwinB : w18WindowGridPrimeB) : w8FitExc :=
  w22_w8FitExc_of_components hgap1000A hbmidA hwinA
    w22_MidTupleDelta1A'_proved hgap1000B hbmidB hwinB
    w22_MidTupleDelta1B'_proved

end Erdos470
