import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Regime-I density bound (R): the slack / (★) ⟺ (R) equivalence layer

Transplantable scratch for Erdos470 gap A.  Uses the existing
`Erdos470.Psi M x = ∑ d ∈ M.divisors, (if d < x then d else 0)`
(so `Psi M (D + 1) = ∑ e ∣ M, e ≤ D` is the paper's `Ψ'_M(D)`),
`Erdos470.deficiency`, and PROOF_STATUS §1.2d/§1.3:

* `slack M D = Ψ'_M(D) − 2D + 24` (in `ℤ`);
* `slack M D ≥ 0 ⟺ (★)` at `D`;
* for **consecutive** divisors `D' < D` of `M`:
  `slack M D = slack M D' + 2D' − D`;
* propagation and the first-failure lemma;
* with `g(y) = 2 − 2/y − ∑ e ∣ M, e < y, 1/e` (in `ℚ`) and `y = M / D`:
  `(M : ℚ) · g(y) = slack M D + d(M) − 24`, hence
  `(★)` at `D` `⟺` `(M : ℚ) · g(y) ≥ d(M) − 24` — the equivalence (R);
* `g(y) ≥ 0` for `1 ≤ y ≤ 11` when `M` is odd (no other hypothesis),
  and consequently `(★)` whenever `M / D ≤ 11` and `d(M) ≤ 24`.

The remaining gap to (R) itself is exactly the quantitative lower bound
on `g(y)` for `y > 11` with `d(M) > 24` (PROOF_STATUS §1.2d item 3);
nothing here assumes it.
-/
namespace Erdos470

/-- The slack `slack(D) := Ψ'_M(D) − 2D + 24`, in `ℤ` (PROOF_STATUS §1.2d).
Here `Ψ'_M(D) = Psi M (D + 1)` in the project's `Psi` convention. -/
def slack (M D : ℕ) : ℤ := (Psi M (D + 1) : ℤ) - 2 * (D : ℤ) + 24

/-- `D' < D` are consecutive divisors of `M`: both divide `M` and no divisor
of `M` lies strictly between them. -/
def ConsecutiveDivisors (M D' D : ℕ) : Prop :=
  D' ∈ M.divisors ∧ D ∈ M.divisors ∧ D' < D ∧
    ∀ e ∈ M.divisors, ¬ (D' < e ∧ e < D)

/-- The density function of (R) (PROOF_STATUS §1.2d/§1.3):
`g(y) := 2 − 2/y − ∑_{e ∣ M, e < y} 1/e`, in `ℚ`. -/
def gFun (M y : ℕ) : ℚ :=
  2 - 2 / (y : ℚ) - ∑ e ∈ M.divisors.filter (fun e => e < y), ((e : ℚ))⁻¹

/-- `(★)` at `D` is literally `slack M D ≥ 0`. -/
theorem slack_nonneg_iff_star (M D : ℕ) :
    0 ≤ slack M D ↔ (2 : ℤ) * (D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  unfold slack
  constructor <;> intro h <;> linarith

/-- `Psi M (D + 1) = Psi M (D' + 1) + D` for consecutive divisors `D' < D`:
the divisors `≤ D` are those `≤ D'` together with `D` itself. -/
theorem Psi_succ_of_consecutive {M D' D : ℕ} (h : ConsecutiveDivisors M D' D) :
    Psi M (D + 1) = Psi M (D' + 1) + D := by
  obtain ⟨hD', hD, hlt, hbetween⟩ := h
  rw [Psi_eq_sum_filter M D, Psi_eq_sum_filter M D']
  have hset : M.divisors.filter (fun e => e ≤ D)
      = insert D (M.divisors.filter (fun e => e ≤ D')) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨he, heD⟩
      by_cases heq : e = D
      · exact Or.inl heq
      · refine Or.inr ⟨he, ?_⟩
        rcases lt_trichotomy e D' with h1 | h1 | h1
        · omega
        · omega
        · exfalso
          exact hbetween e he ⟨h1, by omega⟩
    · rintro (rfl | ⟨he, heD'⟩)
      · exact ⟨hD, le_refl _⟩
      · exact ⟨he, le_trans heD' (le_of_lt hlt)⟩
  have hnotin : D ∉ M.divisors.filter (fun e => e ≤ D') := by
    simp only [Finset.mem_filter]
    omega
  rw [hset, Finset.sum_insert hnotin]
  simp [Nat.add_comm]

/-- **Slack recursion** (PROOF_STATUS §1.2d): for consecutive divisors
`D' < D` of `M`, `slack(D) = slack(D') + 2D' − D` (in `ℤ`). -/
theorem slack_rec_of_consecutive {M D' D : ℕ} (h : ConsecutiveDivisors M D' D) :
    slack M D = slack M D' + 2 * (D' : ℤ) - (D : ℤ) := by
  have hPsi : (Psi M (D + 1) : ℤ) = (Psi M (D' + 1) : ℤ) + (D : ℤ) := by
    exact_mod_cast Psi_succ_of_consecutive h
  unfold slack
  linarith

/-- **Slack propagation**: if `slack(D') ≥ 0` and `D ≤ 2D' + slack(D')`
then `slack(D) ≥ 0`. -/
theorem slack_nonneg_of_le {M D' D : ℕ} (h : ConsecutiveDivisors M D' D)
    (_hprev : 0 ≤ slack M D') (hle : (D : ℤ) ≤ 2 * (D' : ℤ) + slack M D') :
    0 ≤ slack M D := by
  rw [slack_rec_of_consecutive h]
  linarith [_hprev, hle]

/-- **First-failure lemma**: if `slack(D') ≥ 0` at the previous divisor
`D'` but `slack(D) < 0`, then the jump must exceed doubling against the
available slack: `2D' < D` and `slack(D') < D − 2D'`. -/
theorem slack_first_failure {M D' D : ℕ} (h : ConsecutiveDivisors M D' D)
    (hprev : 0 ≤ slack M D') (hfail : slack M D < 0) :
    2 * (D' : ℤ) < (D : ℤ) ∧ slack M D' < (D : ℤ) - 2 * (D' : ℤ) := by
  have hrec := slack_rec_of_consecutive h
  constructor <;> linarith

/-- `slack(1) = 23` for `M ≠ 0` (the only divisor `≤ 1` of `M` is `1`). -/
theorem slack_one {M : ℕ} (hM : M ≠ 0) : slack M 1 = 23 := by
  have hPsi : Psi M (1 + 1) = 1 := by
    rw [Psi_eq_sum_filter M 1]
    have hset : M.divisors.filter (fun e => e ≤ 1) = {1} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hele⟩
        have hepos : 0 < e :=
          Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) (Nat.pos_of_ne_zero hM)
        omega
      · rintro rfl
        exact ⟨Nat.mem_divisors.mpr ⟨one_dvd M, hM⟩, le_refl 1⟩
    rw [hset, Finset.sum_singleton]
    simp
  unfold slack
  rw [hPsi]
  norm_num

/-- Pairing identity behind (R): for `y = M / D`,
`M · ∑_{e ∣ M, e < y} 1/e = σ(M) − Ψ'_M(D)` in `ℚ`
(The map `e ↦ M / e` sends `{e ∣ M : e < y}` bijectively to `{f ∣ M : D < f}`.) -/
theorem lt_div_iff_div_lt {M a b : ℕ} (ha0 : 0 < a) (ha : a ∣ M)
    (hb0 : 0 < b) (hb : b ∣ M) : a < M / b ↔ b < M / a := by
  have hMa : a * (M / a) = M := Nat.mul_div_cancel' ha
  have hMb : b * (M / b) = M := Nat.mul_div_cancel' hb
  constructor
  · intro h
    have h1 : a * b < M := by
      have hlt := (Nat.mul_lt_mul_right hb0).mpr h
      rwa [Nat.mul_comm (M / b) b, hMb] at hlt
    refine lt_of_mul_lt_mul_left (a := a) ?_ (Nat.zero_le a)
    rw [hMa]
    exact h1
  · intro h
    have h1 : b * a < M := by
      have hlt := (Nat.mul_lt_mul_right ha0).mpr h
      rwa [Nat.mul_comm (M / a) a, hMa] at hlt
    refine lt_of_mul_lt_mul_left (a := b) ?_ (Nat.zero_le b)
    rw [hMb]
    exact h1

/-- `M / (M / f) = f` when `f ∣ M`. -/
theorem div_div_of_dvd {M f : ℕ} (hM : 0 < M) (hf : f ∣ M) : M / (M / f) = f := by
  have h1 : (M / f) * f = M := Nat.div_mul_cancel hf
  have hfpos : 0 < f := Nat.pos_of_dvd_of_pos hf hM
  have hgpos : 0 < M / f := Nat.div_pos (Nat.le_of_dvd hM hf) hfpos
  apply Nat.div_eq_of_lt_le <;> nlinarith [h1]

/-- **Pairing identity**: `M · ∑_{e ∣ M, e < M/D} 1/e = σ(M) − Ψ'_M(D)` in `ℚ`. -/
theorem mul_recip_sum_eq {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD : D ∣ M) :
    (M : ℚ) * (∑ e ∈ M.divisors.filter (fun e => e < M / D), ((e : ℚ))⁻¹)
      = (sigma M : ℚ) - (Psi M (D + 1) : ℚ) := by
  have hMne : M ≠ 0 := Nat.ne_of_gt hM
  -- termwise: `M * e⁻¹ = (M / e : ℕ)` in `ℚ`
  have hterm : ∀ e ∈ M.divisors.filter (fun e => e < M / D),
      (M : ℚ) * ((e : ℚ))⁻¹ = ((M / e : ℕ) : ℚ) := by
    intro e he
    have heM : e ∣ M := (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
    have he0 : (e : ℚ) ≠ 0 := by
      have : 0 < e := Nat.pos_of_dvd_of_pos heM hM
      exact_mod_cast Nat.ne_of_gt this
    rw [Nat.cast_div heM he0, div_eq_mul_inv]
  -- bijection `e ↦ M / e` onto `{f ∣ M : D < f}`
  have hbij : (∑ e ∈ M.divisors.filter (fun e => e < M / D), ((M / e : ℕ) : ℚ))
      = ∑ f ∈ M.divisors.filter (fun f => D < f), (f : ℚ) := by
    refine Finset.sum_bij (fun e _ => M / e) ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hediv, helt⟩ := Finset.mem_filter.mp he
      have heM : e ∣ M := (Nat.mem_divisors.mp hediv).1
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos heM hM
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd heM, hMne⟩
      · exact (lt_div_iff_div_lt hD0 hD he0 heM).mpr helt
    · intro a₁ ha₁ a₂ ha₂ h
      have h1 : a₁ ∣ M := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha₁).1).1
      have h2 : a₂ ∣ M := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha₂).1).1
      exact (Nat.div_eq_iff_eq_of_dvd_dvd hMne h1 h2).mp h
    · intro f hf
      obtain ⟨hfdiv, hDf⟩ := Finset.mem_filter.mp hf
      have hfM : f ∣ M := (Nat.mem_divisors.mp hfdiv).1
      have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfM hM
      refine ⟨M / f, ?_, div_div_of_dvd hM hfM⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hfM, hMne⟩
      · -- `M / f < M / D ⟺ D < M / (M / f) = f`
        have hpos : 0 < M / f := Nat.div_pos (Nat.le_of_dvd hM hfM) hf0
        have hkey := (lt_div_iff_div_lt hpos (Nat.div_dvd_of_dvd hfM) hD0 hD).mpr
        apply hkey
        rw [div_div_of_dvd hM hfM]
        exact hDf
    · intro e _
      rfl
  -- partition of all divisors at `D`
  have hpart : (∑ f ∈ M.divisors.filter (fun f => f ≤ D), (f : ℚ))
      + (∑ f ∈ M.divisors.filter (fun f => D < f), (f : ℚ))
      = ∑ f ∈ M.divisors, (f : ℚ) := by
    have h := Finset.sum_filter_add_sum_filter_not M.divisors (fun f => f ≤ D)
      (fun f => (f : ℚ))
    simp only [not_le] at h
    exact h
  have hPsiQ : (Psi M (D + 1) : ℚ)
      = ∑ f ∈ M.divisors.filter (fun f => f ≤ D), (f : ℚ) := by
    rw [Psi_eq_sum_filter M D, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun f _ => by simp)
  have hsigQ : (sigma M : ℚ) = ∑ f ∈ M.divisors, (f : ℚ) := by
    unfold sigma
    rw [Nat.cast_sum]
  have hleft : (M : ℚ) * (∑ e ∈ M.divisors.filter (fun e => e < M / D), ((e : ℚ))⁻¹)
      = ∑ f ∈ M.divisors.filter (fun f => D < f), (f : ℚ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
    exact hbij
  rw [hleft, hsigQ, hPsiQ]
  linarith [hpart]

/-- **The (R) equation**: `(M : ℚ) · g(M/D) = slack(M,D) + d(M) − 24` in `ℚ`,
where `d(M) = deficiency M`. -/
theorem mul_gFun_eq {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD : D ∣ M) :
    (M : ℚ) * gFun M (M / D)
      = ((slack M D : ℤ) : ℚ) + ((deficiency M : ℤ) : ℚ) - 24 := by
  have hpair := mul_recip_sum_eq hM hD0 hD
  have hypos : 0 < M / D := Nat.div_pos (Nat.le_of_dvd hM hD) hD0
  have hMD : ((M / D : ℕ) : ℚ) * (D : ℚ) = (M : ℚ) := by
    have h : (M / D) * D = M := Nat.div_mul_cancel hD
    exact_mod_cast h
  have h2y : (M : ℚ) * (2 / ((M / D : ℕ) : ℚ)) = 2 * (D : ℚ) := by
    have hy0 : (((M / D : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hypos
    field_simp
    linarith [hMD]
  have hdefQ : ((deficiency M : ℤ) : ℚ) = 2 * (M : ℚ) - (sigma M : ℚ) := by
    unfold deficiency
    push_cast
    ring
  have hslackQ : ((slack M D : ℤ) : ℚ)
      = (Psi M (D + 1) : ℚ) - 2 * (D : ℚ) + 24 := by
    unfold slack
    push_cast
    ring
  have hexp : (M : ℚ) * gFun M (M / D)
      = 2 * (M : ℚ) - (M : ℚ) * (2 / ((M / D : ℕ) : ℚ))
        - (M : ℚ) * (∑ e ∈ M.divisors.filter (fun e => e < M / D), ((e : ℚ))⁻¹) := by
    unfold gFun
    ring
  rw [hexp, hslackQ, hdefQ]
  linarith [hpair, h2y]

/-- **The (★) ⟺ (R) equivalence** at a divisor `D` of `M` (with `y = M / D`):
`slack(D) ≥ 0 ⟺ (M : ℚ) · g(y) ≥ d(M) − 24`. -/
theorem slack_nonneg_iff_mul_gFun_ge {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD : D ∣ M) :
    0 ≤ slack M D ↔ ((deficiency M : ℤ) : ℚ) - 24 ≤ (M : ℚ) * gFun M (M / D) := by
  have heq := mul_gFun_eq hM hD0 hD
  constructor
  · intro h
    have hq : (0 : ℚ) ≤ ((slack M D : ℤ) : ℚ) := by exact_mod_cast h
    linarith [heq]
  · intro h
    have hq : (0 : ℚ) ≤ ((slack M D : ℤ) : ℚ) := by linarith [heq]
    exact_mod_cast hq

/-- `(★)` at `D` ⟺ `(R)`: `2D − 24 ≤ Ψ'_M(D) ⟺ M · g(M/D) ≥ d(M) − 24`. -/
theorem star_iff_mul_gFun_ge {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD : D ∣ M) :
    ((2 : ℤ) * (D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ))
      ↔ ((deficiency M : ℤ) : ℚ) - 24 ≤ (M : ℚ) * gFun M (M / D) := by
  rw [← slack_nonneg_iff_star M D]
  exact slack_nonneg_iff_mul_gFun_ge hM hD0 hD

/-- At `y = M` (i.e. `D = 1`): `M · g(M) = d(M) − 1`, since `slack(1) = 23`. -/
theorem mul_gFun_self {M : ℕ} (hM : 0 < M) :
    (M : ℚ) * gFun M M = ((deficiency M : ℤ) : ℚ) - 1 := by
  have h := mul_gFun_eq (M := M) (D := 1) hM (by omega) (one_dvd M)
  rw [slack_one (Nat.ne_of_gt hM)] at h
  simp only [Nat.div_one] at h
  push_cast at h
  linarith [h]

/-- For odd `M`, the reciprocal divisor sum below `y` is at most the sum over
all odd `e < y` (every odd number `< y` bounds the odd divisors of `M`). -/
lemma recip_sum_le_odd_range {M y : ℕ} (hodd : Odd M) :
    (∑ e ∈ M.divisors.filter (fun e => e < y), ((e : ℚ))⁻¹)
      ≤ ∑ e ∈ Finset.filter Odd (Finset.range y), ((e : ℚ))⁻¹ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨hediv, helt⟩ := Finset.mem_filter.mp he
    have heM : e ∣ M := (Nat.mem_divisors.mp hediv).1
    refine Finset.mem_filter.mpr ⟨?_, Odd.of_dvd_nat hodd heM⟩
    exact Finset.mem_range.mpr helt
  · intro e _ _
    positivity

/-- **`g(y) ≥ 0` for `1 ≤ y ≤ 11`, with no hypothesis beyond `M` odd**
(PROOF_STATUS §1.3): `∑_{e ∣ M, e < y} 1/e ≤ 1 + ∑_{odd 3 ≤ f < y} 1/f ≤ 2 − 2/y`
for `y ≤ 11`. -/
theorem gFun_nonneg_of_le_eleven {M y : ℕ} (hodd : Odd M)
    (hy1 : 1 ≤ y) (hy11 : y ≤ 11) : 0 ≤ gFun M y := by
  have hle := recip_sum_le_odd_range (M := M) (y := y) hodd
  unfold gFun
  interval_cases y <;> norm_num [Finset.sum_filter, Finset.sum_range_succ] at hle ⊢ <;> linarith [hle]

/-- **Consequence**: if `M` is odd, `D ∣ M` with `M / D ≤ 11`, and `d(M) ≤ 24`,
then `(★)` holds at `D` (via `g(y) ≥ 0` and the (R) equivalence). -/
theorem star_of_div_le_eleven {M D : ℕ} (hM : 0 < M) (hodd : Odd M)
    (hD0 : 0 < D) (hD : D ∣ M) (hy : M / D ≤ 11)
    (hd : deficiency M ≤ 24) :
    (2 : ℤ) * (D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  rw [star_iff_mul_gFun_ge hM hD0 hD]
  have hy1 : 1 ≤ M / D := Nat.div_pos (Nat.le_of_dvd hM hD) hD0
  have hg : 0 ≤ gFun M (M / D) := gFun_nonneg_of_le_eleven hodd hy1 hy
  have hMg : (0 : ℚ) ≤ (M : ℚ) * gFun M (M / D) := by
    apply mul_nonneg (by positivity) hg
  have hdq : ((deficiency M : ℤ) : ℚ) - 24 ≤ 0 := by
    have : (((deficiency M : ℤ) : ℚ)) ≤ 24 := by exact_mod_cast hd
    linarith
  linarith

/-- First failure in `(★)` language: if `(★)` holds at the previous divisor
`D'` but fails at the consecutive divisor `D`, then `2D' < D` and the
available slack at `D'` is smaller than the doubling defect `D − 2D'`. -/
theorem star_first_failure {M D' D : ℕ} (h : ConsecutiveDivisors M D' D)
    (hstar' : (2 : ℤ) * (D' : ℤ) - 24 ≤ (Psi M (D' + 1) : ℤ))
    (hfail : ¬ ((2 : ℤ) * (D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ))) :
    2 * (D' : ℤ) < (D : ℤ) ∧ slack M D' < (D : ℤ) - 2 * (D' : ℤ) := by
  have hprev : 0 ≤ slack M D' := (slack_nonneg_iff_star M D').mpr hstar'
  have hfail' : slack M D < 0 :=
    lt_of_not_ge (fun hc => hfail ((slack_nonneg_iff_star M D).mp hc))
  exact slack_first_failure h hprev hfail'

/-- **Doubling implies `(★)` everywhere** (PROOF_STATUS §1.2d consequence 1):
if every consecutive pair of divisors of `M` satisfies `D ≤ 2D'`, then
`slack(D) ≥ 0` — hence `(★)` — at every divisor `D` of `M`.  Proved by strong
induction on `D`, taking the predecessor to be the largest divisor `< D`. -/
theorem slack_nonneg_all_of_doubling {M : ℕ}
    (hdoub : ∀ D' D : ℕ, ConsecutiveDivisors M D' D → (D : ℤ) ≤ 2 * (D' : ℤ)) :
    ∀ D ∈ M.divisors, 0 ≤ slack M D := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro hDmem
    have hMne : M ≠ 0 := (Nat.mem_divisors.mp hDmem).2
    have hDpos : 0 < D :=
      Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hDmem) (Nat.pos_of_ne_zero hMne)
    by_cases hD1 : D = 1
    · subst hD1
      rw [slack_one hMne]
      norm_num
    · have hDgt1 : 1 < D := by omega
      set S := M.divisors.filter (fun e => e < D) with hSdef
      have hSne : S.Nonempty :=
        ⟨1, Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨one_dvd M, hMne⟩, hDgt1⟩⟩
      set D' := S.max' hSne with hD'def
      have hD'memS : D' ∈ S := Finset.max'_mem S hSne
      have hD'div : D' ∈ M.divisors := (Finset.mem_filter.mp hD'memS).1
      have hD'lt : D' < D := (Finset.mem_filter.mp hD'memS).2
      have hcons : ConsecutiveDivisors M D' D := by
        refine ⟨hD'div, hDmem, hD'lt, ?_⟩
        intro e he hbetween
        have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, hbetween.2⟩
        have hle := Finset.le_max' S e heS
        omega
      have hprev : 0 ≤ slack M D' := ih D' hD'lt hD'div
      have hle2 : (D : ℤ) ≤ 2 * (D' : ℤ) := hdoub D' D hcons
      exact slack_nonneg_of_le hcons hprev (by linarith)

end Erdos470
