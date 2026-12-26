import Erdos470.RmaxLift
import Mathlib.Tactic

/-!
# Wave-7 W7-H — cap-276 finite enumeration for (Rmax)/(Rmax71) base slices

Scratch, transplantable, ZERO `sorry`, no `native_decide`. Namespace `Erdos470`,
all new names `w7*`.

Strategy (see wave7_08_cap276.md):
* For `D ∣ M`, `M` odd, `pmax(M) ≤ 23`, `D < q`, `2q/(q+1) < I(M)`, the capped
  pattern `β_p = min(v_p(M), K_p(D))` determines `Ψ'_M(D)`
  (`w508_Psi_eq_capped`), and admissibility transfers to
  `2D/(D+1) < ∏ f*_p` (`w508_twoD_div_lt_prod_relFactor`), where `f*` is the
  actual factor below the cap and the sentinel `p/(p-1)` at/above it.
* Finitely many patterns (primes `3,5,7,11,13,17,19,23`, options per prime
  `v_p(D) ≤ γ_p ≤ K_p(D)`) are checked by a pruned DFS `decide`
  (`w7CheckD`, target `Ψ' ≥ 2D + 47`) for the 45 values of `D > 47`, `D ≤ 276`
  with `σ(D) < 2D + 47`.  The remaining `D` are covered by `Ψ'_M(D) ≥ σ(D)`
  (`w03_psi_ge_sigma`).  This proves, for `D ≤ 276`: `slack ≥ 71` when
  `D > 47`, and `slack ≥ 0` for all `D` (24-grace).
-/

namespace Erdos470

/-- The odd primes `≤ 23`. -/
def w7P8 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]

/-! ## Computable cap exponent (fuel recursion, kernel-reducible) -/

/-- Auxiliary loop for `w7CapExp`: `pow = p^k` invariant is maintained by caller. -/
def w7CapGo (p D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => k
  | fuel + 1, k, pow => if pow * p ≤ D then w7CapGo p D fuel (k + 1) (pow * p) else k

/-- Computable `max{k : p^k ≤ D}` (fuel `D`). -/
def w7CapExp (p D : ℕ) : ℕ := w7CapGo p D D 0 1

theorem w7CapGo_pow_le_max {p D : ℕ} :
    ∀ (fuel k pow : ℕ), pow = p ^ k →
      p ^ (w7CapGo p D fuel k pow) ≤ max pow D := by
  intro fuel
  induction fuel with
  | zero => intro k pow h; simp [w7CapGo, h]
  | succ fuel ih =>
    intro k pow h
    rw [w7CapGo]
    by_cases hle : pow * p ≤ D
    · rw [if_pos hle]
      have hpow' : pow * p = p ^ (k + 1) := by rw [h, pow_succ']; ring
      have hih := ih (k + 1) (pow * p) hpow'
      have hmax : max (pow * p) D = D := max_eq_right hle
      rw [hmax] at hih
      exact le_trans hih (le_max_right _ _)
    · rw [if_neg hle, h]
      exact le_max_left _ _

theorem w7CapGo_eq_or_lt {p D : ℕ} :
    ∀ (fuel k pow : ℕ), pow = p ^ k →
      w7CapGo p D fuel k pow = k + fuel ∨ D < p ^ (w7CapGo p D fuel k pow + 1) := by
  intro fuel
  induction fuel with
  | zero => intro k pow _; left; simp [w7CapGo]
  | succ fuel ih =>
    intro k pow h
    rw [w7CapGo]
    by_cases hle : pow * p ≤ D
    · rw [if_pos hle]
      have hpow' : pow * p = p ^ (k + 1) := by rw [h, pow_succ']; ring
      rcases ih (k + 1) (pow * p) hpow' with h1 | h2
      · left; omega
      · right; exact h2
    · rw [if_neg hle]
      right
      have : p ^ (k + 1) = pow * p := by rw [h]; exact pow_succ p k
      rw [this]
      exact Nat.lt_of_not_ge hle

/-- Characterization of the computable cap: `p^r ≤ D < p^(r+1)` for `2 ≤ p`, `1 ≤ D`. -/
theorem w7CapExp_spec {p D : ℕ} (hp : 2 ≤ p) (hD : 1 ≤ D) :
    p ^ (w7CapExp p D) ≤ D ∧ D < p ^ (w7CapExp p D + 1) := by
  have h1 : p ^ (w7CapExp p D) ≤ D := by
    have h : p ^ (w7CapGo p D D 0 1) ≤ max 1 D := w7CapGo_pow_le_max D 0 1 rfl
    rw [show max 1 D = D from (max_eq_right hD)] at h
    exact h
  refine ⟨h1, ?_⟩
  have hcase : w7CapGo p D D 0 1 = 0 + D ∨ D < p ^ (w7CapGo p D D 0 1 + 1) :=
    w7CapGo_eq_or_lt D 0 1 rfl
  rcases hcase with h2 | h2
  · exfalso
    simp only [Nat.zero_add] at h2
    have hlt : D < 2 ^ D := Nat.lt_two_pow_self
    have hle2 : 2 ^ D ≤ p ^ D := Nat.pow_le_pow_left hp D
    have h1' : p ^ D ≤ D := by
      have : w7CapExp p D = D := h2
      rwa [this] at h1
    omega
  · exact h2

/-- The computable cap agrees with `Nat.log` (hence with `w508CapExp`). -/
theorem w7CapExp_eq_log {p D : ℕ} (hp : 2 ≤ p) :
    w7CapExp p D = Nat.log p D := by
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · subst hD0
    simp [w7CapExp, w7CapGo]
  · obtain ⟨hlo, hhi⟩ := w7CapExp_spec hp hDpos
    have hloglo : p ^ Nat.log p D ≤ D := Nat.pow_log_le_self p (Nat.ne_of_gt hDpos)
    have hloghi : D < p ^ (Nat.log p D + 1) := Nat.lt_pow_succ_log_self (by omega) D
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : p ^ (w7CapExp p D + 1) ≤ p ^ Nat.log p D :=
        Nat.pow_le_pow_right (by omega) h
      omega
    · have : p ^ (Nat.log p D + 1) ≤ p ^ w7CapExp p D :=
        Nat.pow_le_pow_right (by omega) h
      omega

theorem w7CapExp_eq_w508CapExp {p D : ℕ} (hp : 2 ≤ p) :
    w7CapExp p D = w508CapExp p D := w7CapExp_eq_log hp

/-! ## Computable prime exponent in `D` (fuel recursion) -/

/-- Count the exponent of `p` in `m`, with fuel. -/
def w7CountExp (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if p ∣ m then 1 + w7CountExp p fuel (m / p) else 0

/-- `v_p(D)` computed with fuel `D`. -/
def w7Exp (p D : ℕ) : ℕ := w7CountExp p D D

theorem w7CountExp_spec {p : ℕ} (hp : p.Prime) :
    ∀ (fuel m : ℕ), m ≠ 0 → m ≤ fuel →
      p ^ (w7CountExp p fuel m) ∣ m ∧ ¬ p ∣ (m / p ^ (w7CountExp p fuel m)) := by
  intro fuel
  induction fuel with
  | zero => intro m hm0 hm; omega
  | succ fuel ih =>
    intro m hm0 hm
    rw [w7CountExp]
    by_cases hpdvd : p ∣ m
    · rw [if_pos hpdvd]
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hmp0 : m / p ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hmpos hpdvd) hp.pos).ne'
      have hmp_le : m / p ≤ fuel := by
        have h1 : m / p < m := Nat.div_lt_self hmpos hp.one_lt
        omega
      obtain ⟨h1, h2⟩ := ih (m / p) hmp0 hmp_le
      constructor
      · have he : p ^ (1 + w7CountExp p fuel (m / p)) = p * p ^ (w7CountExp p fuel (m / p)) := by
          rw [pow_add, pow_one]
        rw [he]
        exact dvd_trans (Nat.mul_dvd_mul_left p h1) (dvd_of_eq (Nat.mul_div_cancel' hpdvd))
      · have he : m / p ^ (1 + w7CountExp p fuel (m / p)) = (m / p) / p ^ (w7CountExp p fuel (m / p)) := by
          rw [pow_add, pow_one, Nat.div_div_eq_div_mul]
        rw [he]
        exact h2
    · rw [if_neg hpdvd]
      simp [hpdvd]

/-- The computed exponent is the factorization exponent. -/
theorem w7Exp_eq_factorization {p D : ℕ} (hp : p.Prime) (hD : D ≠ 0) :
    w7Exp p D = D.factorization p := by
  obtain ⟨hdvd, hnot⟩ := w7CountExp_spec hp D D hD (le_refl D)
  have hle1 : w7CountExp p D D ≤ D.factorization p :=
    (hp.pow_dvd_iff_le_factorization hD).mp hdvd
  refine le_antisymm hle1 ?_
  by_contra hlt
  push Not at hlt
  have hfdvd : p ^ (D.factorization p) ∣ D := Nat.ordProj_dvd D p
  have hsucc : p ^ (w7CountExp p D D + 1) ∣ D := by
    have hle : w7CountExp p D D + 1 ≤ D.factorization p := hlt
    exact dvd_trans (pow_dvd_pow p hle) hfdvd
  obtain ⟨t, ht⟩ := hsucc
  have hpdvd : p ∣ (D / p ^ (w7CountExp p D D)) := by
    have hDfac : D = p ^ (w7CountExp p D D) * (p * t) := by
      conv_lhs => rw [ht]
      rw [pow_succ, mul_assoc]
    have he : D / p ^ (w7CountExp p D D) = p * t := by
      nth_rewrite 1 [hDfac]
      exact Nat.mul_div_cancel_left (p * t) (pow_pos hp.pos _)
    rw [he]
    exact dvd_mul_right p t
  exact hnot hpdvd

/-! ## List-range sums vs Finset sums -/

theorem w7foldl_ite_list (P : ℕ → Prop) [DecidablePred P] :
    ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun a e => if P e then a + e else a) init
        = init + (l.map (fun e => if P e then e else 0)).sum := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases ha : P a
    · rw [if_pos ha, ih (init + a), if_pos ha]; omega
    · rw [if_neg ha, ih init, if_neg ha]; omega

theorem w7list_sum_range (f : ℕ → ℕ) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ e ∈ Finset.range n, f e := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem w7foldl_range_ite (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (List.range n).foldl (fun a e => if P e then a + e else a) 0
      = ∑ e ∈ Finset.range n, (if P e then e else 0) := by
  rw [w7foldl_ite_list P (List.range n) 0, Nat.zero_add,
    w7list_sum_range (fun e => if P e then e else 0) n]

/-! ## Computable σ and Ψ′ -/

/-- `σ(D)` as a list fold over `range (D+1)`. -/
def w7SigmaComp (D : ℕ) : ℕ :=
  (List.range (D + 1)).foldl (fun a e => if e ∣ D then a + e else a) 0

theorem w7SigmaComp_eq (D : ℕ) : w7SigmaComp D = sigma D := by
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · subst hD0
    simp [w7SigmaComp, sigma]
  · have h1 : w7SigmaComp D = ∑ e ∈ Finset.range (D + 1), (if e ∣ D then e else 0) :=
      w7foldl_range_ite (fun e => e ∣ D) (D + 1)
    rw [h1, ← Finset.sum_filter]
    unfold sigma
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, Nat.ne_of_gt hDpos⟩
    · rintro ⟨h2, -⟩
      have hele : e ≤ D := Nat.le_of_dvd hDpos h2
      exact ⟨by omega, h2⟩

/-- `Ψ'_N(D)` as a list fold over `range (D+1)`. -/
def w7PsiComp (D N : ℕ) : ℕ :=
  (List.range (D + 1)).foldl (fun a e => if e ∣ N then a + e else a) 0

theorem w7PsiComp_eq {D N : ℕ} (hN : N ≠ 0) : w7PsiComp D N = Psi N (D + 1) := by
  have h1 : w7PsiComp D N = ∑ e ∈ Finset.range (D + 1), (if e ∣ N then e else 0) :=
    w7foldl_range_ite (fun e => e ∣ N) (D + 1)
  rw [h1, ← Finset.sum_filter, Psi_eq_sum_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2, hN⟩, by omega⟩
  · rintro ⟨⟨h2, -⟩, h1⟩
    exact ⟨by omega, h2⟩

/-- Sum over a nodup list of divisors is at most the computable `Ψ'`. -/
theorem w7sum_le_psiComp {D N : ℕ} (hN : N ≠ 0) {l : List ℕ} (hnd : l.Nodup)
    (hl : ∀ e ∈ l, e ∣ N ∧ e ≤ D) : l.sum ≤ w7PsiComp D N := by
  have h1 : w7PsiComp D N = ∑ e ∈ (Finset.range (D + 1)).filter (fun e => e ∣ N), e := by
    rw [w7PsiComp_eq hN, Psi_eq_sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, hN⟩, by omega⟩
  have hsum : l.sum = ∑ e ∈ l.toFinset, e := by
    simpa using (List.sum_toFinset id hnd).symm
  rw [hsum, h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rw [List.mem_toFinset] at he
    obtain ⟨hde, hele⟩ := hl e he
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hde⟩
  · intro e _ _
    exact Nat.zero_le _

/-! ## Geometric sums and relaxed factors -/

/-- `1 + p + … + p^g` as a list sum. -/
def w7Geom (p g : ℕ) : ℕ := ((List.range (g + 1)).map (fun i => p ^ i)).sum

theorem w7Geom_eq_finset (p g : ℕ) :
    w7Geom p g = ∑ i ∈ Finset.range (g + 1), p ^ i :=
  w7list_sum_range (fun i => p ^ i) (g + 1)

theorem w7Geom_eq_sigma_pow {p : ℕ} (hp : p.Prime) (g : ℕ) :
    w7Geom p g = sigma (p ^ g) := by
  rw [w7Geom_eq_finset, sigma_prime_pow_sum hp]

theorem w7Geom_pos (p g : ℕ) : 1 ≤ w7Geom p g := by
  rw [w7Geom_eq_finset]
  have h := Finset.single_le_sum (f := fun i : ℕ => p ^ i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.succ_pos g) : (0 : ℕ) ∈ Finset.range (g + 1))
  simpa using h

theorem w7Geom_mul {p : ℕ} (hp : 1 ≤ p) (g : ℕ) :
    w7Geom p g * (p - 1) + 1 = p ^ (g + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  induction g with
  | zero => simp [w7Geom]
  | succ g ih =>
    have hsucc : w7Geom (q + 1) (g + 1) = w7Geom (q + 1) g + (q + 1) ^ (g + 1) := by
      rw [w7Geom_eq_finset, w7Geom_eq_finset, Finset.sum_range_succ]
    rw [hsucc]
    have h1 : (w7Geom (q + 1) g + (q + 1) ^ (g + 1)) * (q + 1 - 1) + 1
        = (w7Geom (q + 1) g * (q + 1 - 1) + 1) + (q + 1) ^ (g + 1) * (q + 1 - 1) := by ring
    rw [h1, ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Numerator of the relaxed factor `f*` (sentinel numerator `p` at/above cap). -/
def w7Fnum (p g D : ℕ) : ℕ := if g < w7CapExp p D then w7Geom p g else p

/-- Denominator of the relaxed factor `f*`. -/
def w7Fden (p g D : ℕ) : ℕ := if g < w7CapExp p D then p ^ g else p - 1

/-- Relaxed factor as a rational. -/
def w7FactorQ (p g D : ℕ) : ℚ := (w7Fnum p g D : ℚ) / (w7Fden p g D : ℚ)

theorem w7Fden_pos {p : ℕ} (hp : 2 ≤ p) (g D : ℕ) : 0 < w7Fden p g D := by
  unfold w7Fden
  split
  · exact pow_pos (by omega) _
  · omega

theorem w7Fnum_pos {p : ℕ} (hp : p.Prime) (g D : ℕ) : 0 < w7Fnum p g D := by
  unfold w7Fnum
  split
  · exact w7Geom_pos p g
  · exact hp.pos

theorem w7FactorQ_le_sentinel {p : ℕ} (hp : p.Prime) (g D : ℕ) :
    w7FactorQ p g D ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.pos
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  unfold w7FactorQ w7Fnum w7Fden
  by_cases h : g < w7CapExp p D
  · rw [if_pos h, if_pos h]
    rw [div_le_div_iff₀ (by exact_mod_cast pow_pos hp.pos g : (0 : ℚ) < ((p ^ g : ℕ) : ℚ)) hpm1]
    push_cast
    have hgeomQ : ((w7Geom p g : ℕ) : ℚ) * ((p : ℚ) - 1) + 1 = (p : ℚ) ^ (g + 1) := by
      have hN := w7Geom_mul (p := p) hp.pos g
      have hcast : (((w7Geom p g * (p - 1) + 1 : ℕ)) : ℚ) = ((p ^ (g + 1) : ℕ) : ℚ) := by
        exact_mod_cast hN
      push_cast [Nat.cast_sub hp.pos] at hcast
      convert hcast using 2
    have hpow : (p : ℚ) ^ (g + 1) = (p : ℚ) * (p : ℚ) ^ g := by rw [pow_succ']
    linarith [hgeomQ, hpow]
  · rw [if_neg h, if_neg h]
    have hcast : (((p - 1 : ℕ)) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub hp.pos]; simp
    rw [hcast]

theorem w7FactorQ_nonneg (p g D : ℕ) : 0 ≤ w7FactorQ p g D := by
  unfold w7FactorQ
  positivity

/-! ## Stripping list primes (smoothness check) -/

/-- Remove all factors `p` from `m`, with fuel. -/
def w7Strip1 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if p ∣ m then w7Strip1 p fuel (m / p) else m

/-- Remove all factors of primes in `L` from `m`. -/
def w7Strip (L : List ℕ) (m : ℕ) : ℕ :=
  L.foldl (fun acc p => w7Strip1 p acc acc) m

theorem w7Strip1_dvd (p : ℕ) : ∀ (fuel m : ℕ), w7Strip1 p fuel m ∣ m := by
  intro fuel
  induction fuel with
  | zero => intro m; simp [w7Strip1]
  | succ fuel ih =>
    intro m
    rw [w7Strip1]
    by_cases h : p ∣ m
    · rw [if_pos h]
      exact dvd_trans (ih (m / p)) (Nat.div_dvd_of_dvd h)
    · rw [if_neg h]

theorem w7Strip1_pos (p : ℕ) : ∀ (fuel m : ℕ), 1 ≤ m → 1 ≤ w7Strip1 p fuel m := by
  intro fuel
  induction fuel with
  | zero => intro m hm; simpa [w7Strip1] using hm
  | succ fuel ih =>
    intro m hm
    rw [w7Strip1]
    by_cases h : p ∣ m
    · rw [if_pos h]
      apply ih
      by_cases hp0 : p = 0
      · subst hp0; simp at h; omega
      · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
        have hpos : 0 < m := hm
        have := Nat.div_pos (Nat.le_of_dvd hpos h) (by omega)
        omega
    · rw [if_neg h]; exact hm

theorem w7Strip1_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ (fuel m : ℕ), 1 ≤ m → m ≤ fuel → ¬ p ∣ w7Strip1 p fuel m := by
  intro fuel
  induction fuel with
  | zero => intro m hm hle; omega
  | succ fuel ih =>
    intro m hm hle
    rw [w7Strip1]
    by_cases h : p ∣ m
    · rw [if_pos h]
      have hpos : 0 < m := hm
      have hlt : m / p < m := Nat.div_lt_self hpos (by omega)
      have hge1 : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hpos h) (by omega)
      exact ih (m / p) hge1 (by omega)
    · rw [if_neg h]; exact h

theorem w7Strip_dvd : ∀ (L : List ℕ) (m : ℕ), w7Strip L m ∣ m := by
  intro L
  induction L with
  | nil => intro m; simp [w7Strip]
  | cons a L ih =>
    intro m
    have he : w7Strip (a :: L) m = w7Strip L (w7Strip1 a m m) := rfl
    rw [he]
    exact dvd_trans (ih _) (w7Strip1_dvd a m m)

theorem w7Strip_pos : ∀ (L : List ℕ) (m : ℕ), 1 ≤ m → 1 ≤ w7Strip L m := by
  intro L
  induction L with
  | nil => intro m hm; simpa [w7Strip] using hm
  | cons a L ih =>
    intro m hm
    have he : w7Strip (a :: L) m = w7Strip L (w7Strip1 a m m) := rfl
    rw [he]
    exact ih _ (w7Strip1_pos a m m hm)

theorem w7Strip_not_dvd_mem : ∀ (L : List ℕ), (∀ p ∈ L, 2 ≤ p) →
    ∀ (m : ℕ), 1 ≤ m → ∀ p ∈ L, ¬ p ∣ w7Strip L m := by
  intro L
  induction L with
  | nil => intro _ m _ p hp; simp at hp
  | cons a L ih =>
    intro hL2 m hm p hp
    have ha2 : 2 ≤ a := hL2 a (by simp)
    have hL2' : ∀ q ∈ L, 2 ≤ q := fun q hq => hL2 q (by simp [hq])
    have he : w7Strip (a :: L) m = w7Strip L (w7Strip1 a m m) := rfl
    have hm1 : 1 ≤ w7Strip1 a m m := w7Strip1_pos a m m hm
    have hnot : ¬ a ∣ w7Strip1 a m m := w7Strip1_not_dvd ha2 m m hm (le_refl m)
    simp only [List.mem_cons] at hp
    rw [he]
    rcases hp with rfl | hpL
    · intro hdvd
      exact hnot (dvd_trans hdvd (w7Strip_dvd L _))
    · exact ih hL2' _ hm1 p hpL

/-- If every prime divisor of `D` is in `L` (all `≥ 2`), stripping gives `1`. -/
theorem w7Strip_eq_one {L : List ℕ} (hL2 : ∀ p ∈ L, 2 ≤ p) {D : ℕ} (hD : 1 ≤ D)
    (h : ∀ p : ℕ, p.Prime → p ∣ D → p ∈ L) : w7Strip L D = 1 := by
  by_contra hne
  have hRpos : 1 ≤ w7Strip L D := w7Strip_pos L D hD
  have hR2 : 2 ≤ w7Strip L D := by omega
  obtain ⟨r, hrprime, hrdvd⟩ := Nat.exists_prime_and_dvd (n := w7Strip L D) hne
  have hrD : r ∣ D := dvd_trans hrdvd (w7Strip_dvd L D)
  have hrL : r ∈ L := h r hrprime hrD
  exact w7Strip_not_dvd_mem L hL2 D hD r hrL hrdvd

/-! ## The bad-`D` list (`σ(D) < 2D + 47`, odd 23-smooth, `47 < D ≤ 276`) -/

/-- The 45 values `D ∈ (47, 276]`, odd and 23-smooth, with `σ(D) < 2D + 47`
(computed exactly; certified below by `decide` over `range 277`). -/
def w7Bad71 : List ℕ :=
  [49, 51, 55, 57, 63, 65, 69, 75, 77, 81, 85, 91, 95, 99, 105, 115, 117, 119,
   121, 125, 133, 135, 143, 147, 153, 161, 165, 169, 171, 175, 187, 189, 195,
   207, 209, 221, 225, 231, 243, 245, 247, 253, 255, 273, 275]

/-- Smoothness bool for the classification check. -/
def w7StripEq1 (D : ℕ) : Bool := decide (w7Strip w7P8 D = 1)

/-- Classification check over `D < 277`:
`D ≤ 47 ∨ 2D+47 ≤ σ_comp(D) ∨ ¬odd ∨ ¬smooth ∨ D ∈ Bad71`. -/
def w7classifyCheck : Bool :=
  (List.range 277).all fun D =>
    decide (D ≤ 47) || decide (2 * D + 47 ≤ w7SigmaComp D) || !(D % 2 == 1)
      || !w7StripEq1 D || decide (D ∈ w7Bad71)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7classifyCheck_true : w7classifyCheck = true := by decide

theorem w7P8_two_le : ∀ p ∈ w7P8, 2 ≤ p := by
  intro p hp
  fin_cases hp <;> norm_num

theorem w7P8_prime : ∀ p ∈ w7P8, p.Prime := by
  intro p hp
  fin_cases hp <;> norm_num

/-- Classification: for odd 23-smooth `D` with `47 < D ≤ 276`,
either `σ(D) ≥ 2D + 47` or `D` is on the bad list. -/
theorem w7_classify71 {D : ℕ} (hD276 : D ≤ 276) (h47 : 47 < D) (hodd : Odd D)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ D → p ∈ w7P8) :
    2 * D + 47 ≤ sigma D ∨ D ∈ w7Bad71 := by
  have hDb : D ∈ List.range 277 := List.mem_range.mpr (by omega)
  have hall := (List.all_eq_true.mp w7classifyCheck_true) D hDb
  have hstrip : w7Strip w7P8 D = 1 :=
    w7Strip_eq_one w7P8_two_le (by omega) hsmooth
  have hodd2 : D % 2 = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
  by_cases hsig : 2 * D + 47 ≤ w7SigmaComp D
  · left
    rwa [w7SigmaComp_eq] at hsig
  · by_cases hmem : D ∈ w7Bad71
    · right; exact hmem
    · exfalso
      have h47' : ¬ D ≤ 47 := by omega
      simp [h47', hsig, hmem, hodd2, w7StripEq1, hstrip] at hall

/-! ## The pruned DFS check -/

/-- Exponent options for prime `p` at `D`: `v_p(D) ≤ γ ≤ K_p(D)` (`γ = K_p(D)` is the
sentinel state). -/
def w7Options (D p : ℕ) : List ℕ :=
  List.range' (w7Exp p D) (w7CapExp p D + 1 - w7Exp p D)

/-- One DFS step of divisor generation: multiply current divisors by `1, p, …, p^b`,
keeping those `≤ D`. -/
def w7NewDivs (D p b : ℕ) (divs : List ℕ) : List ℕ :=
  divs.flatMap (fun e => ((List.range (b + 1)).map (fun i => e * p ^ i)).filter (· ≤ D))

/-- The pruned DFS: returns `true` iff every pattern extending the current partial
assignment either has relaxed product `≤ 2D/(D+1)` (suffix-sentinel bound) or has
partial divisor sum already `≥ 2D + target`. -/
def w7DFS (D target : ℕ) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], num, den, divs =>
      decide (num * (D + 1) ≤ 2 * D * den) || decide (2 * D + target ≤ divs.sum)
  | p :: rest, num, den, divs =>
      if num * (p :: rest).prod * (D + 1)
          ≤ 2 * D * den * ((p :: rest).map (· - 1)).prod then true
      else if 2 * D + target ≤ divs.sum then true
      else (w7Options D p).all (fun g =>
        w7DFS D target rest (num * w7Fnum p g D) (den * w7Fden p g D)
          (w7NewDivs D p (min g (w7CapExp p D)) divs))

/-- The cap-276 check at `D` (target `Ψ' ≥ 2D + 47`). -/
def w7CheckD (D : ℕ) : Bool := w7DFS D 47 w7P8 1 1 [1]

/-- Restricted relaxed product over a prime/exponent list pair. -/
def w7RestQ (D : ℕ) (primes γ : List ℕ) : ℚ :=
  ((primes.zip γ).map (fun x => w7FactorQ x.1 x.2 D)).prod

/-- Pattern modulus over a prime/exponent list pair. -/
def w7Nprod (D : ℕ) (primes γ : List ℕ) : ℕ :=
  ((primes.zip γ).map (fun x => x.1 ^ (min x.2 (w7CapExp x.1 D)))).prod

theorem w7RestQ_nil (D : ℕ) (γ : List ℕ) : w7RestQ D [] γ = 1 := by
  simp [w7RestQ]

theorem w7RestQ_cons (D p g : ℕ) (rest γr : List ℕ) :
    w7RestQ D (p :: rest) (g :: γr) = w7FactorQ p g D * w7RestQ D rest γr := by
  simp [w7RestQ, List.zip_cons_cons]

theorem w7Nprod_nil (D : ℕ) (γ : List ℕ) : w7Nprod D [] γ = 1 := by
  simp [w7Nprod]

theorem w7Nprod_cons (D p g : ℕ) (rest γr : List ℕ) :
    w7Nprod D (p :: rest) (g :: γr)
      = p ^ (min g (w7CapExp p D)) * w7Nprod D rest γr := by
  simp [w7Nprod, List.zip_cons_cons]

theorem w7Nprod_pos (D : ℕ) : ∀ (primes γ : List ℕ), (∀ p ∈ primes, 0 < p) →
    0 < w7Nprod D primes γ := by
  intro primes
  induction primes with
  | nil => intro γ _; simp [w7Nprod]
  | cons p rest ih =>
    intro γ hpos
    cases γ with
    | nil => simp [w7Nprod]
    | cons g γr =>
      rw [w7Nprod_cons]
      apply Nat.mul_pos
      · exact pow_pos (hpos p (by simp)) _
      · exact ih γr (fun q hq => hpos q (by simp [hq]))

/-- Cross-multiplication for rational inequalities (all denominators positive). -/
theorem w7cross_le {a b c d e f : ℚ} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f) :
    a * c * f ≤ e * b * d ↔ (a / b) * (c / d) ≤ e / f := by
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hb hd) hf]
  constructor <;> intro h <;> linarith [h]

theorem w7RestQ_nonneg (D : ℕ) : ∀ (primes γ : List ℕ), 0 ≤ w7RestQ D primes γ := by
  intro primes
  induction primes with
  | nil => intro γ; simp [w7RestQ]
  | cons p rest ih =>
    intro γ
    cases γ with
    | nil => simp [w7RestQ]
    | cons g γr =>
      rw [w7RestQ_cons]
      exact mul_nonneg (w7FactorQ_nonneg p g D) (ih γr)

/-- The full sentinel product bounds the restricted relaxed product. -/
theorem w7RestQ_le_sufQ : ∀ (D : ℕ) (primes γ : List ℕ),
    primes.length = γ.length → (∀ p ∈ primes, p.Prime) →
    w7RestQ D primes γ ≤ (primes.map (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1))).prod := by
  intro D primes
  induction primes with
  | nil =>
    intro γ _ _
    cases γ with
    | nil => simp [w7RestQ]
    | cons g γr => simp at *
  | cons p rest ih =>
    intro γ hlen hprime
    cases γ with
    | nil => simp at hlen
    | cons g γr =>
      have hplen : rest.length = γr.length := by
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact hlen
      have hpprime : p.Prime := hprime p (by simp)
      have hrestprime : ∀ q ∈ rest, q.Prime := fun q hq => hprime q (by simp [hq])
      rw [w7RestQ_cons, List.map_cons, List.prod_cons]
      exact mul_le_mul (w7FactorQ_le_sentinel hpprime g D) (ih γr hplen hrestprime)
        (w7RestQ_nonneg D rest γr)
        (div_nonneg (by positivity) (by
          have : (2 : ℚ) ≤ p := by exact_mod_cast hpprime.two_le
          linarith))

theorem w7sufDen_pos : ∀ (L : List ℕ), (∀ p ∈ L, 2 ≤ p) → 0 < (L.map (· - 1)).prod := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a L ih =>
    intro hL
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (by have := hL a (by simp); omega)
      (ih (fun q hq => hL q (by simp [hq])))

/-- Sentinel suffix product as a quotient of natural products. -/
theorem w7sufQ_eq : ∀ (L : List ℕ), (∀ p ∈ L, 2 ≤ p) →
    (L.map (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1))).prod
      = ((L.prod : ℕ) : ℚ) / (((L.map (· - 1)).prod : ℕ) : ℚ) := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a L ih =>
    intro hL
    have ha2 : 2 ≤ a := hL a (by simp)
    have hL' : ∀ p ∈ L, 2 ≤ p := fun q hq => hL q (by simp [hq])
    rw [List.map_cons, List.prod_cons, ih hL', List.prod_cons, List.map_cons, List.prod_cons]
    have hcast1 : (((a - 1 : ℕ)) : ℚ) = (a : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    push_cast
    rw [hcast1]
    rw [div_mul_div_comm]

/-- Injectivity of `(e, i) ↦ e * p^i` when `p ∤ e`. -/
theorem w7mul_pow_inj {p e1 e2 i j : ℕ} (hp : p.Prime)
    (h1 : ¬ p ∣ e1) (h2 : ¬ p ∣ e2) (h : e1 * p ^ i = e2 * p ^ j) :
    e1 = e2 ∧ i = j := by
  have hp0 : p ≠ 0 := hp.ne_zero
  rcases le_total i j with hle | hle
  · have hkey : e1 = e2 * p ^ (j - i) := by
      have h' : e1 * p ^ i = (e2 * p ^ (j - i)) * p ^ i := by
        rw [h, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      exact Nat.mul_right_cancel (pow_pos hp.pos i) h'
    rcases Nat.eq_zero_or_pos (j - i) with h0 | hpos
    · have : j = i := by omega
      subst this
      simp only [Nat.sub_self, pow_zero, mul_one] at hkey
      exact ⟨hkey, rfl⟩
    · exfalso
      have hpdvd : p ∣ p ^ (j - i) := dvd_pow_self p (by omega)
      exact h1 (hkey ▸ dvd_mul_of_dvd_right hpdvd e2)
  · have hkey : e2 = e1 * p ^ (i - j) := by
      have h' : e2 * p ^ j = (e1 * p ^ (i - j)) * p ^ j := by
        rw [← h, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      exact Nat.mul_right_cancel (pow_pos hp.pos j) h'
    rcases Nat.eq_zero_or_pos (i - j) with h0 | hpos
    · have : i = j := by omega
      subst this
      simp only [Nat.sub_self, pow_zero, mul_one] at hkey
      exact ⟨hkey.symm, rfl⟩
    · exfalso
      have hpdvd : p ∣ p ^ (i - j) := dvd_pow_self p (by omega)
      exact h2 (hkey ▸ dvd_mul_of_dvd_right hpdvd e1)

theorem w7pairwise_newDivs {p b D : ℕ} (hp : p.Prime) :
    ∀ (l : List ℕ), l.Nodup → (∀ e ∈ l, ¬ p ∣ e) →
      List.Pairwise (Function.onFun List.Disjoint
        (fun e => ((List.range (b + 1)).map (fun i => e * p ^ i)).filter (· ≤ D))) l := by
  intro l
  induction l with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons a l ih =>
    intro hnd hndvd
    have hnotmem : a ∉ l := (List.nodup_cons.mp hnd).1
    have hndvd_tail : ∀ e ∈ l, ¬ p ∣ e := fun e he => hndvd e (by simp [he])
    apply List.Pairwise.cons _ (ih (List.nodup_cons.mp hnd).2 hndvd_tail)
    intro y hy x hxa hxy
    have haya : ¬ p ∣ a := hndvd a (by simp)
    have hyy : ¬ p ∣ y := hndvd_tail y hy
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hxa hxy
    obtain ⟨i, _hi, hxi⟩ := hxa.1
    obtain ⟨j, _hj, hjy⟩ := hxy.1
    have heq : a * p ^ i = y * p ^ j := hxi.trans hjy.symm
    have hay : a = y := (w7mul_pow_inj hp haya hyy heq).1
    exact hnotmem (hay ▸ hy)

theorem w7nodup_newDivs {p b D : ℕ} (hp : p.Prime) {divs : List ℕ}
    (hnd : divs.Nodup) (hndvd : ∀ e ∈ divs, ¬ p ∣ e) :
    (w7NewDivs D p b divs).Nodup := by
  unfold w7NewDivs
  rw [List.nodup_flatMap]
  constructor
  · intro e he
    apply List.Nodup.filter
    apply List.Nodup.map_on _ List.nodup_range
    intro i _ j _ hij
    have he0 : e ≠ 0 := by
      intro h0
      exact hndvd e he (h0 ▸ dvd_zero p)
    have hpow : p ^ i = p ^ j := by
      have h2 : e * p ^ i = e * p ^ j := hij
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero he0) h2
    exact Nat.pow_right_injective hp.two_le hpow
  · exact w7pairwise_newDivs hp divs hnd hndvd

theorem w7DFS_nil_eq (D target num den : ℕ) (divs : List ℕ) :
    w7DFS D target [] num den divs
      = (decide (num * (D + 1) ≤ 2 * D * den) || decide (2 * D + target ≤ divs.sum)) := rfl

theorem w7DFS_cons_eq (D target p : ℕ) (rest : List ℕ) (num den : ℕ) (divs : List ℕ) :
    w7DFS D target (p :: rest) num den divs
      = (if num * (p :: rest).prod * (D + 1)
            ≤ 2 * D * den * ((p :: rest).map (· - 1)).prod then true
        else if 2 * D + target ≤ divs.sum then true
        else (w7Options D p).all (fun g =>
          w7DFS D target rest (num * w7Fnum p g D) (den * w7Fden p g D)
            (w7NewDivs D p (min g (w7CapExp p D)) divs))) := rfl

/-- Natural suffix bound implies the rational bound `(num/den) * sufQ ≤ 2D/(D+1)`. -/
theorem w7bound_le_thr {D num den : ℕ} {primes : List ℕ} (hden : 0 < den)
    (hprime : ∀ p ∈ primes, p.Prime)
    (h : num * primes.prod * (D + 1) ≤ 2 * D * den * ((primes.map (· - 1)).prod)) :
    ((num : ℚ) / (den : ℚ))
        * (primes.map (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1))).prod
      ≤ (2 * (D : ℚ)) / ((D : ℚ) + 1) := by
  rw [w7sufQ_eq primes (fun p hp => (hprime p hp).two_le),
    ← w7cross_le (a := (num : ℚ)) (b := (den : ℚ))
      (c := ((primes.prod : ℕ) : ℚ)) (d := (((primes.map (· - 1)).prod : ℕ) : ℚ))
      (e := 2 * (D : ℚ)) (f := (D : ℚ) + 1)
      (by exact_mod_cast hden)
      (by exact_mod_cast w7sufDen_pos primes (fun p hp => (hprime p hp).two_le))
      (by positivity)]
  exact_mod_cast h

/-- **DFS soundness**: if the DFS check passes at a partial state whose product
condition holds for the completion `γ`, then `Ψ'` of the completed pattern
`Npre * w7Nprod γ` is at least `2D + target`. -/
theorem w7DFS_sound {D target : ℕ} :
    ∀ (primes γ : List ℕ) (num den : ℕ) (divs : List ℕ) (Npre : ℕ),
      primes.length = γ.length →
      primes.Nodup →
      (∀ p ∈ primes, p.Prime) →
      (∀ q ∈ primes, Npre.Coprime q) →
      Npre ≠ 0 →
      (∀ e ∈ divs, e ∣ Npre ∧ e ≤ D) →
      divs.Nodup →
      0 < num → 0 < den →
      (∀ x ∈ primes.zip γ, x.2 ∈ w7Options D x.1) →
      (2 * (D : ℚ)) / ((D : ℚ) + 1) < ((num : ℚ) / (den : ℚ)) * w7RestQ D primes γ →
      w7DFS D target primes num den divs = true →
      2 * D + target ≤ w7PsiComp D (Npre * w7Nprod D primes γ) := by
  intro primes
  induction primes with
  | nil =>
    intro γ num den divs Npre hlen _hnd _hprime _hcop hNpre0 hdivs hnddivs hnum hden
      _hopt hprod hDFS
    cases γ with
    | cons g γr => simp at hlen
    | nil =>
      rw [w7DFS_nil_eq] at hDFS
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hDFS
      rw [w7RestQ_nil, mul_one] at hprod
      rw [w7Nprod_nil, mul_one]
      rcases hDFS with hb | hb
      · exfalso
        have hble := w7bound_le_thr (primes := ([] : List ℕ)) hden (fun p hp => by simp at hp)
          (by simpa using hb)
        simp at hble
        linarith [hprod, hble]
      · refine le_trans hb ?_
        apply w7sum_le_psiComp hNpre0 hnddivs
        intro e he
        obtain ⟨h1, h2⟩ := hdivs e he
        exact ⟨h1, h2⟩
  | cons p rest ih =>
    intro γ num den divs Npre hlen hnd hprime hcop hNpre0 hdivs hnddivs hnum hden
      hopt hprod hDFS
    cases γ with
    | nil => simp at hlen
    | cons g γr =>
      have hplen : rest.length = γr.length := by
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact hlen
      have hpprime : p.Prime := hprime p (by simp)
      have hrestprime : ∀ q ∈ rest, q.Prime := fun q hq => hprime q (by simp [hq])
      have hpnmem : p ∉ rest := (List.nodup_cons.mp hnd).1
      have hndrest : rest.Nodup := (List.nodup_cons.mp hnd).2
      rw [w7DFS_cons_eq] at hDFS
      by_cases hb1 : num * (p :: rest).prod * (D + 1)
          ≤ 2 * D * den * (((p :: rest).map (· - 1)).prod)
      · rw [if_pos hb1] at hDFS
        exfalso
        have hble := w7bound_le_thr hden hprime hb1
        have hrestle := w7RestQ_le_sufQ D (p :: rest) (g :: γr)
          (by simp [hplen]) hprime
        have hnn : (0 : ℚ) ≤ (num : ℚ) / (den : ℚ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hle2 := mul_le_mul_of_nonneg_left hrestle hnn
        linarith [hprod, hble, hle2]
      · rw [if_neg hb1] at hDFS
        by_cases hb2 : 2 * D + target ≤ divs.sum
        · rw [if_pos hb2] at hDFS
          refine le_trans hb2 ?_
          apply w7sum_le_psiComp (mul_ne_zero hNpre0
            (w7Nprod_pos D (p :: rest) (g :: γr)
              (fun q hq => (hprime q hq).pos)).ne') hnddivs
          intro e he
          obtain ⟨h1, h2⟩ := hdivs e he
          exact ⟨dvd_trans h1 (dvd_mul_right Npre _), h2⟩
        · rw [if_neg hb2] at hDFS
          have hgmem : g ∈ w7Options D p := by
            have hmem : (p, g) ∈ (p :: rest).zip (g :: γr) := by simp [List.zip_cons_cons]
            exact hopt (p, g) hmem
          have hchild := (List.all_eq_true.mp hDFS) g hgmem
          -- invariants for the recursive call
          have hcop' : ∀ q ∈ rest, (Npre * p ^ (min g (w7CapExp p D))).Coprime q := by
            intro q hq
            apply Nat.Coprime.mul_left
            · exact hcop q (by simp [hq])
            · have hqprime : q.Prime := hrestprime q hq
              have hpq : p.Coprime q := (Nat.coprime_primes hpprime hqprime).mpr
                (fun h => hpnmem (h ▸ hq))
              exact hpq.pow_left _
          have hdivs' : ∀ e ∈ w7NewDivs D p (min g (w7CapExp p D)) divs,
              e ∣ Npre * p ^ (min g (w7CapExp p D)) ∧ e ≤ D := by
            intro e he
            unfold w7NewDivs at he
            simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
              decide_eq_true_eq] at he
            obtain ⟨e0, he0, hmem, hle⟩ := he
            obtain ⟨i, hi, rfl⟩ := hmem
            obtain ⟨h1, _h2⟩ := hdivs e0 he0
            exact ⟨mul_dvd_mul h1 (pow_dvd_pow p (by omega)), hle⟩
          have hnotdvd : ∀ e ∈ divs, ¬ p ∣ e := by
            intro e he hpdvde
            obtain ⟨h1, _h2⟩ := hdivs e he
            have hpN : p ∣ Npre := dvd_trans hpdvde h1
            have hcop_p : Npre.Coprime p := hcop p (by simp)
            have hp1 : p = 1 := Nat.Coprime.eq_one_of_dvd hcop_p.symm hpN
            have := hpprime.two_le
            omega
          have hnddivs' : (w7NewDivs D p (min g (w7CapExp p D)) divs).Nodup :=
            w7nodup_newDivs hpprime hnddivs hnotdvd
          have hopt' : ∀ x ∈ rest.zip γr, x.2 ∈ w7Options D x.1 := by
            intro x hx
            apply hopt x
            rw [List.zip_cons_cons]
            exact List.mem_cons_of_mem _ hx
          have hprod' : (2 * (D : ℚ)) / ((D : ℚ) + 1)
              < (((num * w7Fnum p g D : ℕ) : ℚ) / ((den * w7Fden p g D : ℕ) : ℚ))
                * w7RestQ D rest γr := by
            have hprod2 : (2 * (D : ℚ)) / ((D : ℚ) + 1)
                < ((num : ℚ) / (den : ℚ)) * (w7FactorQ p g D * w7RestQ D rest γr) := by
              rwa [w7RestQ_cons] at hprod
            have hdenQ : ((den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
            have hfdenQ : ((w7Fden p g D : ℕ) : ℚ) ≠ 0 := by
              exact_mod_cast (w7Fden_pos hpprime.two_le g D).ne'
            have hfeq : (((num * w7Fnum p g D : ℕ) : ℚ) / ((den * w7Fden p g D : ℕ) : ℚ))
                  * w7RestQ D rest γr
                = ((num : ℚ) / (den : ℚ)) * (w7FactorQ p g D * w7RestQ D rest γr) := by
              unfold w7FactorQ
              push_cast
              field_simp
            rwa [hfeq]
          have hres := ih γr (num * w7Fnum p g D) (den * w7Fden p g D)
            (w7NewDivs D p (min g (w7CapExp p D)) divs)
            (Npre * p ^ (min g (w7CapExp p D)))
            hplen hndrest hrestprime
            hcop' (mul_ne_zero hNpre0 (pow_ne_zero _ hpprime.ne_zero))
            hdivs' hnddivs'
            (Nat.mul_pos hnum (w7Fnum_pos hpprime g D))
            (Nat.mul_pos hden (w7Fden_pos hpprime.two_le g D))
            hopt' hprod' hchild
          rw [w7Nprod_cons]
          rw [mul_assoc] at hres
          exact hres

/-! ## Glue: the pattern of an actual `M` -/

/-- The pattern exponent `γ_p` of `M` at `D`: exact `v_p(M)` below the cap,
sentinel `K_p(D)` at/above it. -/
def w7Gamma (M D p : ℕ) : ℕ :=
  if M.factorization p < w7CapExp p D then M.factorization p else w7CapExp p D

/-- `min γ_p K_p(D) = min v_p(M) K_p(D)`. -/
theorem w7Gamma_min {M D p : ℕ} :
    min (w7Gamma M D p) (w7CapExp p D) = min (M.factorization p) (w7CapExp p D) := by
  unfold w7Gamma
  by_cases h : M.factorization p < w7CapExp p D
  · rw [if_pos h]
  · rw [if_neg h, Nat.min_self, min_eq_right (le_of_not_gt h)]

/-- A prime divisor of an odd `M` with `pmax ≤ 23` lies in `w7P8`. -/
theorem w7mem_P8 {M p : ℕ} (hodd : Odd M)
    (hpmax : ∀ q : ℕ, q.Prime → q ∣ M → q ≤ 23) (hp : p.Prime) (hpdvd : p ∣ M) :
    p ∈ w7P8 := by
  have hp23 : p ≤ 23 := hpmax p hp hpdvd
  have hpne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := hpdvd
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  interval_cases p <;> first | decide | (norm_num at hp)

theorem w7Gamma_mem_options {M D p : ℕ} (hM : M ≠ 0) (hD0 : D ≠ 0) (hD : D ∣ M)
    (hp : p.Prime) : w7Gamma M D p ∈ w7Options D p := by
  have hlo : w7Exp p D ≤ w7Gamma M D p := by
    rw [w7Exp_eq_factorization hp hD0]
    unfold w7Gamma
    by_cases h : M.factorization p < w7CapExp p D
    · rw [if_pos h]
      exact (Nat.factorization_le_iff_dvd hD0 hM).mpr hD p
    · rw [if_neg h]
      have hle := w508_factorization_le_capExp (e := D) (D := D) (p := p)
        (Nat.pos_of_ne_zero hD0) (le_refl D)
      rwa [← w7CapExp_eq_w508CapExp hp.two_le] at hle
  have hhi : w7Gamma M D p ≤ w7CapExp p D := by
    unfold w7Gamma
    by_cases h : M.factorization p < w7CapExp p D
    · rw [if_pos h]; exact le_of_lt h
    · rw [if_neg h]
  unfold w7Options
  rw [List.mem_range']
  exact ⟨w7Gamma M D p - w7Exp p D, by omega, by omega⟩

theorem w7zip_map (f : ℕ → ℕ) : ∀ (L : List ℕ),
    L.zip (L.map f) = L.map (fun p => (p, f p)) := by
  intro L
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem w7prod_zip_map {β : Type*} [CommMonoid β] {L : List ℕ} (hnd : L.Nodup)
    (g : ℕ → ℕ) (F : ℕ → ℕ → β) :
    ((L.zip (L.map g)).map (fun x => F x.1 x.2)).prod = ∏ p ∈ L.toFinset, F p (g p) := by
  rw [w7zip_map, List.map_map]
  exact (List.prod_toFinset (fun p => F p (g p)) hnd).symm

theorem w7zip_align {L : List ℕ} {f : ℕ → ℕ} {P : ℕ → ℕ → Prop}
    (hP : ∀ p ∈ L, P p (f p)) : ∀ x ∈ L.zip (L.map f), P x.1 x.2 := by
  intro x hx
  rw [w7zip_map] at hx
  simp only [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact hP p hp

theorem w7P8_nodup : w7P8.Nodup := by decide

theorem w7FactorQ_gamma {M D p : ℕ} (hp : p.Prime) :
    w7FactorQ p (w7Gamma M D p) D = w508RelFactor M D p := by
  have hcap : w7CapExp p D = w508CapExp p D := w7CapExp_eq_w508CapExp hp.two_le
  have hcast : (((p - 1 : ℕ)) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub hp.pos]; simp
  unfold w7FactorQ w7Fnum w7Fden w508RelFactor w7Gamma
  by_cases h : M.factorization p < w7CapExp p D
  · have h508 : M.factorization p < w508CapExp p D := by
      rwa [hcap] at h
    rw [if_pos h, if_pos h, if_pos h, if_pos h508, w7Geom_eq_sigma_pow hp]
    push_cast
    ring
  · have h508 : ¬ M.factorization p < w508CapExp p D := by
      rwa [hcap] at h
    rw [if_neg h, if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_neg h508, hcast]

theorem w7RelFactor_ge_one {M D p : ℕ} (hp : p.Prime) :
    1 ≤ w508RelFactor M D p := by
  unfold w508RelFactor
  by_cases h : M.factorization p < w508CapExp p D
  · rw [if_pos h]
    have hpos : (0 : ℚ) < (p : ℚ) ^ M.factorization p := by
      have h := pow_pos hp.pos (M.factorization p)
      exact_mod_cast h
    rw [one_le_div hpos]
    have hle : p ^ M.factorization p ≤ sigma (p ^ M.factorization p) := by
      rw [sigma_prime_pow_sum hp]
      exact Finset.single_le_sum (f := fun i : ℕ => p ^ i) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self _))
    exact_mod_cast hle
  · rw [if_neg h]
    have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
      have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    rw [one_le_div hpm1]
    linarith

/-- The pattern modulus equals the capped modulus `w508Capped M D`. -/
theorem w7Nprod_gamma_eq {M D : ℕ} (_hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23) :
    w7Nprod D w7P8 (w7P8.map (w7Gamma M D)) = w508Capped M D := by
  have hsupp : (w508CappedFactorization M D).support ⊆ w7P8.toFinset := by
    intro p hp
    rw [Finsupp.mem_support_iff] at hp
    have hα : M.factorization p ≠ 0 := by
      intro h0
      apply hp
      rw [w508CappedFactorization_apply, h0]
      simp
    have hpM : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hα
    obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpM
    exact List.mem_toFinset.mpr (w7mem_P8 hodd hpmax hpprime hpdvd)
  have hprod := Finsupp.prod_of_support_subset (w508CappedFactorization M D) hsupp
    (fun p e => p ^ e) (fun i _ => by simp)
  unfold w7Nprod w508Capped
  rw [hprod]
  have hzip : ((w7P8.zip (w7P8.map (w7Gamma M D))).map
        (fun x => x.1 ^ (min x.2 (w7CapExp x.1 D))))
      = w7P8.map (fun p => p ^ (min (w7Gamma M D p) (w7CapExp p D))) := by
    rw [w7zip_map, List.map_map]
    rfl
  rw [hzip, ← List.prod_toFinset _ w7P8_nodup]
  apply Finset.prod_congr rfl
  intro p hpfin
  have hpP8 : p ∈ w7P8 := List.mem_toFinset.mp hpfin
  have hpprime : p.Prime := w7P8_prime p hpP8
  have hcap : w7CapExp p D = w508CapExp p D := w7CapExp_eq_w508CapExp hpprime.two_le
  rw [w7Gamma_min, hcap, w508CappedFactorization_apply]

/-- The restricted relaxed product of the pattern equals the full relFactor product. -/
theorem w7RestQ_gamma_eq {M D : ℕ} :
    w7RestQ D w7P8 (w7P8.map (w7Gamma M D))
      = ∏ p ∈ w7P8.toFinset, w508RelFactor M D p := by
  unfold w7RestQ
  have hzip : ((w7P8.zip (w7P8.map (w7Gamma M D))).map
        (fun x => w7FactorQ x.1 x.2 D))
      = w7P8.map (fun p => w7FactorQ p (w7Gamma M D p) D) := by
    rw [w7zip_map, List.map_map]
    rfl
  rw [hzip, ← List.prod_toFinset _ w7P8_nodup]
  apply Finset.prod_congr rfl
  intro p hpfin
  have hpP8 : p ∈ w7P8 := List.mem_toFinset.mp hpfin
  exact w7FactorQ_gamma (w7P8_prime p hpP8)

theorem w7one_le_prod {s : Finset ℕ} {f : ℕ → ℚ}
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := h a (by simp)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ f a * (∏ i ∈ s, f i) :=
          mul_le_mul h1 h2 (by norm_num) (le_trans (by norm_num) h1)

theorem w7prod_le_of_subset {s t : Finset ℕ} {f : ℕ → ℚ} (hsub : s ⊆ t)
    (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have hsplit : (∏ i ∈ t \ s, f i) * (∏ i ∈ s, f i) = ∏ i ∈ t, f i :=
    Finset.prod_sdiff hsub
  have hge1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    w7one_le_prod (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  have hnonneg : (0 : ℚ) ≤ ∏ i ∈ s, f i :=
    le_trans (by norm_num) (w7one_le_prod (fun i hi => h1 i (hsub hi)))
  calc (∏ i ∈ s, f i) = 1 * (∏ i ∈ s, f i) := by ring
    _ ≤ (∏ i ∈ t \ s, f i) * (∏ i ∈ s, f i) :=
        mul_le_mul_of_nonneg_right hge1 hnonneg
    _ = ∏ i ∈ t, f i := hsplit

/-- Admissibility transfer for the pattern: the relFactor product over
`primeFactors M` is at most the pattern product over `w7P8`. -/
theorem w7relProd_le_restQ {M D : ℕ} (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23) :
    (∏ p ∈ M.primeFactors, w508RelFactor M D p)
      ≤ w7RestQ D w7P8 (w7P8.map (w7Gamma M D)) := by
  rw [w7RestQ_gamma_eq]
  apply w7prod_le_of_subset
  · intro p hp
    obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact List.mem_toFinset.mpr (w7mem_P8 hodd hpmax hpprime hpdvd)
  · intro p hp
    have hpP8 : p ∈ w7P8 := List.mem_toFinset.mp hp
    exact w7RelFactor_ge_one (w7P8_prime p hpP8)

/-! ## The 45 finite DFS checks (kernel `decide`, no `native_decide`) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_49 : w7CheckD 49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_51 : w7CheckD 51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_55 : w7CheckD 55 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_57 : w7CheckD 57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_63 : w7CheckD 63 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_65 : w7CheckD 65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_69 : w7CheckD 69 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_75 : w7CheckD 75 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_77 : w7CheckD 77 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_81 : w7CheckD 81 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_85 : w7CheckD 85 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_91 : w7CheckD 91 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_95 : w7CheckD 95 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_99 : w7CheckD 99 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_105 : w7CheckD 105 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_115 : w7CheckD 115 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_117 : w7CheckD 117 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_119 : w7CheckD 119 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_121 : w7CheckD 121 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_125 : w7CheckD 125 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_133 : w7CheckD 133 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_135 : w7CheckD 135 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_143 : w7CheckD 143 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_147 : w7CheckD 147 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_153 : w7CheckD 153 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_161 : w7CheckD 161 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_165 : w7CheckD 165 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_169 : w7CheckD 169 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_171 : w7CheckD 171 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_175 : w7CheckD 175 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_187 : w7CheckD 187 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_189 : w7CheckD 189 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_195 : w7CheckD 195 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_207 : w7CheckD 207 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_209 : w7CheckD 209 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_221 : w7CheckD 221 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_225 : w7CheckD 225 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_231 : w7CheckD 231 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_243 : w7CheckD 243 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_245 : w7CheckD 245 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_247 : w7CheckD 247 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_253 : w7CheckD 253 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_255 : w7CheckD 255 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_273 : w7CheckD 273 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_275 : w7CheckD 275 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7CheckD_of_mem {D : ℕ} (h : D ∈ w7Bad71) : w7CheckD D = true := by
  fin_cases h
  · exact w7CheckD_49
  · exact w7CheckD_51
  · exact w7CheckD_55
  · exact w7CheckD_57
  · exact w7CheckD_63
  · exact w7CheckD_65
  · exact w7CheckD_69
  · exact w7CheckD_75
  · exact w7CheckD_77
  · exact w7CheckD_81
  · exact w7CheckD_85
  · exact w7CheckD_91
  · exact w7CheckD_95
  · exact w7CheckD_99
  · exact w7CheckD_105
  · exact w7CheckD_115
  · exact w7CheckD_117
  · exact w7CheckD_119
  · exact w7CheckD_121
  · exact w7CheckD_125
  · exact w7CheckD_133
  · exact w7CheckD_135
  · exact w7CheckD_143
  · exact w7CheckD_147
  · exact w7CheckD_153
  · exact w7CheckD_161
  · exact w7CheckD_165
  · exact w7CheckD_169
  · exact w7CheckD_171
  · exact w7CheckD_175
  · exact w7CheckD_187
  · exact w7CheckD_189
  · exact w7CheckD_195
  · exact w7CheckD_207
  · exact w7CheckD_209
  · exact w7CheckD_221
  · exact w7CheckD_225
  · exact w7CheckD_231
  · exact w7CheckD_243
  · exact w7CheckD_245
  · exact w7CheckD_247
  · exact w7CheckD_253
  · exact w7CheckD_255
  · exact w7CheckD_273
  · exact w7CheckD_275

/-- If the DFS check passes at `D`, every admissible-shaped `M` (odd, `pmax ≤ 23`,
`D ∣ M`, `D < q`, `2q/(q+1) < I(M)`) has `Ψ'_M(D) ≥ 2D + 47`. -/
theorem w7Psi_ge_of_check {M D q : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (hDq : D < q) (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M)
    (hcheck : w7CheckD D = true) :
    2 * D + 47 ≤ Psi M (D + 1) := by
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · subst h0
      simp at hD
      omega
    · exact hpos
  have hD0 : D ≠ 0 := Nat.ne_of_gt hDpos
  have hprodGt : (2 * (D : ℚ)) / ((D : ℚ) + 1)
      < ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)
        * w7RestQ D w7P8 (w7P8.map (w7Gamma M D)) := by
    have hthr := w508_twoD_div_lt_prod_relFactor hM hDq hIlo
    have hle := w7relProd_le_restQ hodd hpmax (M := M) (D := D)
    simp only [Nat.cast_one, div_one, one_mul]
    linarith [hthr, hle]
  have hsound := w7DFS_sound (D := D) (target := 47) w7P8 (w7P8.map (w7Gamma M D))
    1 1 [1] 1 (by simp) w7P8_nodup w7P8_prime
    (fun q _ => by simp) one_ne_zero
    (fun e he => by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨one_dvd 1, hDpos⟩)
    (by simp) one_pos one_pos
    (w7zip_align (fun p hpP8 => w7Gamma_mem_options hM hD0 hD (w7P8_prime p hpP8)))
    hprodGt hcheck
  rw [one_mul, w7Nprod_gamma_eq hM hodd hpmax,
    w7PsiComp_eq (w508Capped_ne_zero hM), ← w508_Psi_eq_capped hM] at hsound
  exact hsound

/-- Unconditional 71-criterion from `σ`: `σ(D) ≥ 2D + 47 ⇒ slack ≥ 71`. -/
theorem w7slack71_of_sigma {M D : ℕ} (hM : M ≠ 0) (hD : D ∣ M) (hD0 : 0 < D)
    (hσ : 2 * D + 47 ≤ sigma D) : 71 ≤ slack M D := by
  have h := w03_psi_ge_sigma hM hD hD0
  have hzi : (sigma D : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast h
  have hσz : ((2 * D + 47 : ℕ) : ℤ) ≤ (sigma D : ℤ) := by exact_mod_cast hσ
  unfold slack
  push_cast at hσz
  linarith

/-- **71-slice for `D ≤ 276`**: admissible-shaped `M`, `47 < D ≤ 276`, `D ∣ M`,
`D < q` implies `slack M D ≥ 71` (i.e. `Ψ'_M(D) ≥ 2D + 47`). -/
theorem w7_slack71_of_le_276 {M D q : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (hD276 : D ≤ 276) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) :
    71 ≤ slack M D := by
  have hDpos : 0 < D := by omega
  have hsmooth : ∀ p : ℕ, p.Prime → p ∣ D → p ∈ w7P8 :=
    fun p hp hdvd => w7mem_P8 hodd hpmax hp (dvd_trans hdvd hD)
  rcases w7_classify71 hD276 h47 (Odd.of_dvd_nat hodd hD) hsmooth with hσ | hmem
  · exact w7slack71_of_sigma hM hD hDpos hσ
  · have hcheck : w7CheckD D = true := w7CheckD_of_mem hmem
    have hPsi := w7Psi_ge_of_check hM hodd hpmax hD hDq hIlo hcheck
    have hz : ((2 * D + 47 : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast hPsi
    unfold slack
    push_cast at hz
    linarith

/-! ## Small-`D` classification (`σ(D) ≥ 2D - 24` for odd 23-smooth `D ≤ 47`) -/

/-- Check over `D < 48`: `2D ≤ σ_comp(D) + 24 ∨ ¬odd ∨ ¬smooth`. -/
def w7classify24Check : Bool :=
  (List.range 48).all fun D =>
    decide (2 * D ≤ w7SigmaComp D + 24) || !(D % 2 == 1) || !w7StripEq1 D

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem w7classify24Check_true : w7classify24Check = true := by decide

/-- For odd 23-smooth `D ≤ 47`, `σ(D) ≥ 2D - 24` (the first bad `D` is 49). -/
theorem w7_classify24 {D : ℕ} (hD47 : D ≤ 47) (hodd : Odd D)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ D → p ∈ w7P8) :
    2 * D ≤ sigma D + 24 := by
  have hDb : D ∈ List.range 48 := List.mem_range.mpr (by omega)
  have hall := (List.all_eq_true.mp w7classify24Check_true) D hDb
  have hstrip : w7Strip w7P8 D = 1 := by
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · subst h0
      obtain ⟨k, hk⟩ := hodd
      omega
    · exact w7Strip_eq_one w7P8_two_le hpos hsmooth
  have hodd2 : D % 2 = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
  by_cases hsig : 2 * D ≤ w7SigmaComp D + 24
  · rwa [w7SigmaComp_eq] at hsig
  · exfalso
    simp [hsig, hodd2, w7StripEq1, hstrip] at hall

/-- **24-grace slice for `D ≤ 276`**: admissible-shaped `M`, `D ∣ M`, `D ≤ 276`,
`D < q` implies `slack M D ≥ 0`. -/
theorem w7_slack_nonneg_of_le_276 {M D q : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (hD276 : D ≤ 276) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) :
    0 ≤ slack M D := by
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · subst h0; simp at hD; omega
    · exact hpos
  by_cases h47 : 47 < D
  · have h71 := w7_slack71_of_le_276 hM hodd hpmax hD hD276 h47 hDq hIlo
    linarith
  · push Not at h47
    have hsmooth : ∀ p : ℕ, p.Prime → p ∣ D → p ∈ w7P8 :=
      fun p hp hdvd => w7mem_P8 hodd hpmax hp (dvd_trans hdvd hD)
    have hσ24 : 2 * D ≤ sigma D + 24 :=
      w7_classify24 (by omega) (Odd.of_dvd_nat hodd hD) hsmooth
    have hσz : (2 * (D : ℤ)) - 24 ≤ (sigma D : ℤ) := by
      have h2 : ((2 * D : ℕ) : ℤ) ≤ ((sigma D + 24 : ℕ) : ℤ) := by exact_mod_cast hσ24
      push_cast at h2
      linarith
    exact w03_slack_nonneg_of_sigma_ge hM hD hDpos hσz
end Erdos470
