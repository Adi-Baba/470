import Erdos470.FamApp
import Erdos470.ExactSumFinal
import Erdos470.FitExcAlt
import Mathlib.Tactic

set_option maxRecDepth 8192

/-!
# Wave18-19 (H2 Phase-8, claim A last residual): in-Lean (★) formalization

Closes the (★-FIN) residual of wave18_13/wave18_18 (FamApp): the per-shape
base inequality `Δ_{i0} ≤ excess_{i0}` of `w18FamExcessCore_of_base`,
previously resting on the external python PASS (`wave18_04_check.py`,
1741 cases). Here the case list is *generated in Lean* by transcribing
`wave18_04_check.py`'s generation logic exactly (same β/q/p/d ranges,
odd/support/gcd filters, `i_min`, skip rule `p=q ∨ (βa∧p=3)` with `i0>1`),
and checked by kernel `decide` per `(β,p)` chunk in cross-multiplied
Nat form (FamCondFull `w14_patterns` pattern: no ℚ in the checker):
`2·(dp^{i0})+53 ≤ σ(d)·(Σ_{j≤i0}p^j) + E_nat`, where `E_nat` is the Nat
mirror of FamApp's `w18Excess` with `s` ranging over squarefree divisors
of `R0sq=∏_{r∈SA∖suppd}r` generated as subset products
(`w19sFin`, avoiding kernel `Nat.divisors` on `R0sq≤51051`, which hits
maxRecDepth — probe-verified). Soundness (`w19checker_sound`):
checker=true ⟹ `w18Deficit d p i0 ≤ w18Excess R0sq d p i0` in ℚ, since
`w19sFin ⊆ R0sq.divisors.filter(1<·)` (subset products divide `R0sq`)
and terms are ≥0. Assembly (`w19_exactSumCoreR_unconditional`):
at β call sites the tuple `(β,p,q,d,i0)` lies in the generated list
(membership by the generation filters: odd `d`, `suppd⊆SA` via strip
test `w19strip=1`, gcd, `i0=w19imin`), except the skip cases which are
vacuous at call sites (`p=q⇒i≤1` by the `v_q` cap; βa `p=3⇒i≤1` by
`w12_betaA_exps` giving `v_3(M)=1`). Length check `=1741` by decide
verifies the generation against the python count.
-/

namespace Erdos470

open Finset

/-! ## Checker definitions (Nat form, kernel-computable) -/

def w19PVlist (beta : ℕ) : List ℕ :=
  if beta = 0 then [3, 7, 11, 13, 17] else [3, 11, 17, 19, 23]

def w19Qs (beta : ℕ) : List ℕ :=
  if beta = 0 then [5, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
  else [5, 7, 13, 29]

/-- `SA = (PVβ ∪ {q}) ∖ {p}` as a Finset. -/
def w19SA (beta p q : ℕ) : Finset ℕ :=
  (((if beta = 0 then ({3, 7, 11, 13, 17} : Finset ℕ)
    else ({3, 11, 17, 19, 23} : Finset ℕ)) ∪ {q}).erase p)

/-- Upward search for the least `i` (from `i`) with `276 < d·p^i`. -/
def w19iminGo (d p i : ℕ) : ℕ → ℕ
  | 0 => i
  | fuel + 1 => if decide (276 < d * p ^ i) then i
    else w19iminGo d p (i + 1) fuel

/-- `i_min(d,p)`: least `i≥1` with `276 < d·p^i` (for `d≥1, p≥2` it is ≤9,
so fuel 64 is ample; spec in `w19imin_spec`). -/
def w19imin (d p : ℕ) : ℕ :=
  w19iminGo d p 1 64

/-- Skip predicate (decide form), mirroring python `imax1`: -/
def w19skip (beta p q d : ℕ) : Bool :=
  decide (((p = q) ∨ (beta = 0 ∧ p = 3)) ∧ 1 < w19imin d p)

/-- Strip all prime factors in `rs` (with multiplicity, fuel 12 each):
`w19strip d rs = 1` iff every prime factor of `d` lies in `rs`
(for `d < 8192`, so exponents ≤12; see `w19strip_eq_one`). -/
def w19stripGo (m r : ℕ) : ℕ → ℕ
  | 0 => m
  | fuel + 1 => if decide (r ∣ m) then w19stripGo (m / r) r fuel else m

def w19SAList (beta p q : ℕ) : List ℕ :=
  (w19PVlist beta ++ [q]).filter (fun x => x != p)

def w19strip (d : ℕ) (rs : List ℕ) : ℕ :=
  rs.foldl (fun m r => w19stripGo m r 12) d

/-- Generation filter, transcribing wave18_04_check.py lines 104–115. -/
def w19caseCond (beta p q d : ℕ) : Bool :=
  decide (d % 2 = 1) && decide (w19strip d (w19SAList beta p q) = 1) &&
    decide (Nat.gcd d p = 1) && !(w19skip beta p q d)

/-- Generated cases for fixed `(β,p)`, mirroring the python triple loop. -/
def w19casesBP (beta p : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (w19Qs beta).flatMap fun q =>
    if decide (p ∈ w19PVlist beta ++ [q]) then
      (List.range (12 * p)).filterMap fun d =>
        if w19caseCond beta p q d then some (beta, p, q, d, w19imin d p)
        else none
    else []

/-- All cases, over `β∈{0,1}`, `p∈PVβ++Qs(β)` (chunks partition it). -/
def w19casesAll : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [0, 1].flatMap fun beta =>
    (w19PVlist beta ++ w19Qs beta).flatMap fun p => w19casesBP beta p

/-- Complementary primes `SA ∖ supp d` (filter by non-divisibility). -/
def w19comp (beta p q d : ℕ) : Finset ℕ :=
  (w19SA beta p q).filter (fun r => ¬ r ∣ d)

/-- Squarefree divisors `>1` of `R0sq`, generated as subset products. -/
def w19sFin (beta p q d : ℕ) : Finset ℕ :=
  ((w19comp beta p q d).powerset.image (fun T => ∏ r ∈ T, r)).filter (fun s => 1 < s)

/-- Nat mirror of FamApp `w18Excess` over the generated `s`-finset. -/
def w19ENat (beta p q d i0 : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (i0 + 1), p ^ (i0 - t) *
    ∑ s ∈ w19sFin beta p q d, s *
      ∑ u ∈ d.divisors.filter (fun u => s * u ≤ d * p ^ t), u

/-- Nat value of `σ(d·p^{i0})` for `¬p∣d`: `σ(d)·σ(p^{i0})` (geometric sum). -/
def w19sigmaVal (d p i0 : ℕ) : ℕ :=
  sigma d * ∑ j ∈ Finset.range (i0 + 1), p ^ j

/-- Per-case checker (Nat inequality ⟺ deficit base bound, §soundness). -/
def w19checkerCase (c : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (beta, p, q, d, i0) := c
  decide (2 * (d * p ^ i0) + 53 ≤
    w19sigmaVal d p i0 + w19ENat beta p q d i0)

/-! ## Finite certificate: chunk decides + total count -/

theorem w19cases_total_length : w19casesAll.length = 1741 := by decide

theorem w19chunk_0_3 : ∀ c ∈ w19casesBP 0 3, w19checkerCase c = true := by decide
theorem w19chunk_0_5 : ∀ c ∈ w19casesBP 0 5, w19checkerCase c = true := by decide
theorem w19chunk_0_7 : ∀ c ∈ w19casesBP 0 7, w19checkerCase c = true := by decide
theorem w19chunk_0_11 : ∀ c ∈ w19casesBP 0 11, w19checkerCase c = true := by decide
theorem w19chunk_0_13 : ∀ c ∈ w19casesBP 0 13, w19checkerCase c = true := by decide
theorem w19chunk_0_17 : ∀ c ∈ w19casesBP 0 17, w19checkerCase c = true := by decide
theorem w19chunk_0_19 : ∀ c ∈ w19casesBP 0 19, w19checkerCase c = true := by decide
theorem w19chunk_0_23 : ∀ c ∈ w19casesBP 0 23, w19checkerCase c = true := by decide
theorem w19chunk_0_29 : ∀ c ∈ w19casesBP 0 29, w19checkerCase c = true := by decide
theorem w19chunk_0_31 : ∀ c ∈ w19casesBP 0 31, w19checkerCase c = true := by decide
theorem w19chunk_0_37 : ∀ c ∈ w19casesBP 0 37, w19checkerCase c = true := by decide
theorem w19chunk_0_41 : ∀ c ∈ w19casesBP 0 41, w19checkerCase c = true := by decide
theorem w19chunk_0_43 : ∀ c ∈ w19casesBP 0 43, w19checkerCase c = true := by decide
theorem w19chunk_0_47 : ∀ c ∈ w19casesBP 0 47, w19checkerCase c = true := by decide
theorem w19chunk_0_53 : ∀ c ∈ w19casesBP 0 53, w19checkerCase c = true := by decide
theorem w19chunk_0_59 : ∀ c ∈ w19casesBP 0 59, w19checkerCase c = true := by decide
theorem w19chunk_0_61 : ∀ c ∈ w19casesBP 0 61, w19checkerCase c = true := by decide
theorem w19chunk_1_3 : ∀ c ∈ w19casesBP 1 3, w19checkerCase c = true := by decide
theorem w19chunk_1_5 : ∀ c ∈ w19casesBP 1 5, w19checkerCase c = true := by decide
theorem w19chunk_1_7 : ∀ c ∈ w19casesBP 1 7, w19checkerCase c = true := by decide
theorem w19chunk_1_11 : ∀ c ∈ w19casesBP 1 11, w19checkerCase c = true := by decide
theorem w19chunk_1_13 : ∀ c ∈ w19casesBP 1 13, w19checkerCase c = true := by decide
theorem w19chunk_1_17 : ∀ c ∈ w19casesBP 1 17, w19checkerCase c = true := by decide
theorem w19chunk_1_19 : ∀ c ∈ w19casesBP 1 19, w19checkerCase c = true := by decide
theorem w19chunk_1_23 : ∀ c ∈ w19casesBP 1 23, w19checkerCase c = true := by decide
theorem w19chunk_1_29 : ∀ c ∈ w19casesBP 1 29, w19checkerCase c = true := by decide

/-- Combined checker over all generated cases (from chunks, no extra decide). -/
theorem w19checkerAll : ∀ c ∈ w19casesAll, w19checkerCase c = true := by
  intro c hc
  simp only [w19casesAll, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨beta, hbeta, p, hp, hc⟩ := hc
  rcases hbeta with rfl | rfl
  · change p ∈ [3, 7, 11, 13, 17] ++
      [5, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] at hp
    fin_cases hp
    · exact w19chunk_0_3 c hc
    · exact w19chunk_0_7 c hc
    · exact w19chunk_0_11 c hc
    · exact w19chunk_0_13 c hc
    · exact w19chunk_0_17 c hc
    · exact w19chunk_0_5 c hc
    · exact w19chunk_0_19 c hc
    · exact w19chunk_0_23 c hc
    · exact w19chunk_0_29 c hc
    · exact w19chunk_0_31 c hc
    · exact w19chunk_0_37 c hc
    · exact w19chunk_0_41 c hc
    · exact w19chunk_0_43 c hc
    · exact w19chunk_0_47 c hc
    · exact w19chunk_0_53 c hc
    · exact w19chunk_0_59 c hc
    · exact w19chunk_0_61 c hc
  · change p ∈ [3, 11, 17, 19, 23] ++ [5, 7, 13, 29] at hp
    fin_cases hp
    · exact w19chunk_1_3 c hc
    · exact w19chunk_1_11 c hc
    · exact w19chunk_1_17 c hc
    · exact w19chunk_1_19 c hc
    · exact w19chunk_1_23 c hc
    · exact w19chunk_1_5 c hc
    · exact w19chunk_1_7 c hc
    · exact w19chunk_1_13 c hc
    · exact w19chunk_1_29 c hc

/-! ## `w19imin` specification -/

theorem w19iminGo_spec {d p : ℕ} : ∀ (fuel i : ℕ), 1 ≤ i →
    (∀ j, 1 ≤ j → j < i → d * p ^ j ≤ 276) →
    (∃ j, i ≤ j ∧ j < i + fuel ∧ 276 < d * p ^ j) →
    1 ≤ w19iminGo d p i fuel ∧ 276 < d * p ^ (w19iminGo d p i fuel) ∧
      ∀ j, 1 ≤ j → j < w19iminGo d p i fuel → d * p ^ j ≤ 276 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i _ _ hex
    obtain ⟨j, hj1, hj2, -⟩ := hex
    omega
  | succ fuel ih =>
    intro i hi1 himin hex
    unfold w19iminGo
    by_cases h276 : 276 < d * p ^ i
    · rw [if_pos (by simp [h276])]
      exact ⟨hi1, h276, himin⟩
    · rw [if_neg (by simp [h276])]
      obtain ⟨j, hj1, hj2, hj3⟩ := hex
      have hji : i + 1 ≤ j := by
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
        · exact absurd hj3 h276
        · omega
      have hex' : ∃ j, i + 1 ≤ j ∧ j < (i + 1) + fuel ∧ 276 < d * p ^ j :=
        ⟨j, hji, by omega, hj3⟩
      have himin' : ∀ j, 1 ≤ j → j < i + 1 → d * p ^ j ≤ 276 := by
        intro j hj1 hjlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with h | rfl
        · exact himin j hj1 h
        · omega
      exact ih (i + 1) (by omega) himin' hex'

/-- `i_min` spec: least `i≥1` with `276 < d·p^i` (for `0<d`, `2≤p`). -/
theorem w19imin_spec {d p : ℕ} (hd : 0 < d) (hp : 2 ≤ p) :
    1 ≤ w19imin d p ∧ 276 < d * p ^ (w19imin d p) ∧
      ∀ j, 1 ≤ j → j < w19imin d p → d * p ^ j ≤ 276 := by
  apply w19iminGo_spec 64 1 (by norm_num) (by intro j hj1 hjlt; omega)
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  calc (276 : ℕ) < 512 := by norm_num
    _ = 1 * 2 ^ 9 := by norm_num
    _ ≤ d * p ^ 9 := Nat.mul_le_mul hd (Nat.pow_le_pow_left hp 9)

/-! ## Strip specification (support test) -/

theorem w19stripGo_spec {t : ℕ} (ht : t.Prime) :
    ∀ (fuel m : ℕ), w19stripGo m t fuel ∣ m ∧
      ∀ r : ℕ, r.Prime → (w19stripGo m t fuel).factorization r =
        if r = t then m.factorization t - min (m.factorization t) fuel
        else m.factorization r := by
  intro fuel
  induction fuel with
  | zero =>
    intro m
    refine ⟨dvd_refl m, fun r _ => ?_⟩
    by_cases hrt : r = t
    · subst hrt
      simp [w19stripGo]
    · simp [w19stripGo, hrt]
  | succ fuel ih =>
    intro m
    unfold w19stripGo
    by_cases htm : t ∣ m
    · rw [if_pos (by simp [htm])]
      obtain ⟨hdvd, hfac⟩ := ih (m / t)
      have hfact : (m / t).factorization = m.factorization - t.factorization :=
        Nat.factorization_div htm
      refine ⟨dvd_trans hdvd ⟨t, (Nat.div_mul_cancel htm).symm⟩, fun r hr => ?_⟩
      rw [hfac r hr]
      by_cases hrt : r = t
      · rw [if_pos hrt, if_pos hrt]
        have h1 : (m / t).factorization t = m.factorization t - 1 := by
          rw [hfact]
          have ht1 : t.factorization t = 1 := by simp [ht.factorization]
          change m.factorization t - t.factorization t = m.factorization t - 1
          rw [ht1]
        rw [h1]
        omega
      · rw [if_neg hrt, if_neg hrt, hfact]
        have ht0 : t.factorization r = 0 := by
          rw [ht.factorization]
          simp [Finsupp.single_apply, show t ≠ r from fun h => hrt h.symm]
        change m.factorization r - t.factorization r = m.factorization r
        rw [ht0, Nat.sub_zero]
    · rw [if_neg (by simp [htm])]
      refine ⟨dvd_refl m, fun r hr => ?_⟩
      by_cases hrt : r = t
      · subst hrt
        rw [if_pos rfl, Nat.factorization_eq_zero_of_not_dvd htm]
        simp
      · rw [if_neg hrt]

theorem w19stripGo_pos {m t : ℕ} (hm : 0 < m) :
    ∀ fuel, 0 < w19stripGo m t fuel := by
  intro fuel
  induction fuel generalizing m with
  | zero => exact hm
  | succ fuel ih =>
    unfold w19stripGo
    by_cases htm : t ∣ m
    · rw [if_pos (by simp [htm])]
      have ht0 : t ≠ 0 := by
        intro htz
        subst htz
        simp at htm
        omega
      exact ih (Nat.div_pos (Nat.le_of_dvd hm htm) (Nat.pos_of_ne_zero ht0))
    · rw [if_neg (by simp [htm])]
      exact hm

theorem w19strip_eq_one {d : ℕ} {rs : List ℕ} (hdpos : 0 < d)
    (hprime : ∀ r ∈ rs, r.Prime) (hnodup : rs.Nodup)
    (hbound : ∀ r ∈ rs, d.factorization r ≤ 12)
    (hcov : ∀ r, r.Prime → r ∣ d → r ∈ rs) :
    w19strip d rs = 1 := by
  have aux : ∀ (rs : List ℕ) (m : ℕ), 0 < m → m ∣ d →
      (∀ r ∈ rs, r.Prime) → rs.Nodup → (∀ r ∈ rs, d.factorization r ≤ 12) →
      (∀ r, r.Prime → r ∣ m → r ∈ rs) →
      rs.foldl (fun x r => w19stripGo x r 12) m = 1 := by
    intro rs
    induction rs with
    | nil =>
      intro m hmpos _ _ _ _ hcovm
      simp only [List.foldl_nil]
      by_contra hne
      obtain ⟨r, hrprime, hrdvd⟩ := Nat.exists_prime_and_dvd hne
      exact absurd (hcovm r hrprime hrdvd) (by simp)
    | cons t rs ih =>
      intro m hmpos hmd hprime hnodup hbound hcovm
      simp only [List.foldl_cons]
      have htprime : t.Prime := hprime t (List.mem_cons.mpr (Or.inl rfl))
      have htail_prime : ∀ r ∈ rs, r.Prime :=
        fun r hr => hprime r (List.mem_cons_of_mem t hr)
      have hm'pos : 0 < w19stripGo m t 12 := w19stripGo_pos hmpos 12
      have hm'dvd : w19stripGo m t 12 ∣ m := (w19stripGo_spec htprime 12 m).1
      have hmfact : m.factorization t ≤ d.factorization t :=
        (Nat.factorization_le_iff_dvd hmpos.ne' hdpos.ne').mpr hmd t
      refine ih (w19stripGo m t 12) hm'pos (dvd_trans hm'dvd hmd) htail_prime
        (List.nodup_cons.mp hnodup).2
        (fun r hr => hbound r (List.mem_cons_of_mem t hr)) ?_
      intro r hrprime hrdvd'
      have hrm : r ∣ m := dvd_trans hrdvd' hm'dvd
      have hmem : r ∈ t :: rs := hcovm r hrprime hrm
      rcases List.mem_cons.mp hmem with hrt | hrrs
      · exfalso
        rw [hrt] at hrdvd'
        have hge : 1 ≤ (w19stripGo m t 12).factorization t := by
          have h := (htprime.pow_dvd_iff_le_factorization hm'pos.ne').mp
            (show t ^ 1 ∣ w19stripGo m t 12 from by simpa using hrdvd')
          simpa using h
        have hzero : (w19stripGo m t 12).factorization t = 0 := by
          rw [(w19stripGo_spec htprime 12 m).2 t htprime, if_pos rfl]
          have hb : m.factorization t ≤ 12 :=
            le_trans hmfact (hbound t (List.mem_cons.mpr (Or.inl rfl)))
          rw [min_eq_left hb]
          exact Nat.sub_self _
        omega
      · exact hrrs
  exact aux rs d hdpos (dvd_refl d) hprime hnodup hbound hcov

/-- Exponent bound: `d < 8192`, prime `r` ⟹ `v_r(d) ≤ 12`. -/
theorem w19fact_le_12 {d r : ℕ} (hr : r.Prime) (hdpos : 0 < d)
    (hdlt : d < 8192) : d.factorization r ≤ 12 := by
  by_contra h
  push_neg at h
  have hpow : r ^ (d.factorization r) ∣ d :=
    (hr.pow_dvd_iff_le_factorization hdpos.ne').mpr le_rfl
  have hle1 : r ^ (d.factorization r) ≤ d := Nat.le_of_dvd hdpos hpow
  have hle2 : 2 ^ 13 ≤ r ^ (d.factorization r) :=
    le_trans (Nat.pow_le_pow_left hr.two_le 13)
      (Nat.pow_le_pow_right hr.pos h)
  have h8192 : (2 : ℕ) ^ 13 = 8192 := by norm_num
  omega

/-! ## SA prime facts -/

theorem w19SA_prime {beta p q : ℕ} (hq : q.Prime) :
    ∀ r ∈ w19SA beta p q, r.Prime := by
  intro r hr
  have hPVa : ∀ x ∈ ({3, 7, 11, 13, 17} : Finset ℕ), x.Prime := by decide
  have hPVb : ∀ x ∈ ({3, 11, 17, 19, 23} : Finset ℕ), x.Prime := by decide
  by_cases hb : beta = 0
  · subst hb
    simp only [w19SA, if_true, Finset.mem_erase, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr.2 with h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · subst h
      exact hq
  · simp only [w19SA, if_neg hb, Finset.mem_erase, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr.2 with h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · subst h
      exact hq

theorem w19mem_SAList_iff {beta p q r : ℕ} :
    r ∈ w19SAList beta p q ↔ r ∈ w19SA beta p q := by
  by_cases hb : beta = 0
  · subst hb
    simp [w19SAList, w19SA, w19PVlist, Finset.mem_erase]
    exact and_comm
  · simp [hb, w19SAList, w19SA, w19PVlist, Finset.mem_erase]
    exact and_comm

/-! ## Soundness: checker=true ⟹ deficit base bound -/

theorem w19checker_sound {beta p q d i0 : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdpos : 0 < d) (hpd : ¬ p ∣ d)
    (hcase : w19checkerCase (beta, p, q, d, i0) = true) :
    w18Deficit d p i0 ≤ w18Excess (∏ r ∈ w19comp beta p q d, r) d p i0 := by
  have hNat : 2 * (d * p ^ i0) + 53 ≤
      w19sigmaVal d p i0 + w19ENat beta p q d i0 :=
    of_decide_eq_true hcase
  have hcop : Nat.Coprime d p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
  have hcopi : Nat.Coprime d (p ^ i0) := by
    rcases Nat.eq_zero_or_pos i0 with hi | hi
    · subst hi
      simp
    · exact (Nat.coprime_pow_right_iff hi _ _).mpr hcop
  have hsig : w19sigmaVal d p i0 = sigma (d * p ^ i0) := by
    unfold w19sigmaVal
    rw [← sigma_prime_pow_sum hp, ← sigma_mul_of_coprime hcopi]
  have hcomp_prime : ∀ r ∈ w19comp beta p q d, r.Prime := fun r hr =>
    w19SA_prime hq r (Finset.mem_filter.mp hr).1
  have hR0pos : 0 < ∏ r ∈ w19comp beta p q d, r :=
    Finset.prod_pos fun r hr => (hcomp_prime r hr).pos
  have hsub : w19sFin beta p q d ⊆
      (∏ r ∈ w19comp beta p q d, r).divisors.filter (fun s => 1 < s) := by
    intro s hs
    simp only [w19sFin, Finset.mem_filter, Finset.mem_image,
      Finset.mem_powerset] at hs
    obtain ⟨⟨T, hTsub, hsT⟩, hs1⟩ := hs
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hR0pos.ne'⟩, hs1⟩
    rw [← hsT]
    exact Finset.prod_dvd_prod_of_subset T (w19comp beta p q d) (fun r => r) hTsub
  have hEle : ((w19ENat beta p q d i0 : ℕ) : ℚ) ≤
      w18Excess (∏ r ∈ w19comp beta p q d, r) d p i0 := by
    unfold w19ENat w18Excess
    push_cast
    apply Finset.sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro s _ _
    exact mul_nonneg (Nat.cast_nonneg s)
      (Finset.sum_nonneg fun u _ => Nat.cast_nonneg u)
  have hNatQ : ((2 * (d * p ^ i0) + 53 : ℕ) : ℚ) ≤
      (w19sigmaVal d p i0 : ℚ) + (w19ENat beta p q d i0 : ℚ) := by
    exact_mod_cast hNat
  unfold w18Deficit
  rw [← hsig]
  linarith

/-! ## Assembly helpers -/

/-- `v_q(D)≤1` for `D∣Mq`, `q∤M` (the `p=q` skip vacuity). -/
theorem w19fact_q_le_one {M q D : ℕ} (hq : q.Prime) (hM0 : M ≠ 0)
    (hqn : ¬ q ∣ M) (hDdvd : D ∣ M * q) (hD0 : D ≠ 0) :
    D.factorization q ≤ 1 := by
  have hle := (Nat.factorization_le_iff_dvd hD0
    (mul_ne_zero hM0 hq.ne_zero)).mpr hDdvd q
  rw [Nat.factorization_mul hM0 hq.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hqn] at hle
  have h1 : q.factorization q = 1 := by simp [hq.factorization]
  rw [h1] at hle
  omega

/-- `v_3(D)≤1` for `D∣Mq`, βa (the `p=3` skip vacuity; `w12_betaA_exps`). -/
theorem w19fact_3_le_one {M q D : ℕ} (hβ : w8BetaA M) (hM0 : M ≠ 0)
    (hq0 : q ≠ 0) (hq3 : q.factorization 3 = 0) (hDdvd : D ∣ M * q)
    (hD0 : D ≠ 0) : D.factorization 3 ≤ 1 := by
  have hle := (Nat.factorization_le_iff_dvd hD0
    (mul_ne_zero hM0 hq0)).mpr hDdvd 3
  rw [Nat.factorization_mul hM0 hq0, Finsupp.add_apply,
    (w12_betaA_exps hβ).1, hq3] at hle
  omega

theorem w19odd_of_dvd_mul {d N : ℕ} (hdvd : d ∣ N) (hodd : Odd N) : Odd d := by
  rw [Nat.odd_iff] at hodd ⊢
  obtain ⟨c, hc⟩ := hdvd
  by_cases h0 : d % 2 = 0
  · rw [hc, Nat.mul_mod, h0] at hodd
    simp at hodd
  · have hlt : d % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega

theorem w19imin_le_of_gt {d p i : ℕ} (hdpos : 0 < d) (hp2 : 2 ≤ p)
    (hi1 : 1 ≤ i) (hgt : 276 < d * p ^ i) : w19imin d p ≤ i := by
  by_contra hlt
  push_neg at hlt
  have hle := (w19imin_spec hdpos hp2).2.2 i hi1 hlt
  omega

theorem w19SAList_nodup {beta p q : ℕ} (hqPV : q ∉ w19PVlist beta) :
    (w19SAList beta p q).Nodup := by
  have hPV : (w19PVlist beta).Nodup := by
    by_cases hb : beta = 0 <;> simp [hb, w19PVlist]
  have happ : (w19PVlist beta ++ [q]).Nodup :=
    hPV.append (List.nodup_singleton q) (List.disjoint_singleton.2 hqPV)
  exact happ.filter _

/-- Generic β-branch assembly: supp-shape facts + skip-vacuity input
⟹ exact-sum conclusion at `(M,q,D,p)`. -/
theorem w19_exactSum_of_branch {M q D p beta : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hM0 : M ≠ 0)
    (hModd : Odd M) (hqodd : Odd q)
    (hD : D ∈ (M * q).properDivisors) (h276 : 276 < D)
    (hpD : p ∣ D) (hdlt : w8Cofactor D p < 12 * p)
    (h1le : 1 ≤ D.factorization p)
    (hsigma : sigma D < 2 * D + 53)
    (hsuppA : (w8Cofactor (M * q) p).primeFactors = w19SA beta p q)
    (hqmem : q ∈ w19Qs beta)
    (hpPVorq : p ∈ w19PVlist beta ∨ p = q)
    (hqPV : q ∉ w19PVlist beta)
    (hbeta_val : beta = 0 ∨ beta = 1)
    (hp61 : p ≤ 61)
    (hskipvac : ((p = q) ∨ (beta = 0 ∧ p = 3)) → D.factorization p ≤ 1) :
    2 * D + 53 ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
      p ^ (D.factorization p - t) *
        Psi (w8Cofactor (M * q) p) (w8Cofactor D p * p ^ t + 1) := by
  have hMq0 : M * q ≠ 0 := mul_ne_zero hM0 hq.ne_zero
  have hD0 : D ≠ 0 := by omega
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
  obtain ⟨hA0, hpA, hNeq, hDeq, -⟩ := w15_decomp_eq hMq0 hD0 hp hDdvd
  obtain ⟨-, hpd, -, -, -⟩ := w15_decomp_eq hD0 hD0 hp (dvd_refl D)
  have hdA : w8Cofactor D p ∣ w8Cofactor (M * q) p := by
    have hcop1 : Nat.Coprime (w8Cofactor D p) p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
    have hcopa : Nat.Coprime (w8Cofactor D p) (p ^ (M * q).factorization p) :=
      (Nat.coprime_pow_right_iff (hp.factorization_pos_of_dvd hMq0
        (dvd_trans hpD hDdvd)) _ _).mpr hcop1
    apply hcopa.dvd_of_dvd_mul_right
    rw [← hNeq]
    refine dvd_trans ?_ hDdvd
    exact ⟨p ^ D.factorization p, hDeq⟩
  have hdpos : 0 < w8Cofactor D p := by
    by_contra h0
    have hz : w8Cofactor D p = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hDeq
    simp at hDeq
    exact hD0 hDeq
  have hdodd : Odd (w8Cofactor D p) :=
    w19odd_of_dvd_mul (dvd_trans ⟨p ^ D.factorization p, hDeq⟩ hDdvd)
      (hModd.mul hqodd)
  have hsuppdSA : (w8Cofactor D p).primeFactors ⊆ w19SA beta p q := by
    intro r hr
    have hrA : r ∈ (w8Cofactor (M * q) p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
        dvd_trans (Nat.mem_primeFactors.mp hr).2.1 hdA, hA0⟩
    rwa [hsuppA] at hrA
  have hd8192 : w8Cofactor D p < 8192 := by omega
  have hstrip : w19strip (w8Cofactor D p) (w19SAList beta p q) = 1 := by
    apply w19strip_eq_one hdpos
    · intro r hr
      exact w19SA_prime hq r (w19mem_SAList_iff.mp hr)
    · exact w19SAList_nodup hqPV
    · intro r hr
      exact w19fact_le_12 (w19SA_prime hq r (w19mem_SAList_iff.mp hr))
        hdpos hd8192
    · intro r hrprime hrdvd
      exact w19mem_SAList_iff.mpr
        (hsuppdSA (Nat.mem_primeFactors.mpr ⟨hrprime, hrdvd, hdpos.ne'⟩))
  have hgt : 276 < w8Cofactor D p * p ^ (D.factorization p) := by
    rw [← hDeq]
    exact h276
  have hi0le : w19imin (w8Cofactor D p) p ≤ D.factorization p :=
    w19imin_le_of_gt hdpos hp.two_le h1le hgt
  have hgcd1 : Nat.gcd (w8Cofactor D p) p = 1 :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
  by_cases hskip : ((p = q) ∨ (beta = 0 ∧ p = 3)) ∧
      1 < w19imin (w8Cofactor D p) p
  · exfalso
    have hle1 := hskipvac hskip.1
    omega
  · have hpmemAppend : p ∈ w19PVlist beta ++ [q] := by
      rcases hpPVorq with h | h
      · exact List.mem_append_left _ h
      · rw [h]
        exact List.mem_append_right _ (by simp)
    have hcondtrue : w19caseCond beta p q (w8Cofactor D p) = true := by
      have hskipf : w19skip beta p q (w8Cofactor D p) = false := by
        simp [w19skip, hskip]
      simp [w19caseCond, Nat.odd_iff.mp hdodd, hstrip, hgcd1, hskipf]
    have hmem : (beta, p, q, w8Cofactor D p,
        w19imin (w8Cofactor D p) p) ∈ w19casesAll := by
      simp only [w19casesAll, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false]
      refine ⟨beta, hbeta_val, p, ?_, ?_⟩
      · rcases hpPVorq with h | h
        · exact List.mem_append_left _ h
        · rw [h]
          exact List.mem_append_right _ hqmem
      · simp only [w19casesBP, List.mem_flatMap]
        refine ⟨q, hqmem, ?_⟩
        rw [if_pos (by simp only [decide_eq_true_eq]; exact hpmemAppend),
          List.mem_filterMap]
        refine ⟨w8Cofactor D p, List.mem_range.mpr hdlt, ?_⟩
        show (if w19caseCond beta p q (w8Cofactor D p) then
            some (beta, p, q, w8Cofactor D p, w19imin (w8Cofactor D p) p)
          else none) =
          some (beta, p, q, w8Cofactor D p, w19imin (w8Cofactor D p) p)
        rw [if_pos hcondtrue]
    have hcheck := w19checkerAll _ hmem
    have hbase0 := w19checker_sound hp hq hdpos hpd hcheck
    have hS : ∀ r ∈ w19comp beta p q (w8Cofactor D p),
        r.Prime ∧ r ∣ w8Cofactor (M * q) p ∧ ¬ r ∣ w8Cofactor D p := by
      intro r hr
      have hrSA := (Finset.mem_filter.mp hr).1
      have hrnot := (Finset.mem_filter.mp hr).2
      have hrA : r ∈ (w8Cofactor (M * q) p).primeFactors := by
        rwa [← hsuppA] at hrSA
      have hmem := Nat.mem_primeFactors.mp hrA
      exact ⟨hmem.1, hmem.2.1, hrnot⟩
    have hexact := w18_exactSum_of_supp_shape hp hpA hdA hdpos hdlt hS
      (by rw [← hDeq]; exact hsigma) ⟨w19imin (w8Cofactor D p) p, hi0le, hbase0⟩
    rwa [← hDeq] at hexact

/-- **Headline: native final CoreR proved unconditionally** (★ closed
by kernel decide over the generated combo list; no residual). -/
theorem w19_exactSumCoreR_unconditional : w18ExactSumCoreR := by
  constructor
  · intro M q hadm hpmax hβ D hD h276 p hp hpD hdlt h1le _hsupp hsigma
    have hadm0 := hadm
    obtain ⟨hq, hqn, hqodd, hM0, hModd, -, -, -⟩ := hadm
    have hMq0 : M * q ≠ 0 := mul_ne_zero (by omega) hq.ne_zero
    have hD0 : D ≠ 0 := by omega
    have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
    have hsuppMq : (M * q).primeFactors = {3, 7, 11, 13, 17} ∪ {q} := by
      rw [Nat.primeFactors_mul (by omega) hq.ne_zero,
        w20_betaA_supp hβ hpmax hModd hM0, hq.primeFactors]
    have hsuppA : (w8Cofactor (M * q) p).primeFactors = w19SA 0 p q := by
      rw [w20_supp_cofactor hp hMq0, hsuppMq]
      unfold w19SA
      simp
    have hqmem : q ∈ w19Qs 0 := by
      have h := w20_q_mem_betaA hadm0 hpmax hβ
      simpa [w19Qs, w12QsA] using h
    have hpPVorq : p ∈ w19PVlist 0 ∨ p = q := by
      have hpMq : p ∈ (M * q).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpD hDdvd, hMq0⟩
      rw [hsuppMq, Finset.mem_union] at hpMq
      rcases hpMq with h | h
      · left
        have hle : ∀ x ∈ ({3, 7, 11, 13, 17} : Finset ℕ),
            x ∈ w19PVlist 0 := by decide
        exact hle p h
      · right
        simpa using h
    have hqPV : q ∉ w19PVlist 0 := by
      have hle : ∀ x ∈ w19Qs 0, x ∉ w19PVlist 0 := by decide
      exact hle q hqmem
    have hp61 : p ≤ 61 := by
      rcases hpPVorq with h | h
      · have hle : ∀ x ∈ w19PVlist 0, x ≤ 17 := by decide
        exact le_trans (hle p h) (by norm_num)
      · have hle : ∀ x ∈ w19Qs 0, x ≤ 61 := by decide
        have hq61 := hle q hqmem
        omega
    have hskipvac : ((p = q) ∨ ((0 : ℕ) = 0 ∧ p = 3)) →
        D.factorization p ≤ 1 := by
      intro hcase
      rcases hcase with hpq | ⟨-, hp3⟩
      · subst hpq
        exact w19fact_q_le_one hq (by omega) hqn hDdvd hD0
      · subst hp3
        have hq3 : q.factorization 3 = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro h3dvd
          have hne3 : q ≠ 3 := by
            have hle : ∀ x ∈ w19Qs 0, x ≠ 3 := by decide
            exact hle q hqmem
          exact hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h3dvd).symm
        exact w19fact_3_le_one hβ (by omega) hq.ne_zero hq3 hDdvd hD0
    exact w19_exactSum_of_branch hp hq (by omega) hModd hqodd hD h276 hpD
      hdlt h1le hsigma hsuppA hqmem hpPVorq hqPV (Or.inl rfl) hp61 hskipvac
  · intro M q hadm hpmax hβ D hD h276 p hp hpD hdlt h1le _hsupp hsigma
    have hadm0 := hadm
    obtain ⟨hq, hqn, hqodd, hM0, hModd, -, -, -⟩ := hadm
    have hMq0 : M * q ≠ 0 := mul_ne_zero (by omega) hq.ne_zero
    have hD0 : D ≠ 0 := by omega
    have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
    have hsuppMq : (M * q).primeFactors = {3, 11, 17, 19, 23} ∪ {q} := by
      rw [Nat.primeFactors_mul (by omega) hq.ne_zero,
        w20_betaB_supp hβ hpmax hModd hM0, hq.primeFactors]
    have hsuppA : (w8Cofactor (M * q) p).primeFactors = w19SA 1 p q := by
      rw [w20_supp_cofactor hp hMq0, hsuppMq]
      unfold w19SA
      simp
    have hqmem : q ∈ w19Qs 1 := by
      have h := w20_q_mem_betaB hadm0 hpmax hβ
      simpa [w19Qs, w12QsB] using h
    have hpPVorq : p ∈ w19PVlist 1 ∨ p = q := by
      have hpMq : p ∈ (M * q).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpD hDdvd, hMq0⟩
      rw [hsuppMq, Finset.mem_union] at hpMq
      rcases hpMq with h | h
      · left
        have hle : ∀ x ∈ ({3, 11, 17, 19, 23} : Finset ℕ),
            x ∈ w19PVlist 1 := by decide
        exact hle p h
      · right
        simpa using h
    have hqPV : q ∉ w19PVlist 1 := by
      have hle : ∀ x ∈ w19Qs 1, x ∉ w19PVlist 1 := by decide
      exact hle q hqmem
    have hp61 : p ≤ 61 := by
      rcases hpPVorq with h | h
      · have hle : ∀ x ∈ w19PVlist 1, x ≤ 23 := by decide
        exact le_trans (hle p h) (by norm_num)
      · have hle : ∀ x ∈ w19Qs 1, x ≤ 61 := by decide
        have hq61 := hle q hqmem
        omega
    have hskipvac : ((p = q) ∨ ((1 : ℕ) = 0 ∧ p = 3)) →
        D.factorization p ≤ 1 := by
      intro hcase
      rcases hcase with hpq | ⟨hcontra, -⟩
      · subst hpq
        exact w19fact_q_le_one hq (by omega) hqn hDdvd hD0
      · norm_num at hcontra
    exact w19_exactSum_of_branch hp hq (by omega) hModd hqodd hD h276 hpD
      hdlt h1le hsigma hsuppA hqmem hpPVorq hqPV (Or.inr rfl) hp61 hskipvac

end Erdos470

