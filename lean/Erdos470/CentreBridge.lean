import Erdos470.Regime2
import Mathlib.Data.Finset.Sort

/-!
# Erdos470 gap B (Regime II): bridge `Sumset.complete` to divisor finsets

Transplantable, `sorry`-free lemmas.  Nothing here is proved from arithmetic
about divisors beyond `sum_properDivisors` / `Psi` unfolding: the remaining
arithmetic inputs are isolated as *named hypotheses* of the conditional
theorems `centre_of_seed_and_growth`, `centre_enum_of_seed_and_growth`,
`centre_enum_of_seed_and_Psi`, `centre_enum_of_seed_base_doubling`.

Contents:
* `full_interval_of_complete` / `centre_interval_of_complete` — `Sumset.complete`
  for an arbitrary strictly monotone enumeration `a` of a finset `S`, with the
  right endpoint rewritten as `∑ s ∈ S, s`.  The centre interval
  `[a i₀, (∑ S) - a i₀]` is the sub-interval obtained by complementation
  symmetry (`compl_mem_centre_interval` uses `Sumset.compl` explicitly).
* `enumOfFinset` — a strictly monotone `ℕ → ℕ` enumeration of any `Finset ℕ`
  built from `Finset.orderEmbOfFin` (tail `i + ∑ S + 1` past the card), with
  `(range card).image enum = S`.
* `asum_eq_sum_filter_lt`, `asum_eq_Psi` — `asum a m` is the sum of the
  elements of `S` (resp. proper divisors of `M`) below `a m`, i.e. `Psi M (a m)`.
  Hence the growth hypothesis of `Sumset.complete` is exactly
  `Ψ_M(D) ≥ D + a i₀ - 1` at `D = a m`, equivalently (via `PsiLe`)
  `2D + a i₀ ≤ Ψ_M^{≤}(D) + 1`.
* `LateDoubling` (statement B′) + `growth_of_lateDoubling`: late doubling
  propagates the growth condition from its base case at `m = i₀ + 1`.
* `centre_of_seed_and_growth` (and specialisations): `centre_hypothesis`
  modulo explicit seed / growth (or Ψ) / size hypotheses, with witness
  `A = a i₀` (resp. the `i₀`-th proper divisor in increasing order).
-/
namespace Erdos470

open Finset

/-- The growth condition required by `Sumset.complete`, bundled. -/
def GrowthCond (a : ℕ → ℕ) (k i₀ : ℕ) : Prop :=
  ∀ m : ℕ, i₀ < m → m < k → a m + a i₀ ≤ asum a m + 1

/-- **B′ (late doubling).** Consecutive terms of the enumeration at most double
from index `i₀` on (while below `k`). -/
def LateDoubling (a : ℕ → ℕ) (k i₀ : ℕ) : Prop :=
  ∀ m : ℕ, i₀ ≤ m → m + 1 < k → a (m + 1) ≤ 2 * a m

theorem LateDoubling.mono {a : ℕ → ℕ} {k i₁ i₂ : ℕ} (h : LateDoubling a k i₁)
    (hle : i₁ ≤ i₂) : LateDoubling a k i₂ :=
  fun m hm hmk => h m (le_trans hle hm) hmk

/-- `Ψ_M^{≤}(D) = Ψ_M(D+1)`: sum of divisors of `M` that are `≤ D`. -/
def PsiLe (M D : ℕ) : ℕ := Psi M (D + 1)

/-- The sum `asum a k` is the sum over the image finset `(range k).image a`. -/
theorem asum_eq_sum_image {a : ℕ → ℕ} (ha : StrictMono a) (k : ℕ) :
    asum a k = ∑ s ∈ (Finset.range k).image a, s := by
  unfold asum
  have hinj : Set.InjOn a ((Finset.range k : Finset ℕ) : Set ℕ) := ha.injective.injOn
  rw [Finset.sum_image hinj]

/-- **Bridge, full interval.** `Sumset.complete` transported to an arbitrary
finset `S` enumerated strictly monotonically by `a`. -/
theorem full_interval_of_complete {S : Finset ℕ} {a : ℕ → ℕ} (ha : StrictMono a)
    {k i₀ : ℕ} (hi₀ : i₀ < k) (himage : (Finset.range k).image a = S)
    (hseed : Set.Icc (a i₀) (asum a (i₀ + 1)) ⊆
      Sumset ((Finset.range (i₀ + 1)).image a))
    (hgrowth : GrowthCond a k i₀) :
    Set.Icc (a i₀) (∑ s ∈ S, s) ⊆ Sumset S := by
  have h := Sumset.complete ha k i₀ hi₀ hseed hgrowth
  rw [asum_eq_sum_image ha k, himage] at h
  exact h

/-- Complementation symmetry of a centre interval, via `Sumset.compl`:
if `[A, total - A] ⊆ Σ(S)` then the complement of every point of the interval
lies again in `Σ(S)` (and in the interval, when `A ≤ total - A`). -/
theorem compl_mem_centre_interval {S : Finset ℕ} {A : ℕ}
    (h : Set.Icc A ((∑ s ∈ S, s) - A) ⊆ Sumset S) {x : ℕ}
    (hx : x ∈ Set.Icc A ((∑ s ∈ S, s) - A)) :
    (∑ s ∈ S, s) - x ∈ Sumset S :=
  Sumset.compl (h hx)

/-- **Bridge, centre interval.** `[a i₀, (∑ S) - a i₀] ⊆ Σ(S)`.  This is a
sub-interval of the full interval given by `full_interval_of_complete`; the
symmetric end is exactly the `Sumset.compl`-mirror of `[a i₀, ∑ S]`. -/
theorem centre_interval_of_complete {S : Finset ℕ} {a : ℕ → ℕ} (ha : StrictMono a)
    {k i₀ : ℕ} (hi₀ : i₀ < k) (himage : (Finset.range k).image a = S)
    (hseed : Set.Icc (a i₀) (asum a (i₀ + 1)) ⊆
      Sumset ((Finset.range (i₀ + 1)).image a))
    (hgrowth : GrowthCond a k i₀) :
    Set.Icc (a i₀) ((∑ s ∈ S, s) - a i₀) ⊆ Sumset S := by
  intro x hx
  exact full_interval_of_complete ha hi₀ himage hseed hgrowth
    ⟨hx.1, le_trans hx.2 (Nat.sub_le _ _)⟩

/-- Earlier enumeration terms are exactly the elements of `S` below `a m`. -/
theorem range_image_eq_filter_lt {S : Finset ℕ} {a : ℕ → ℕ} (ha : StrictMono a)
    {k m : ℕ} (hm : m < k) (himage : (Finset.range k).image a = S) :
    (Finset.range m).image a = S.filter (· < a m) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, ha hj⟩
    rw [← himage]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_trans hj hm), rfl⟩
  · rintro ⟨hxS, hxlt⟩
    rw [← himage] at hxS
    obtain ⟨j, hjk, hjx⟩ := Finset.mem_image.mp hxS
    have hj : j < m := by
      have hlt : a j < a m := hjx ▸ hxlt
      exact (ha.lt_iff_lt).mp hlt
    exact ⟨j, hj, hjx⟩

/-- `asum a m = ∑ s ∈ S.filter (· < a m), s` for an enumeration of `S`. -/
theorem asum_eq_sum_filter_lt {S : Finset ℕ} {a : ℕ → ℕ} (ha : StrictMono a)
    {k m : ℕ} (hm : m < k) (himage : (Finset.range k).image a = S) :
    asum a m = ∑ s ∈ S.filter (· < a m), s := by
  rw [asum_eq_sum_image ha m, range_image_eq_filter_lt ha hm himage]

/-- For an enumeration of `M.properDivisors`, `asum a m = Psi M (a m)`:
divisors of `M` below `a m < M` are already proper divisors. -/
theorem asum_eq_Psi {M : ℕ} {a : ℕ → ℕ} (ha : StrictMono a)
    {k m : ℕ} (hm : m < k) (himage : (Finset.range k).image a = M.properDivisors) :
    asum a m = Psi M (a m) := by
  rw [asum_eq_sum_filter_lt ha hm himage]
  have ham : a m ∈ M.properDivisors := by
    rw [← himage]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
  have hltM : a m < M := (Nat.mem_properDivisors.mp ham).2
  have hM0 : M ≠ 0 := by omega
  have hfilter : M.properDivisors.filter (· < a m) = M.divisors.filter (· < a m) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd, hdltM⟩, hdlt⟩
      exact ⟨⟨hdvd, hM0⟩, hdlt⟩
    · rintro ⟨⟨hdvd, _⟩, hdlt⟩
      exact ⟨⟨hdvd, lt_trans hdlt hltM⟩, hdlt⟩
  rw [hfilter]
  unfold Psi
  rw [Finset.sum_filter]

/-- Growth in `Ψ`-form implies the growth condition of `Sumset.complete`. -/
theorem growth_of_Psi {M : ℕ} {a : ℕ → ℕ} (ha : StrictMono a) {k i₀ : ℕ}
    (himage : (Finset.range k).image a = M.properDivisors)
    (hPsi : ∀ m : ℕ, i₀ < m → m < k → a m + a i₀ ≤ Psi M (a m) + 1) :
    GrowthCond a k i₀ := by
  intro m hm1 hmk
  rw [asum_eq_Psi ha hmk himage]
  exact hPsi m hm1 hmk

/-- `Ψ_M^{≤}(D) = Ψ_M(D) + D` when `D ∣ M`. -/
theorem PsiLe_eq {M D : ℕ} (hD : D ∈ M.divisors) : PsiLe M D = Psi M D + D := by
  have hfilter : M.divisors.filter (· < D + 1) = insert D (M.divisors.filter (· < D)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hd, hdlt⟩
      rcases (Nat.lt_succ_iff_lt_or_eq).mp hdlt with h | h
      · exact Or.inr ⟨hd, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hd, hdlt⟩)
      · exact ⟨hD, by omega⟩
      · exact ⟨hd, by omega⟩
  have hnot : D ∉ M.divisors.filter (· < D) := by
    simp
  unfold PsiLe Psi
  rw [← Finset.sum_filter, ← Finset.sum_filter, hfilter, Finset.sum_insert hnot]
  omega

/-- The `2D + K` form: with `K = a i₀`, `2D + K ≤ Ψ_M^{≤}(D) + 1` is the growth
condition at `D`. -/
theorem two_mul_add_le_PsiLe_iff {M D A : ℕ} (hD : D ∈ M.divisors) :
    (2 * D + A ≤ PsiLe M D + 1) ↔ (D + A ≤ Psi M D + 1) := by
  rw [PsiLe_eq hD]
  omega

/-- **Late doubling propagates growth.** If the growth condition holds at the
base index `i₀ + 1` and consecutive terms at most double from there on, then
the growth condition holds at every later index below `k`:
`asum a (m+1) + 1 = asum a m + a m + 1 ≥ 2 * a m + a i₀ ≥ a (m+1) + a i₀`. -/
theorem growth_of_lateDoubling {a : ℕ → ℕ} {k i₀ : ℕ}
    (hbase : a (i₀ + 1) + a i₀ ≤ asum a (i₀ + 1) + 1)
    (hdouble : LateDoubling a k (i₀ + 1)) : GrowthCond a k i₀ := by
  intro m hm1 hmk
  -- induction on t = m - (i₀ + 1)
  have key : ∀ t : ℕ, i₀ + 1 + t < k →
      a (i₀ + 1 + t) + a i₀ ≤ asum a (i₀ + 1 + t) + 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using hbase
    | succ t ih =>
      intro ht
      have ht' : i₀ + 1 + t < k := by omega
      have ih' := ih ht'
      have hstep : a (i₀ + 1 + t + 1) ≤ 2 * a (i₀ + 1 + t) :=
        hdouble (i₀ + 1 + t) (by omega) (by omega)
      have hsum : asum a (i₀ + 1 + t + 1) = asum a (i₀ + 1 + t) + a (i₀ + 1 + t) := by
        have h := Finset.sum_range_succ (fun j => a j) (i₀ + 1 + t)
        simpa [asum] using h
      have heq : i₀ + 1 + (t + 1) = i₀ + 1 + t + 1 := by omega
      rw [heq]
      omega
  have hm_eq : i₀ + 1 + (m - (i₀ + 1)) = m := by omega
  have h := key (m - (i₀ + 1)) (by omega)
  rw [hm_eq] at h
  exact h

/-- **Late doubling + large seed top ⇒ growth (pure sequence lemma).**
Doubling from `i₀` gives `a (i₀+1) ≤ 2 * a i₀`; if moreover the seed top
satisfies `3 * a i₀ ≤ asum a (i₀+1) + 1`, the base case of
`growth_of_lateDoubling` follows, and doubling propagates it.  (The largeness
hypothesis cannot be dropped: see `lateDoubling_not_implies_growth`.) -/
theorem growth_of_lateDoubling_of_large_seed {a : ℕ → ℕ} {k i₀ : ℕ}
    (hdouble : LateDoubling a k i₀)
    (hlarge : 3 * a i₀ ≤ asum a (i₀ + 1) + 1) : GrowthCond a k i₀ := by
  by_cases hk : i₀ + 1 < k
  · refine growth_of_lateDoubling ?_ (hdouble.mono (by omega : i₀ ≤ i₀ + 1))
    have hstep := hdouble i₀ (le_refl i₀) hk
    omega
  · intro m hm1 hmk
    omega

/-- **B′ + seed do not suffice alone.**  For `a m = 2^m`, `k = 3`, `i₀ = 1`:
`a` is strictly monotone, the seed interval `[a 1, asum a 2] = [2, 3]` is covered
by `Σ({1, 2})`, and late doubling holds with equality from `i₀` on — yet growth
fails at `m = 2` (`a 2 + a 1 = 6 > asum a 2 + 1 = 4`).  Hence any
"B′ ⇒ growth" statement needs a base-case / large-seed hypothesis, as in
`growth_of_lateDoubling` and `growth_of_lateDoubling_of_large_seed`. -/
theorem lateDoubling_not_implies_growth :
    ∃ (a : ℕ → ℕ) (k i₀ : ℕ), StrictMono a ∧
      (Set.Icc (a i₀) (asum a (i₀ + 1)) ⊆
        Sumset ((Finset.range (i₀ + 1)).image a)) ∧
      LateDoubling a k i₀ ∧ ¬ GrowthCond a k i₀ := by
  refine ⟨fun m => 2 ^ m, 3, 1, ?_, ?_, ?_, ?_⟩
  · exact strictMono_nat_of_lt_succ (fun n => by
      have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
      rw [pow_succ]
      omega)
  · have hasum : asum (fun m => 2 ^ m) 2 = 3 := by
      simp [asum, Finset.sum_range_succ]
    intro x hx
    have hx2 : x = 2 ∨ x = 3 := by
      have h1 : (2 : ℕ) ≤ x := by simpa using hx.1
      have h2 : x ≤ 3 := by rw [hasum] at hx; exact hx.2
      omega
    have hmem2 : (2 : ℕ) ∈ (Finset.range 2).image (fun m => 2 ^ m) := by
      refine Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by norm_num), ?_⟩
      norm_num
    have hmem1 : (1 : ℕ) ∈ (Finset.range 2).image (fun m => 2 ^ m) := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), ?_⟩
      norm_num
    rcases hx2 with rfl | rfl
    · exact Sumset.single hmem2
    · simp only [Sumset, Set.mem_setOf_eq]
      refine ⟨{1, 2}, ?_, ?_⟩
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hmem1
        · exact hmem2
      · simp [Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)]
  · intro m hm1 hm2
    have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
    show (2 : ℕ) ^ (m + 1) ≤ 2 * 2 ^ m
    rw [pow_succ]
    omega
  · intro hg
    have h := hg 2 (by norm_num) (by norm_num)
    have hasum : asum (fun m => 2 ^ m) 2 = 3 := by
      simp [asum, Finset.sum_range_succ]
    rw [hasum] at h
    norm_num at h

/-- Strictly monotone enumeration of a finset `S : Finset ℕ` by
`orderEmbOfFin` on `range #(S)`, continued by `i + ∑ S + 1` afterwards. -/
def enumOfFinset (S : Finset ℕ) : ℕ → ℕ :=
  fun i => if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩
    else i + (∑ s ∈ S, s) + 1

theorem enumOfFinset_apply_lt {S : Finset ℕ} {i : ℕ} (hi : i < S.card) :
    enumOfFinset S i = S.orderEmbOfFin rfl ⟨i, hi⟩ := by
  unfold enumOfFinset
  rw [dif_pos hi]

theorem enumOfFinset_mem {S : Finset ℕ} {i : ℕ} (hi : i < S.card) :
    enumOfFinset S i ∈ S := by
  rw [enumOfFinset_apply_lt hi]
  exact Finset.orderEmbOfFin_mem S rfl ⟨i, hi⟩

theorem enumOfFinset_le_sum {S : Finset ℕ} {i : ℕ} (hi : i < S.card) :
    enumOfFinset S i ≤ ∑ s ∈ S, s := by
  exact Finset.single_le_sum (f := fun s : ℕ => s) (fun _ _ => Nat.zero_le _)
    (enumOfFinset_mem hi)

theorem enumOfFinset_strictMono (S : Finset ℕ) : StrictMono (enumOfFinset S) := by
  intro i j hij
  by_cases hi : i < S.card
  · by_cases hj : j < S.card
    · rw [enumOfFinset_apply_lt hi, enumOfFinset_apply_lt hj]
      exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
    · have hle : enumOfFinset S i ≤ ∑ s ∈ S, s := enumOfFinset_le_sum hi
      have hval : enumOfFinset S j = j + (∑ s ∈ S, s) + 1 := by
        unfold enumOfFinset
        rw [dif_neg hj]
      omega
  · by_cases hj : j < S.card
    · omega
    · have hval_i : enumOfFinset S i = i + (∑ s ∈ S, s) + 1 := by
        unfold enumOfFinset
        rw [dif_neg hi]
      have hval_j : enumOfFinset S j = j + (∑ s ∈ S, s) + 1 := by
        unfold enumOfFinset
        rw [dif_neg hj]
      omega

theorem range_image_enumOfFinset (S : Finset ℕ) :
    (Finset.range S.card).image (enumOfFinset S) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
    have hi' : i < S.card := Finset.mem_range.mp hi
    rw [← hix]
    exact enumOfFinset_mem hi'
  · intro hx
    have hrange := Finset.range_orderEmbOfFin S (rfl : S.card = S.card)
    have hx' : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [hrange]
      exact hx
    obtain ⟨j, hj⟩ := hx'
    refine Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, ?_⟩
    rw [enumOfFinset_apply_lt j.isLt]
    exact hj

/-- **Conditional `centre_hypothesis` (seed + growth + size), generic `a`.**
The existential witness is `A = a i₀`.  Hypotheses are exactly the arithmetic
input Regime II still needs: the seed interval, the growth condition, and the
two size bounds `A ≤ d·q`, `A ≤ cap M - d·q`. -/
theorem centre_of_seed_and_growth (M q : ℕ) (_hM1 : 1 < M) (_hM : Odd M)
    (_hd : 0 < deficiency M) (_hmin : ∀ p, p.Prime → p ∣ M → 29 ≤ p) (_hq : q.Prime)
    (_hadm : (2 * q : ℚ) / (q + 1) < I M)
    {a : ℕ → ℕ} (ha : StrictMono a) {k i₀ : ℕ} (hi₀ : i₀ < k)
    (himage : (Finset.range k).image a = M.properDivisors)
    (hseed : Set.Icc (a i₀) (asum a (i₀ + 1)) ⊆
      Sumset ((Finset.range (i₀ + 1)).image a))
    (hgrowth : GrowthCond a k i₀)
    (hsize1 : a i₀ ≤ dnat M * q) (hsize2 : a i₀ ≤ cap M - dnat M * q) :
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q := by
  refine ⟨a i₀, ?_, hsize1, hsize2⟩
  have h := centre_interval_of_complete ha hi₀ himage hseed hgrowth
  rwa [sum_properDivisors] at h

/-- Conditional `centre_hypothesis` for the canonical enumeration
`enumOfFinset M.properDivisors` (seed + growth + size). -/
theorem centre_enum_of_seed_and_growth (M q : ℕ) (hM1 : 1 < M) (hM : Odd M)
    (hd : 0 < deficiency M) (hmin : ∀ p, p.Prime → p ∣ M → 29 ≤ p) (hq : q.Prime)
    (hadm : (2 * q : ℚ) / (q + 1) < I M)
    {i₀ : ℕ} (hi₀ : i₀ < M.properDivisors.card)
    (hseed : Set.Icc ((enumOfFinset M.properDivisors) i₀)
        (asum (enumOfFinset M.properDivisors) (i₀ + 1)) ⊆
      Sumset ((Finset.range (i₀ + 1)).image (enumOfFinset M.properDivisors)))
    (hgrowth : GrowthCond (enumOfFinset M.properDivisors) M.properDivisors.card i₀)
    (hsize1 : (enumOfFinset M.properDivisors) i₀ ≤ dnat M * q)
    (hsize2 : (enumOfFinset M.properDivisors) i₀ ≤ cap M - dnat M * q) :
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q :=
  centre_of_seed_and_growth M q hM1 hM hd hmin hq hadm (enumOfFinset_strictMono _)
    hi₀ (range_image_enumOfFinset _) hseed hgrowth hsize1 hsize2

/-- Conditional `centre_hypothesis`, growth stated in `Ψ`-form:
`∀ D` (later proper divisors) `D + A ≤ Ψ_M(D) + 1`. -/
theorem centre_enum_of_seed_and_Psi (M q : ℕ) (hM1 : 1 < M) (hM : Odd M)
    (hd : 0 < deficiency M) (hmin : ∀ p, p.Prime → p ∣ M → 29 ≤ p) (hq : q.Prime)
    (hadm : (2 * q : ℚ) / (q + 1) < I M)
    {i₀ : ℕ} (hi₀ : i₀ < M.properDivisors.card)
    (hseed : Set.Icc ((enumOfFinset M.properDivisors) i₀)
        (asum (enumOfFinset M.properDivisors) (i₀ + 1)) ⊆
      Sumset ((Finset.range (i₀ + 1)).image (enumOfFinset M.properDivisors)))
    (hPsi : ∀ m : ℕ, i₀ < m → m < M.properDivisors.card →
      (enumOfFinset M.properDivisors) m + (enumOfFinset M.properDivisors) i₀ ≤
        Psi M ((enumOfFinset M.properDivisors) m) + 1)
    (hsize1 : (enumOfFinset M.properDivisors) i₀ ≤ dnat M * q)
    (hsize2 : (enumOfFinset M.properDivisors) i₀ ≤ cap M - dnat M * q) :
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q :=
  centre_enum_of_seed_and_growth M q hM1 hM hd hmin hq hadm hi₀ hseed
    (growth_of_Psi (enumOfFinset_strictMono _) (range_image_enumOfFinset _) hPsi)
    hsize1 hsize2

/-- Conditional `centre_hypothesis` from B′: seed interval + base growth at
`m = i₀ + 1` (in `Ψ`-form) + late doubling from `i₀ + 1` on + size bounds. -/
theorem centre_enum_of_seed_base_doubling (M q : ℕ) (hM1 : 1 < M) (hM : Odd M)
    (hd : 0 < deficiency M) (hmin : ∀ p, p.Prime → p ∣ M → 29 ≤ p) (hq : q.Prime)
    (hadm : (2 * q : ℚ) / (q + 1) < I M)
    {i₀ : ℕ} (hi₁ : i₀ + 1 < M.properDivisors.card)
    (hseed : Set.Icc ((enumOfFinset M.properDivisors) i₀)
        (asum (enumOfFinset M.properDivisors) (i₀ + 1)) ⊆
      Sumset ((Finset.range (i₀ + 1)).image (enumOfFinset M.properDivisors)))
    (hbasePsi : (enumOfFinset M.properDivisors) (i₀ + 1) +
        (enumOfFinset M.properDivisors) i₀ ≤
        Psi M ((enumOfFinset M.properDivisors) (i₀ + 1)) + 1)
    (hdouble : LateDoubling (enumOfFinset M.properDivisors) M.properDivisors.card (i₀ + 1))
    (hsize1 : (enumOfFinset M.properDivisors) i₀ ≤ dnat M * q)
    (hsize2 : (enumOfFinset M.properDivisors) i₀ ≤ cap M - dnat M * q) :
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q := by
  have hbase : (enumOfFinset M.properDivisors) (i₀ + 1) +
        (enumOfFinset M.properDivisors) i₀ ≤
        asum (enumOfFinset M.properDivisors) (i₀ + 1) + 1 := by
    rw [asum_eq_Psi (enumOfFinset_strictMono _) hi₁ (range_image_enumOfFinset _)]
    exact hbasePsi
  exact centre_enum_of_seed_and_growth M q hM1 hM hd hmin hq hadm (by omega) hseed
    (growth_of_lateDoubling hbase hdouble) hsize1 hsize2

end Erdos470
