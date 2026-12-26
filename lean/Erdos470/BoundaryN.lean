import Erdos470.GrowthN
import Mathlib.Tactic

/-!
Wave12-05 (W12-E): BoundaryN PB-small cases (T2b leaf), discharging the
hypotheses of `w904_boundaryN_of_centre_and_pres` (Erdos470/GrowthN.lean)
one by one.

Exact w904 hypotheses (grep-verified, GrowthN.lean:251-262):
* `hPB1`: `E < A → E ∈ Σ(Prop M)`
* `hPB2`: `cap M − E < A → E ≤ cap M → cap M − E ∈ Σ(Prop M)`
* `hPB3small`: `cap M < E → E − q < A → E − q ∈ Σ(Prop M)`
* `hPBexcl`: `cap M < E → q ≤ E`
* `hPBw`: `q + cap M − E < A → E ≤ cap M + q → q + cap M − E ∈ Σ(Prop M)`
* `hPBmixed`: `cap M + q < E → ∃ s1 ∈ Σ(Prop M), ∃ s2 ∈ Σ(Prop M), s1 + q*s2 = E`

Proved here:
* `w12_cap_add_dnat`, `w12_E_add`: `cap M + dnat M = M` and
  `E(N) + dnat M * (q+1) = 2M` for deficient `M` (from `excess_decomp`).
* `w12_PBexcl`: `hPBexcl` discharged unconditionally (modulo deficiency +
  `2N ≤ σ(N)`): `cap M < E → q ≤ E`. Proof: the contrary gives
  `d*q < M` and `M < d+q`, hence `d*q < d+q`, i.e. `(d-1)(q-1) < 1`,
  forcing `d = 1`, then `q < M < q+1`, contradiction.
* `w12_overlap_cap_of_seed`: SeedM overlap `q ≤ ∑BM − 2A + 1` implies the
  cap-scale overlap `q ≤ cap M − 2A + 1` (since `∑BM ≤ cap M`).
* `w12_PBmixed_of_centre`: `hPBmixed` discharged from centre-M via
  `w807_mixed_interval` at `W = cap M`, modulo the two named size inputs
  `(q+1)*A ≤ cap M + q` (mixed case is above the mixed interval bottom)
  and the boundary bound `E < (q+1)*A` (which gives the interval top,
  since `A ≤ cap M − A`).
* `w12_small_fringe_filter` (+ filter-equality corollary): membership of a
  small value `v` in `Σ(Prop M)` depends only on the divisors `≤ v`.
* `w12_PB2_iff`, `w12_PBw_iff`: `hPB2` is equivalent to the membership of
  `E` itself (complement in `M`), and `hPBw` (given `q ≤ E`, which is
  `w12_PBexcl` in its range) is equivalent to `E − q ∈ Σ(Prop M)`.
* `w12_PB1_of_A24` (generic `A = 24`: vacuous given `24 ≤ E`, the parity
  lower bound of Assembly.lean), `w12_PB1_beta_a` (`A = 27`: `E ∈ {24,25}`
  via `24 = 11+13`, `25 = 1+3+21`, modulo excluding `E = 26`, the unique
  missing value of the βa S0 table in `[24,88)`), `w12_PB1_beta_b`
  (`A = 26`: `E = 24 = 1+23`, modulo excluding `E = 25`, the unique
  missing value of the βb S0 table in `[24,88)`).

Remaining named residual (exactly the four small-value hypotheses
`hPB1/hPB2/hPB3small/hPBw` of w904, with `hPB1` discharged per family
above modulo the missing-value exclusions `E ≠ 26` (βa) / `E ≠ 25` (βb);
for `hPB2/hPB3small/hPBw` the values are `< A` without a `24 ≤` lower
bound, and representability is tabulated in wave12_05_boundaryN.md:
βa missing in `[0,27)` is `{2,5,6,9,26}`, βb missing is
`{2,5,6,7,8,16,25}`, generic-maximal missing is `{2}`).
-/

namespace Erdos470

open Finset

/-- `cap M + dnat M = M` for deficient `M`. -/
theorem w12_cap_add_dnat {M : ℕ} (hd : 0 < deficiency M) :
    cap M + dnat M = M := by
  have hdZ := dnat_cast M hd
  have hcapZ : (cap M : ℤ) = (sigma M : ℤ) - (M : ℤ) := by
    unfold cap
    rw [Nat.cast_sub (sigma_ge_self M)]
  have hdm : (deficiency M : ℤ) = (2 : ℤ) * M - (sigma M : ℤ) := by
    unfold deficiency
    ring
  have hZ : (cap M : ℤ) + (dnat M : ℤ) = (M : ℤ) := by
    rw [hdZ, hcapZ, hdm]
    ring
  exact_mod_cast hZ

/-- `E(M*q) + dnat M * (q+1) = 2M` (nat form of `excess_decomp`). -/
theorem w12_E_add {M q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hd : 0 < deficiency M) (hσ : 2 * (M * q) ≤ sigma (M * q)) :
    (sigma (M * q) - 2 * (M * q)) + dnat M * (q + 1) = 2 * M := by
  have hZ := (excess_decomp M q hq hqM).1
  have hdZ := dnat_cast M hd
  have hEZ : ((sigma (M * q) - 2 * (M * q) : ℕ) : ℤ)
      = (sigma (M * q) : ℤ) - 2 * ((M * q : ℕ) : ℤ) := by
    rw [Nat.cast_sub hσ]
    push_cast
    ring
  have hkey : ((sigma (M * q) - 2 * (M * q) : ℕ) : ℤ)
      + (dnat M : ℤ) * ((q : ℤ) + 1) = 2 * (M : ℤ) := by
    rw [hEZ, hdZ]
    push_cast at hZ ⊢
    linarith [hZ]
  exact_mod_cast hkey

/-- Pure-arithmetic core of `hPBexcl`: with `E + d*(q+1) = 2M`, `C + d = M`,
`1 ≤ d`, `2 ≤ q`, the case `C < E < q` is impossible. -/
theorem w12_PBexcl_core {M q d E C : ℕ} (hq2 : 2 ≤ q) (hd1 : 1 ≤ d)
    (hE : E + d * (q + 1) = 2 * M) (hC : C + d = M) :
    C < E → q ≤ E := by
  intro hCE
  by_contra hnot
  push_neg at hnot
  have hexp : d * (q + 1) = d * q + d := by ring
  have hdq : d * q < M := by omega
  have hMdq : M < d + q := by omega
  have hlt : d * q < d + q := lt_trans hdq hMdq
  by_cases hd1eq : d = 1
  · subst hd1eq
    simp only [one_mul] at hlt
    omega
  · have hd2 : 2 ≤ d := by omega
    have hcast : (d : ℤ) * (q : ℤ) < (d : ℤ) + (q : ℤ) := by exact_mod_cast hlt
    have hd2z : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd2
    have hq2z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    have hprod : (1 : ℤ) ≤ ((d : ℤ) - 1) * ((q : ℤ) - 1) := by
      have h1 : (1 : ℤ) ≤ (d : ℤ) - 1 := by linarith
      have h2 : (1 : ℤ) ≤ (q : ℤ) - 1 := by linarith
      calc (1 : ℤ) = 1 * 1 := by ring
        _ ≤ ((d : ℤ) - 1) * ((q : ℤ) - 1) :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
    have hexpand : ((d : ℤ) - 1) * ((q : ℤ) - 1)
        = (d : ℤ) * (q : ℤ) - (d : ℤ) - (q : ℤ) + 1 := by ring
    linarith

/-- **`hPBexcl` discharged.** For deficient `M`, prime `q ∤ M`, and
`2*(M*q) ≤ σ(M*q)`: `cap M < E(M*q) → q ≤ E(M*q)` (wave9#04: `capM < E < q`
impossible for admissible pairs). -/
theorem w12_PBexcl {M q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hd : 0 < deficiency M) (hσ : 2 * (M * q) ≤ sigma (M * q)) :
    cap M < sigma (M * q) - 2 * (M * q) → q ≤ sigma (M * q) - 2 * (M * q) :=
  w12_PBexcl_core hq.two_le (by
    have := dnat_cast M hd
    omega) (w12_E_add hq hqM hd hσ) (w12_cap_add_dnat hd)

/-- Cap-scale overlap from SeedM overlap: `∑BM ≤ cap M` upgrades
`q ≤ ∑BM − 2A + 1` to `q ≤ cap M − 2A + 1`. -/
theorem w12_overlap_cap_of_seed {M q A : ℕ} {BM : Finset ℕ}
    (hBM : BM ⊆ M.properDivisors)
    (hlen : q ≤ (∑ s ∈ BM, s) - 2 * A + 1) :
    q ≤ cap M - 2 * A + 1 := by
  have hcapW := w904_sum_batch_le_cap hBM
  omega

/-- **`hPBmixed` discharged** (modulo the named size input
`(q+1)*A ≤ cap M + q` and the boundary bound `E < (q+1)*A`): the mixed
case `cap M + q < E` is covered by `w807_mixed_interval` at `W = cap M`
with both `s1, s2` in the centre interval `[A, cap M − A] ⊆ Σ(Prop M)`. -/
theorem w12_PBmixed_of_centre {M q E A : ℕ} (hq : q.Prime)
    (h2A : 2 * A ≤ cap M)
    (hcentre : Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors)
    (hover : q ≤ cap M - 2 * A + 1)
    (hsize : (q + 1) * A ≤ cap M + q)
    (hbnd : E < (q + 1) * A) :
    cap M + q < E → ∃ s1 ∈ Sumset M.properDivisors,
      ∃ s2 ∈ Sumset M.properDivisors, s1 + q * s2 = E := by
  intro hbig
  obtain ⟨s1, hs1, s2, hs2, heq⟩ := w807_mixed_interval hq.pos h2A hover
    (W := cap M) (x := E) ⟨by omega, by
      have hle : (q + 1) * A ≤ (q + 1) * (cap M - A) :=
        Nat.mul_le_mul_left (q + 1) (by omega)
      omega⟩
  exact ⟨s1, hcentre hs1, s2, hcentre hs2, heq⟩

/-- Membership of `v` in the subset sums of `S` depends only on the
elements `≤ v` (every summand of a representation of `v` is `≤ v`). -/
theorem w12_mem_sumset_iff_small {S : Finset ℕ} {v : ℕ} :
    v ∈ Sumset S ↔ v ∈ Sumset (S.filter (· ≤ v)) := by
  constructor
  · intro hv
    simp only [Sumset, Set.mem_setOf_eq] at hv ⊢
    obtain ⟨T, hT, hsum⟩ := hv
    refine ⟨T, ?_, hsum⟩
    intro t htT
    rw [Finset.mem_filter]
    refine ⟨hT htT, ?_⟩
    have hle : t ≤ ∑ x ∈ T, x :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i) htT
    omega
  · intro hv
    exact Sumset.mono (Finset.filter_subset (· ≤ v) S) hv

/-- Corollary: if `S` and `T` agree on elements `≤ v`, they represent `v`
equivalently. -/
theorem w12_mem_sumset_of_filter_eq {S T : Finset ℕ} {v : ℕ}
    (h : S.filter (· ≤ v) = T.filter (· ≤ v)) :
    v ∈ Sumset S ↔ v ∈ Sumset T := by
  calc v ∈ Sumset S ↔ v ∈ Sumset (S.filter (· ≤ v)) := w12_mem_sumset_iff_small
    _ ↔ v ∈ Sumset (T.filter (· ≤ v)) := by rw [h]
    _ ↔ v ∈ Sumset T := w12_mem_sumset_iff_small.symm

/-- **`hPB2` ⇔ `E ∈ Σ(Prop M)`** (same smallness side condition): complement
in `M` identifies the two. -/
theorem w12_PB2_iff {M E A : ℕ} :
    (cap M - E < A → E ≤ cap M → cap M - E ∈ Sumset M.properDivisors) ↔
    (cap M - E < A → E ≤ cap M → E ∈ Sumset M.properDivisors) := by
  constructor
  · intro h hlt hle
    have hv := h hlt hle
    have hiff := Sumset.compl_iff (S := M.properDivisors) (t := E)
      (by rw [sum_properDivisors]; exact hle)
    refine hiff.mpr ?_
    rw [sum_properDivisors]
    exact hv
  · intro h hlt hle
    have hv := h hlt hle
    have hiff := Sumset.compl_iff (S := M.properDivisors) (t := E)
      (by rw [sum_properDivisors]; exact hle)
    have hc := hiff.mp hv
    rw [sum_properDivisors] at hc
    exact hc

/-- **`hPBw` ⇔ `E − q ∈ Σ(Prop M)`** (given `q ≤ E`, supplied by
`w12_PBexcl` in the band `cap M < E ≤ cap M + q`): the `w` value is the
complement of `E − q` in `M`. -/
theorem w12_PBw_iff {M q E A : ℕ} (hqE : q ≤ E) :
    (q + cap M - E < A → E ≤ cap M + q → q + cap M - E ∈ Sumset M.properDivisors) ↔
    (q + cap M - E < A → E ≤ cap M + q → E - q ∈ Sumset M.properDivisors) := by
  constructor
  · intro h hlt hle
    have hw := h hlt hle
    have hs1le : E - q ≤ cap M := by omega
    have hiff := Sumset.compl_iff (S := M.properDivisors) (t := E - q)
      (by rw [sum_properDivisors]; exact hs1le)
    refine hiff.mpr ?_
    rw [sum_properDivisors]
    have hweq : cap M - (E - q) = q + cap M - E := by omega
    rw [hweq]
    exact hw
  · intro h hlt hle
    have hv := h hlt hle
    have hs1le : E - q ≤ cap M := by omega
    have hiff := Sumset.compl_iff (S := M.properDivisors) (t := E - q)
      (by rw [sum_properDivisors]; exact hs1le)
    have hc := hiff.mp hv
    rw [sum_properDivisors] at hc
    have hweq : cap M - (E - q) = q + cap M - E := by omega
    rw [hweq] at hc
    exact hc

/-- **`hPB1`, generic `A = 24`**: vacuous given the parity lower bound
`24 ≤ E` (Assembly.lean `even_excessInt`: `E ≤ 22` is the tiny leaf). -/
theorem w12_PB1_of_A24 {M E A : ℕ} (hA : A = 24) (hE24 : 24 ≤ E) :
    E < A → E ∈ Sumset M.properDivisors := by
  intro hlt
  omega

/-- **`hPB1`, βa (`A = 27`)**: if the proper divisors of `M` below `27` are
exactly the βa S0 list `[1,3,7,11,13,17,21]` (w702), then every
`24 ≤ E < 27` with `E ≠ 26` is in `Σ(Prop M)` (`24 = 11+13`, `25 = 1+3+21`).
`E = 26` is the unique βa missing value in `[24,88)` (w702_a_miss26 for S0;
wave12_05 tables), so excluding it is necessary and exactly stated. -/
theorem w12_PB1_beta_a {M E : ℕ}
    (hsmall : M.properDivisors.filter (· ≤ 26) = {1, 3, 7, 11, 13, 17, 21})
    (hE24 : 24 ≤ E) (hE27 : E < 27) (hE26 : E ≠ 26) :
    E ∈ Sumset M.properDivisors := by
  have key : ∀ t ∈ ({1, 3, 7, 11, 13, 17, 21} : Finset ℕ),
      t ∈ M.properDivisors := by
    intro t ht
    have htF : t ∈ M.properDivisors.filter (· ≤ 26) := by
      rw [hsmall]; exact ht
    exact (Finset.mem_filter.mp htF).1
  interval_cases E
  · simp only [Sumset, Set.mem_setOf_eq]
    refine ⟨{11, 13}, ?_, by decide⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact key 11 (by decide)
    · exact key 13 (by decide)
  · simp only [Sumset, Set.mem_setOf_eq]
    refine ⟨{1, 3, 21}, ?_, by decide⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact key 1 (by decide)
    · exact key 3 (by decide)
    · exact key 21 (by decide)
  · exact absurd rfl hE26

/-- **`hPB1`, βb (`A = 26`)**: if the proper divisors of `M` below `26` are
exactly the βb S0 list `[1,3,9,11,17,19,23]` (w702), then `E = 24 ∈ Σ(Prop M)`
(`24 = 1+23`). `E = 25` is the unique βb missing value in `[24,88)`
(w702_b_miss25), so the hypothesis `E < 26` with `24 ≤ E` forces `E = 24`
once `E ≠ 25` is excluded. -/
theorem w12_PB1_beta_b {M E : ℕ}
    (hsmall : M.properDivisors.filter (· ≤ 25) = {1, 3, 9, 11, 17, 19, 23})
    (hE24 : 24 ≤ E) (hE26 : E < 26) (hE25 : E ≠ 25) :
    E ∈ Sumset M.properDivisors := by
  have key : ∀ t ∈ ({1, 3, 9, 11, 17, 19, 23} : Finset ℕ),
      t ∈ M.properDivisors := by
    intro t ht
    have htF : t ∈ M.properDivisors.filter (· ≤ 25) := by
      rw [hsmall]; exact ht
    exact (Finset.mem_filter.mp htF).1
  interval_cases E
  · simp only [Sumset, Set.mem_setOf_eq]
    refine ⟨{1, 23}, ?_, by decide⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact key 1 (by decide)
    · exact key 23 (by decide)
  · exact absurd rfl hE25

/-- **BoundaryN with `hPBexcl` and `hPBmixed` discharged** (wave12_05):
`w904_boundaryN_of_centre_and_pres` with the arithmetic/mixed hypotheses
proved from the deficient `E`-formula, centre-M, cap-scale overlap
(`w12_overlap_cap_of_seed` from SeedM), the size input
`(q+1)*A ≤ cap M + q`, and the boundary bound `E < (q+1)*A`. The remaining
named residual is exactly the four small-value hypotheses
`hPB1/hPB2/hPB3small/hPBw` (see module doc: `hPB1` discharged per family
in `w12_PB1_of_A24/beta_a/beta_b`; `hPB2`/`hPBw` rephrased by
`w12_PB2_iff`/`w12_PBw_iff`). -/
theorem w12_boundaryN_PB {M q E A : ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hM1 : 1 < M)
    (hd : 0 < deficiency M) (hσ : 2 * (M * q) ≤ sigma (M * q))
    (hEform : E = sigma (M * q) - 2 * (M * q))
    (h2A : 2 * A ≤ cap M)
    (hcentre : Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors)
    (hover : q ≤ cap M - 2 * A + 1)
    (hsize : (q + 1) * A ≤ cap M + q)
    (hbnd : E < (q + 1) * A)
    (hPB1 : E < A → E ∈ Sumset M.properDivisors)
    (hPB2 : cap M - E < A → E ≤ cap M → cap M - E ∈ Sumset M.properDivisors)
    (hPB3small : cap M < E → E - q < A → E - q ∈ Sumset M.properDivisors)
    (hPBw : q + cap M - E < A → E ≤ cap M + q
      → q + cap M - E ∈ Sumset M.properDivisors) :
    E ∈ Sumset (M * q).properDivisors := by
  subst hEform
  have hPBexcl : cap M < sigma (M * q) - 2 * (M * q)
      → q ≤ sigma (M * q) - 2 * (M * q) :=
    w12_PBexcl hq hqM hd hσ
  have hPBmixed : cap M + q < sigma (M * q) - 2 * (M * q)
      → ∃ s1 ∈ Sumset M.properDivisors,
        ∃ s2 ∈ Sumset M.properDivisors,
        s1 + q * s2 = sigma (M * q) - 2 * (M * q) :=
    w12_PBmixed_of_centre hq h2A hcentre hover hsize hbnd
  exact w904_boundaryN_of_centre_and_pres hq hqM hM1 h2A hcentre
    hPB1 hPB2 hPB3small hPBexcl hPBw hPBmixed

end Erdos470
