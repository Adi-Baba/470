import Erdos470.ThmR
import Erdos470.AssemblyT2
import Erdos470.T4
import Erdos470.RmaxLift
import Mathlib.Tactic

/-! Wave8-07 (W8-G) Lean component.
Task A constants: q-bounds from I_hi(beta_a/beta_b), Delta-split at thr 53/51,
discreteness numerics, mu_q numeric bounds, Padé endpoints for the y3=1
(phi/h) branches at mu0=41/20 resp. 12/5.
Task B: Assembly-N conditional theorem (ThmR for N=Mq + boundary leaf) and
SeedN-from-SeedM via mixed sums (T4 mixed_sumset mechanism, batch
B_N = B_M ∪ q*B_M). All proved, no sorry. -/

namespace Erdos470

open Finset

/-! ## Task A: q bounds -/

theorem w807_Ihi_a : (4 / 3 : ℚ) * (7 / 6) * (11 / 10) * (13 / 12) * (17 / 16)
    = 17017 / 8640 := by norm_num

theorem w807_Ihi_b : (3 / 2 : ℚ) * (11 / 10) * (17 / 16) * (19 / 18) * (23 / 22)
    = 7429 / 3840 := by norm_num

/-- If `2q/(q+1) < I_hi(beta_a)=17017/8640` then `q ≤ 64`
(hence prime `q ≤ 61`; `q≥65 ⟹ 2q/(q+1) ≥ 65/33 > 17017/8640`). -/
theorem w807_q_le_64 {q : ℕ} (h : (2 * q : ℚ) / (q + 1) < 17017 / 8640) : q ≤ 64 := by
  by_contra hq
  push_neg at hq
  have h65 : (65 : ℚ) ≤ q := by exact_mod_cast hq
  have hmono : (65 / 33 : ℚ) ≤ (2 * q : ℚ) / (q + 1) := by
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < q + 1)]
    nlinarith [h65]
  have hlt : (65 / 33 : ℚ) < 17017 / 8640 := lt_of_le_of_lt hmono h
  norm_num at hlt

/-- If `2q/(q+1) < I_hi(beta_b)=7429/3840` then `q ≤ 29`
(`q≥30 ⟹ 2q/(q+1) ≥ 60/31 > 7429/3840`). -/
theorem w807_q_le_29 {q : ℕ} (h : (2 * q : ℚ) / (q + 1) < 7429 / 3840) : q ≤ 29 := by
  by_contra hq
  push_neg at hq
  have h30 : (30 : ℚ) ≤ q := by exact_mod_cast hq
  have hmono : (60 / 31 : ℚ) ≤ (2 * q : ℚ) / (q + 1) := by
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < q + 1)]
    nlinarith [h30]
  have hlt : (60 / 31 : ℚ) < 7429 / 3840 := lt_of_le_of_lt hmono h
  norm_num at hlt

/-! ## Task A: Delta-split and discreteness numerics (mu0 = 41/20) -/

/-- thr=53 (Fit27a): `Δ/40 − (53+41/20) ≥ 0` iff `Δ ≥ 2202`. -/
theorem w807_delta_split_a {D : ℚ} (hD : 2202 ≤ D) :
    (0 : ℚ) ≤ D / 40 - (53 + 41 / 20) := by linarith

/-- thr=51 (Fit26b): `Δ/40 − (51+41/20) ≥ 0` iff `Δ ≥ 2122`. -/
theorem w807_delta_split_b {D : ℚ} (hD : 2122 ≤ D) :
    (0 : ℚ) ≤ D / 40 - (51 + 41 / 20) := by linarith

/-- Discreteness, branch A/B residual at `D>10^8` (thr 53): `2253² < (41/20)·10^8·(2/3)`. -/
theorem w807_disc_a : (2253 : ℚ) ^ 2 < (41 / 20) * 10 ^ 8 * (2 / 3) := by norm_num

/-- Discreteness, thr 51. -/
theorem w807_disc_b : (2171 : ℚ) ^ 2 < (41 / 20) * 10 ^ 8 * (2 / 3) := by norm_num

/-- mu_q numeric bounds: `q²/bound ≥ 41/20` for the divisor bounds in the
q-step lemma (beta_a q=19,23,29,31; beta_b q=29 bound 410; crude q≥37: q/17). -/
theorem w807_mu_q19 : (41 / 20 : ℚ) ≤ 361 / 176 := by norm_num
theorem w807_mu_q23 : (41 / 20 : ℚ) ≤ 529 / 258 := by norm_num
theorem w807_mu_q29 : (41 / 20 : ℚ) ≤ 841 / 410 := by norm_num
theorem w807_mu_q31 : (41 / 20 : ℚ) ≤ 961 / 468 := by norm_num
theorem w807_mu_q37 : (41 / 20 : ℚ) ≤ 37 / 17 := by norm_num

/-- Small-case q-step (beta_b, `I<57/50`, pair {19,23} worst):
`841·(1370/190969) ≥ 12/5`. -/
theorem w807_mu_q_small_b : (12 / 5 : ℚ) ≤ 841 * (1370 / 190969) := by norm_num

/-! ## Task A: phi/h Padé endpoints for the y3=1 branches -/

/-- Branch B phi branch at `t=57/50`, baseline `mu0=41/20`:
`4t−5−(41/20)/3+(41/20)·ln(2/t) > 0` via the integrated Padé bound
(`w508_padeLB_le_log_rat`, `ln(100/57) ≥ padeLB`). -/
theorem w807_phi57_mu0_pos :
    (0 : ℝ) < 4 * (57 / 50 : ℝ) - 5 - (41 / 20) / 3
      + (41 / 20) * Real.log (2 / (57 / 50 : ℝ)) := by
  have h := w508_padeLB_le_log_rat (t := 100 / 57) (by norm_num)
  have harg : (((100 / 57 : ℚ)) : ℝ) = (100 / 57 : ℝ) := by norm_num
  rw [harg] at h
  have hlog : Real.log (2 / (57 / 50 : ℝ)) = Real.log (100 / 57 : ℝ) := by norm_num
  have hr : (0 : ℚ) < 4 * (57 / 50) - 5 - (41 / 20) / 3
      + (41 / 20) * (w508PadeLB (100 / 57)) := by norm_num [w508PadeLB]
  have hrR : (0 : ℝ) < ((4 * (57 / 50) - 5 - (41 / 20) / 3
      + (41 / 20) * (w508PadeLB (100 / 57)) : ℚ) : ℝ) := by
    exact_mod_cast hr
  push_cast at hrR
  rw [hlog]
  linarith [h, hrR]

/-- Branch B h branch at `t=Imin=210693/190969`, baseline `12/5`:
this is exactly the integrated `w508_hImin_pos` (bracket
`4t−29/5+(12/5)ln(2/t)`, and `−5−(12/5)/3 = −29/5`). -/
theorem w807_hImin_pos :
    (0 : ℝ) < 4 * (w508Imin : ℝ) - 5 - (12 / 5) / 3
      + (12 / 5) * Real.log (2 / (w508Imin : ℝ)) := by
  have h := w508_hImin_pos
  linarith [h]

/-! ## Task B: Assembly-N -/

/-- `E ∈ Σ(N.properDivisors)` with `E + 2N = σ(N)` gives `Pseudoperfect N`
(complement: `cap N − E = N`). -/
theorem w807_pseudoperfect_of_excess_mem {N E : ℕ}
    (hE : E ∈ Sumset N.properDivisors) (hsum : E + 2 * N = sigma N) :
    Pseudoperfect N := by
  have hc := Sumset.compl hE
  rw [sum_properDivisors] at hc
  have hcapE : cap N - E = N := by
    unfold cap
    omega
  rw [hcapE] at hc
  obtain ⟨S, hSsub, hSsum⟩ := hc
  refine ⟨S, ?_, ?_⟩
  · intro d hd
    exact Nat.mem_properDivisors.mp (hSsub hd)
  · have hsumid : S.sum id = ∑ s ∈ S, s :=
      Finset.sum_congr rfl (fun x _ => rfl)
    rw [hsumid]
    exact hSsum

/-- **Assembly-N (T2b corrected target, wave5_07 §5).** Regime-I pair
`N=Mq` (`pmin ≤ 23 < pmax` allowed; no `pmax≤23`, no `K=24` band used):
batch `B ⊆ N.properDivisors` with seed `[A,(∑B)−A] ⊆ Σ(B)`, `2A ≤ ∑B`,
Ψ\*-growth for `N` at every non-batch proper divisor, `A ≤ N`,
`2N ≤ σ(N)` (i.e. `I(N) ≥ 2`, from admissibility `I(M)>2q/(q+1)`), and the
boundary leaf `E(N)<A ⟹ E(N)∈Σ(N)`, give `Pseudoperfect (Mq)`.
The `E≥A` case is `pseudoperfect_of_band` at `K=A` (`A≤E ⟺ A+2N≤σ`);
the `E<A` case is `w807_pseudoperfect_of_excess_mem` on the boundary
hypothesis. Proved modulo the three named inputs (seed/growth/boundary)
for `N` itself — this is the exact T2b reduction (wave5_07 §5:
Assembly-N = Theorem R for `N` + boundary leaf). -/
theorem w807_assemblyN_of_seed_growth_boundary {M q A : ℕ} {B : Finset ℕ}
    (_hq : q.Prime) (_hqM : ¬ q ∣ M) (_hM : 0 < M)
    (hB : B ⊆ (M * q).properDivisors)
    (hseed : Set.Icc A ((∑ s ∈ B, s) - A) ⊆ Sumset B)
    (hA2 : 2 * A ≤ ∑ s ∈ B, s)
    (hgrowth : ∀ D ∈ (M * q).properDivisors \ B,
      D + 2 * A ≤ PsiStar (M * q) B D + 1)
    (hAN : A ≤ M * q)
    (hσ : 2 * (M * q) ≤ sigma (M * q))
    (hBoundary : sigma (M * q) - 2 * (M * q) < A →
      (sigma (M * q) - 2 * (M * q)) ∈ Sumset (M * q).properDivisors) :
    Pseudoperfect (M * q) := by
  have hband := interval_of_batch_and_growth hB hseed hA2 hgrowth
  by_cases hEA : sigma (M * q) - 2 * (M * q) < A
  · exact w807_pseudoperfect_of_excess_mem (hBoundary hEA) (by omega)
  · exact pseudoperfect_of_band hband hAN hσ (by omega)

/-- Interval arithmetic for mixed sums: if `q ≤ W−2A+1` (intervals overlap),
every `x ∈ [(q+1)A, (q+1)(W−A)]` is `s1+q·s2` with `s1,s2 ∈ [A,W−A]`. -/
theorem w807_mixed_interval {q A W x : ℕ} (hq : 0 < q) (h2A : 2 * A ≤ W)
    (hlen : q ≤ W - 2 * A + 1)
    (hx : x ∈ Set.Icc ((q + 1) * A) ((q + 1) * (W - A))) :
    ∃ s1 ∈ Set.Icc A (W - A), ∃ s2 ∈ Set.Icc A (W - A), s1 + q * s2 = x := by
  obtain ⟨hx1, hx2⟩ := hx
  set L := W - 2 * A with hL
  have hW : W - A = A + L := by omega
  have htop : (q + 1) * (W - A) = (q + 1) * A + (q + 1) * L := by
    rw [hW]; ring
  set y := x - (q + 1) * A with hy
  have hyx : x = (q + 1) * A + y := by omega
  have hy_le : y ≤ (q + 1) * L := by omega
  have hqL : (q + 1) * L = q * L + L := by ring
  set k := min (y / q) L with hk
  set r := y - q * k with hr
  have hdm := Nat.mod_add_div y q
  have hkL : k ≤ L := by
    rw [hk]; exact min_le_right _ _
  have hk_le_y : q * k ≤ y := by
    calc q * k ≤ q * (y / q) := Nat.mul_le_mul_left q (min_le_left _ _)
    _ ≤ y := by omega
  have hr_le : r ≤ L := by
    rcases le_total (y / q) L with hle | hle
    · have hk_eq : k = y / q := min_eq_left hle
      have hr_eq : r = y % q := by
        rw [hr, hk_eq]; omega
      rw [hr_eq]
      have hmod : y % q < q := Nat.mod_lt y hq
      omega
    · have hk_eq : k = L := min_eq_right hle
      have hr_eq : r = y - q * L := by rw [hr, hk_eq]
      rw [hr_eq]
      omega
  refine ⟨A + r, ⟨Nat.le_add_right A r, by rw [hW]; exact Nat.add_le_add_left hr_le A⟩,
    A + k, ⟨Nat.le_add_right A k, by rw [hW]; exact Nat.add_le_add_left hkL A⟩, ?_⟩
  have hprod : (q + 1) * A = A + q * A := by ring
  have hprod2 : q * (A + k) = q * A + q * k := by ring
  omega

/-- **SeedN from SeedM.** Batch `B_M` for `M` with seed `[A,W−A]⊆Σ(B_M)`
(`W=∑B_M`) and overlap `q ≤ W−2A+1` gives, for the batch
`B_N = B_M ∪ q·B_M ⊆ (Mq).properDivisors`, the seed
`[(q+1)A, (∑B_N)−(q+1)A] ⊆ Σ(B_N)` with `∑B_N=(q+1)W`, `2(q+1)A≤∑B_N`.
(Subset sums of `B_N` are exactly mixed sums `s1+q·s2`, `s1,s2∈Σ(B_M)`.) -/
theorem w807_seedN_of_seedM {M q A : ℕ} {BM : Finset ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (_hM : 0 < M)
    (hBM : BM ⊆ M.properDivisors)
    (hseed : Set.Icc A ((∑ s ∈ BM, s) - A) ⊆ Sumset BM)
    (hA2 : 2 * A ≤ ∑ s ∈ BM, s)
    (hlen : q ≤ (∑ s ∈ BM, s) - 2 * A + 1) :
    ∃ A' : ℕ, ∃ B : Finset ℕ, B = BM ∪ BM.image (q * ·) ∧
      B ⊆ (M * q).properDivisors ∧
      (∑ s ∈ B, s) = (q + 1) * (∑ s ∈ BM, s) ∧
      Set.Icc A' ((∑ s ∈ B, s) - A') ⊆ Sumset B ∧
      2 * A' ≤ ∑ s ∈ B, s ∧ A' = (q + 1) * A := by
  set W := ∑ s ∈ BM, s with hW
  set B := BM ∪ BM.image (q * ·) with hBdef
  have hqpos : 0 < q := hq.pos
  have hdisj : Disjoint BM (BM.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨t, _ht, rfl⟩ := hx2
    have hxM : q * t ∣ M := (Nat.mem_properDivisors.mp (hBM hx1)).1
    exact hqM (dvd_trans (Nat.dvd_mul_right q t) hxM)
  have hsumB : (∑ s ∈ B, s) = (q + 1) * W := by
    rw [hBdef, Finset.sum_union hdisj]
    rw [Finset.sum_image (fun x _ y _ hxy => Nat.mul_left_cancel hqpos hxy)]
    rw [← Finset.mul_sum]
    ring
  have hBsub : B ⊆ (M * q).properDivisors := by
    rw [hBdef]
    apply Finset.union_subset
    · exact fun x hx => properDivisors_subset_mul hqpos (hBM hx)
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have htM := Nat.mem_properDivisors.mp (hBM ht)
      rw [Nat.mem_properDivisors]
      constructor
      · have h1 : q * t ∣ q * M := Nat.mul_dvd_mul_left q htM.1
        rwa [Nat.mul_comm q M] at h1
      · have h2 : q * t < q * M := (Nat.mul_lt_mul_left hqpos).mpr htM.2
        rwa [Nat.mul_comm q M] at h2
  refine ⟨(q + 1) * A, B, rfl, hBsub, hsumB, ?_, ?_, rfl⟩
  · -- seed interval for B_N
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have htop : (∑ s ∈ B, s) - (q + 1) * A = (q + 1) * (W - A) := by
      rw [hsumB, Nat.mul_sub]
    rw [htop] at hx2
    obtain ⟨s1, hs1, s2, hs2, hsx⟩ :=
      w807_mixed_interval hqpos hA2 hlen ⟨hx1, hx2⟩
    obtain ⟨T1, hT1, hsum1⟩ := hseed hs1
    obtain ⟨T2, hT2, hsum2⟩ := hseed hs2
    refine ⟨T1 ∪ T2.image (q * ·), ?_, ?_⟩
    · apply Finset.union_subset
      · exact fun z hz => Finset.mem_union_left _ (hT1 hz)
      · intro z hz
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        show q * t ∈ BM ∪ BM.image (q * ·)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, hT2 ht, rfl⟩)
    · have hdisjT : Disjoint T1 (T2.image (q * ·)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [Finset.mem_image] at hz2
        obtain ⟨t, _ht, rfl⟩ := hz2
        have hzM : q * t ∣ M :=
          (Nat.mem_properDivisors.mp (hBM (hT1 hz1))).1
        exact hqM (dvd_trans (Nat.dvd_mul_right q t) hzM)
      have hqsum : (∑ x ∈ T2, q * x) = q * s2 := by
        rw [← Finset.mul_sum, hsum2]
      rw [Finset.sum_union hdisjT,
        Finset.sum_image (fun x _ y _ hxy => Nat.mul_left_cancel hqpos hxy),
        hsum1, hqsum]
      exact hsx
  · rw [hsumB]
    have h1 : q * (2 * A) ≤ q * W := Nat.mul_le_mul_left q hA2
    have e1 : 2 * ((q + 1) * A) = q * (2 * A) + 2 * A := by ring
    have e2 : (q + 1) * W = q * W + W := by ring
    omega

/-- **Assembly-N via SeedM.** Combining `w807_seedN_of_seedM` with
`w807_assemblyN_of_seed_growth_boundary`: seed for `N` is discharged from
seed for `M` + overlap; remaining named inputs are Ψ\*-growth for `N`
at the explicit batch `B_N=B_M∪q·B_M` and the boundary leaf at
`A_N=(q+1)A`. -/
theorem w807_assemblyN_of_seedM_growth_boundary {M q A : ℕ} {BM : Finset ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : 0 < M)
    (hBM : BM ⊆ M.properDivisors)
    (hseedM : Set.Icc A ((∑ s ∈ BM, s) - A) ⊆ Sumset BM)
    (hA2M : 2 * A ≤ ∑ s ∈ BM, s)
    (hlen : q ≤ (∑ s ∈ BM, s) - 2 * A + 1)
    (hgrowth : ∀ D ∈ (M * q).properDivisors \ (BM ∪ BM.image (q * ·)),
      D + 2 * ((q + 1) * A) ≤ PsiStar (M * q) (BM ∪ BM.image (q * ·)) D + 1)
    (hAN : (q + 1) * A ≤ M * q)
    (hσ : 2 * (M * q) ≤ sigma (M * q))
    (hBoundary : sigma (M * q) - 2 * (M * q) < (q + 1) * A →
      (sigma (M * q) - 2 * (M * q)) ∈ Sumset (M * q).properDivisors) :
    Pseudoperfect (M * q) := by
  obtain ⟨A', B, hBeq, hBsub, _hsum, hseedN, hA2N, rfl⟩ :=
    w807_seedN_of_seedM hq hqM hM hBM hseedM hA2M hlen
  subst hBeq
  exact w807_assemblyN_of_seed_growth_boundary hq hqM hM hBsub hseedN hA2N
    hgrowth hAN hσ hBoundary

end Erdos470
