import Erdos470.Base47Prime
import Erdos470.Rmid
import Erdos470.T4Tiny
import Mathlib.Tactic

namespace Erdos470

open Finset

/-- Ceiling division for `D = q·d'`: `(q·d'−1)/q+1 = d'` for `d' ≥ 1`. -/
theorem w904_ceilDiv_mul {q d' : ℕ} (hq : 0 < q) (hd' : 1 ≤ d') :
    (q * d' - 1) / q + 1 = d' := by
  obtain ⟨k, rfl⟩ : ∃ k, d' = k + 1 := ⟨d' - 1, by omega⟩
  have h1 : q * (k + 1) - 1 = (q - 1) + q * k := by
    rw [Nat.mul_succ]; omega
  rw [h1, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : q - 1 < q)]
  simp

/-- `((D−1)/q+1 ≤ s) ↔ D ≤ q·s` for `D ≥ 1`, `q > 0`. -/
theorem w904_ceilDiv_le_iff {q D s : ℕ} (hq : 0 < q) (hD : 1 ≤ D) :
    ((D - 1) / q + 1 ≤ s) ↔ D ≤ q * s := by
  constructor
  · intro h
    have h2 : (D - 1) / q < s := by omega
    have h3 : D - 1 < s * q := (Nat.div_lt_iff_lt_mul hq).mp h2
    have h4 : D ≤ s * q := by omega
    rwa [Nat.mul_comm s q] at h4
  · intro h
    have h2 : D - 1 < q * s := by omega
    have h3 : (D - 1) / q < s := (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm s q]; omega)
    omega

/-- `Ψ_M` is monotone in the cutoff. -/
theorem w904_Psi_mono {M a b : ℕ} (h : a ≤ b) : Psi M a ≤ Psi M b := by
  unfold Psi
  apply Finset.sum_le_sum
  intro d _
  by_cases hd : d < a
  · have : d < b := lt_of_lt_of_le hd h
    simp [hd, this]
  · simp [hd]

/-- `Psi M M = cap M`. -/
theorem w904_Psi_self (M : ℕ) : Psi M M = cap M := by
  unfold Psi cap
  exact sum_div_lt_eq M

theorem w904_sum_batch_le_cap {M : ℕ} {BM : Finset ℕ} (hBM : BM ⊆ M.properDivisors) :
    (∑ s ∈ BM, s) ≤ cap M := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg hBM (fun x _ _ => Nat.zero_le x)
  rwa [sum_properDivisors] at h

/-- **Batch sum below `PsiStar` at every cutoff** (extends ThmR's `D < M` bound). -/
theorem w904_sum_batch_le_psiStar_all {M D : ℕ} {BM : Finset ℕ}
    (hBM : BM ⊆ M.properDivisors) : (∑ s ∈ BM, s) ≤ PsiStar M BM D := by
  by_cases hD : D < M
  · exact sum_batch_le_psiStar hBM hD
  · have hle : Psi M M ≤ Psi M D := w904_Psi_mono (by omega)
    rw [w904_Psi_self] at hle
    have hcap := w904_sum_batch_le_cap hBM
    unfold PsiStar
    omega

/-- `PsiStar M BM M = cap M` for `BM ⊆ properDivisors M`. -/
theorem w904_psiStar_self {M : ℕ} {BM : Finset ℕ} (hBM : BM ⊆ M.properDivisors) :
    PsiStar M BM M = cap M := by
  unfold PsiStar
  have hempty : BM.filter (M ≤ ·) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro s hs
    have hs1 := (Finset.mem_filter.mp hs).1
    have hs2 := (Nat.mem_properDivisors.mp (hBM hs1)).2
    have hs3 := (Finset.mem_filter.mp hs).2
    omega
  rw [hempty, Finset.sum_empty, add_zero, w904_Psi_self]

/-- **Exact `PsiStar` decomposition for `N = M·q`** (prime `q ∤ M`, batch
`B_N = B_M ∪ q·B_M`):
`Ψ*_{N}(D) = Ψ*_M(D) + q·Ψ*_M(⌈D/q⌉)`, where `⌈D/q⌉ = (D−1)/q+1` for `D ≥ 1`. -/
theorem w904_psiStar_mul_prime_decomp {M q D : ℕ} {BM : Finset ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : 0 < M) (hBM : BM ⊆ M.properDivisors)
    (hD : 1 ≤ D) :
    PsiStar (M * q) (BM ∪ BM.image (q * ·)) D
      = PsiStar M BM D + q * PsiStar M BM ((D - 1) / q + 1) := by
  have hqpos : 0 < q := hq.pos
  have hdisj : Disjoint BM (BM.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨t, _ht, rfl⟩ := hx2
    have hxM : q * t ∣ M := (Nat.mem_properDivisors.mp (hBM hx1)).1
    exact hqM (dvd_trans (Nat.dvd_mul_right q t) hxM)
  -- tail of B_N splits
  have htailBN : (∑ s ∈ (BM ∪ BM.image (q * ·)).filter (D ≤ ·), s)
      = (∑ s ∈ BM.filter (D ≤ ·), s)
        + q * (∑ s ∈ BM.filter (((D - 1) / q + 1) ≤ ·), s) := by
    rw [Finset.filter_union]
    have hdisjf : Disjoint (BM.filter (D ≤ ·)) ((BM.image (q * ·)).filter (D ≤ ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).1
        (Finset.mem_filter.mp hx2).1
    rw [Finset.sum_union hdisjf]
    congr 1
    have himage : (BM.image (q * ·)).filter (D ≤ ·)
        = (BM.filter (((D - 1) / q + 1) ≤ ·)).image (q * ·) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hDs⟩
        exact ⟨t, ⟨ht, (w904_ceilDiv_le_iff hqpos hD).mpr hDs⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hts⟩, rfl⟩
        exact ⟨⟨t, ht, rfl⟩, (w904_ceilDiv_le_iff hqpos hD).mp hts⟩
    rw [himage, Finset.sum_image (fun x _ y _ hxy => Nat.mul_left_cancel hqpos hxy),
      ← Finset.mul_sum]
  -- Psi part via Rmid decomposition at e = D−1
  have hPsi : Psi (M * q) D = Psi M D + q * Psi M ((D - 1) / q + 1) := by
    have h := Psi_mul_prime_le hq hqM (ne_of_gt hM) (D - 1)
    rwa [Nat.sub_add_cancel hD] at h
  unfold PsiStar
  rw [htailBN, hPsi]
  ring

/-- **GrowthN from GrowthM (T2b leaf, batch `B_M ∪ q·B_M`, `A_N = (q+1)·A`).**
Given SeedM-side data `2A ≤ ∑B_M`, overlap in the form `q+2A ≤ (∑B_M)+1`
(equivalent to `q ≤ W−2A+1` under `2A ≤ W`), and `PsiStar`-growth for `M`
at threshold `A`, growth for `N=Mq` at threshold `(q+1)A` holds at every
non-batch proper divisor `D ≠ M`. The single remaining point `D = M` is
exactly the named top hypothesis `hTopM` at `t = ⌈M/q⌉ = (M−1)/q+1`:
`PsiStar_M(t)` must be large enough (see md: sufficient strong form
`PsiStar_M(t) ≥ t+2A−1`, the TopJ-at-arbitrary-cutoff form). -/
theorem w904_growthN_of_growthM {M q A : ℕ} {BM : Finset ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : 0 < M)
    (hBM : BM ⊆ M.properDivisors)
    (hA2 : 2 * A ≤ ∑ s ∈ BM, s)
    (hover : q + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hgrowthM : ∀ D ∈ M.properDivisors \ BM, D + 2 * A ≤ PsiStar M BM D + 1)
    (hTopM : M + 2 * ((q + 1) * A)
      ≤ cap M + q * PsiStar M BM ((M - 1) / q + 1) + 1) :
    ∀ D ∈ (M * q).properDivisors \ (BM ∪ BM.image (q * ·)),
      D + 2 * ((q + 1) * A)
        ≤ PsiStar (M * q) (BM ∪ BM.image (q * ·)) D + 1 := by
  intro D hDmem
  have hDprop : D ∈ (M * q).properDivisors := (Finset.mem_sdiff.mp hDmem).1
  have hDnot : D ∉ BM ∪ BM.image (q * ·) := (Finset.mem_sdiff.mp hDmem).2
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hDprop).1
  have hDlt : D < M * q := (Nat.mem_properDivisors.mp hDprop).2
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDdvd (Nat.mul_pos hM hq.pos)
  have hdecomp := w904_psiStar_mul_prime_decomp hq hqM hM hBM (D := D) hDpos
  rcases dvd_mul_prime_split hq hqM hDdvd with hDM | ⟨d', hd'M, rfl⟩
  · -- D ∣ M
    by_cases hDMlt : D < M
    · have hDnotBM : D ∉ BM := fun hB => hDnot (Finset.mem_union_left _ hB)
      have h1 := hgrowthM D (Finset.mem_sdiff.mpr
        ⟨Nat.mem_properDivisors.mpr ⟨hDM, hDMlt⟩, hDnotBM⟩)
      have hWle := w904_sum_batch_le_psiStar_all (BM := BM) hBM (D := (D - 1) / q + 1)
      have h2 : q * (2 * A) ≤ q * PsiStar M BM ((D - 1) / q + 1) :=
        Nat.mul_le_mul_left q (le_trans hA2 hWle)
      have e1 : q * (2 * A) = 2 * (q * A) := by ring
      have e2 : 2 * ((q + 1) * A) = 2 * A + 2 * (q * A) := by ring
      rw [hdecomp]
      omega
    · have hDeq : D = M := by
        have hle : D ≤ M := Nat.le_of_dvd hM hDM
        omega
      subst hDeq
      rw [hdecomp, w904_psiStar_self hBM]
      omega
  · -- D = q·d'
    have hd'pos : 1 ≤ d' := by
      rcases Nat.eq_zero_or_pos d' with h0 | h0
      · simp [h0] at hDpos
      · exact h0
    have hd'lt : d' < M := by
      have hlt : q * d' < q * M := by
        have := hDlt
        rwa [Nat.mul_comm M q] at this
      exact (Nat.mul_lt_mul_left hq.pos).mp hlt
    have hd'notBM : d' ∉ BM := by
      intro hB
      exact hDnot (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d', hB, rfl⟩))
    have h1 := hgrowthM d' (Finset.mem_sdiff.mpr
      ⟨Nat.mem_properDivisors.mpr ⟨hd'M, hd'lt⟩, hd'notBM⟩)
    have hWle := w904_sum_batch_le_psiStar_all (BM := BM) hBM (D := q * d')
    have h2 : q * (d' + 2 * A) ≤ q * (PsiStar M BM d' + 1) :=
      Nat.mul_le_mul_left q h1
    have e1 : q * (d' + 2 * A) = q * d' + 2 * (q * A) := by ring
    have e2 : q * (PsiStar M BM d' + 1) = q * PsiStar M BM d' + q := by ring
    have e3 : 2 * ((q + 1) * A) = 2 * A + 2 * (q * A) := by ring
    have hceil : ((q * d' - 1) / q + 1) = d' := w904_ceilDiv_mul hq.pos hd'pos
    rw [hdecomp, hceil]
    omega

/-- `q·⌈M/q⌉ ≥ M` for `M ≥ 1`. -/
theorem w904_q_mul_ceilDiv_ge {q M : ℕ} (hq : 0 < q) (hM : 1 ≤ M) :
    M ≤ q * ((M - 1) / q + 1) := by
  have hmod : (M - 1) % q < q := Nat.mod_lt _ hq
  have hdecomp := Nat.mod_add_div (M - 1) q
  have e1 : q * ((M - 1) / q + 1) = q * ((M - 1) / q) + q := by ring
  omega

/-- **Top hypothesis `hTopM` from the strong cutoff form.** If
`Ψ*_M(t) ≥ t+2A−1` (in `+1` form) at `t = ⌈M/q⌉` — the form delivered by
TopJ-type arguments at an arbitrary cutoff — then the exact `D = M` growth
inequality for `N` holds. Uses `cap M ≥ ∑B_M ≥ q+2A−1` (overlap) and
`q·t ≥ M`. -/
theorem w904_hTopM_of_ceil_growth {M q A : ℕ} {BM : Finset ℕ}
    (hq : q.Prime) (hM : 0 < M) (hBM : BM ⊆ M.properDivisors)
    (hover : q + 2 * A ≤ (∑ s ∈ BM, s) + 1)
    (hceil : ((M - 1) / q + 1) + 2 * A ≤ PsiStar M BM ((M - 1) / q + 1) + 1) :
    M + 2 * ((q + 1) * A)
      ≤ cap M + q * PsiStar M BM ((M - 1) / q + 1) + 1 := by
  have hcapW := w904_sum_batch_le_cap hBM
  have hqt : M ≤ q * ((M - 1) / q + 1) := w904_q_mul_ceilDiv_ge hq.pos hM
  have h2 : q * (((M - 1) / q + 1) + 2 * A)
      ≤ q * (PsiStar M BM ((M - 1) / q + 1) + 1) := Nat.mul_le_mul_left q hceil
  have e1 : q * (((M - 1) / q + 1) + 2 * A)
      = q * ((M - 1) / q + 1) + 2 * (q * A) := by ring
  have e2 : q * (PsiStar M BM ((M - 1) / q + 1) + 1)
      = q * PsiStar M BM ((M - 1) / q + 1) + q := by ring
  have e3 : 2 * ((q + 1) * A) = 2 * A + 2 * (q * A) := by ring
  omega

/-- `1 ∈ Σ(properDivisors M)` for `1 < M`. -/
theorem w904_one_mem_sumset_proper {M : ℕ} (hM : 1 < M) :
    (1 : ℕ) ∈ Sumset M.properDivisors := by
  simp only [Sumset, Set.mem_setOf_eq]
  refine ⟨{1}, ?_, by simp⟩
  intro x hx
  simp only [Finset.mem_singleton] at hx
  subst hx
  rw [Nat.mem_properDivisors]
  exact ⟨one_dvd _, hM⟩

/-- **BoundaryN reduction (exact).** For `E < A_N = (q+1)·A` (the bound is not
needed given the pres hypotheses below, which cover all ranges), `E ∈ Σ(Prop(Mq))`
follows from the centre interval for `M` plus the following specific-value
PRES hypotheses (all values `< A`, except the last mixed one):
* `hPB1`: if `E < A` then `E ∈ Σ(Prop M)`;
* `hPB2`: if `cap M − E < A` (and `E ≤ cap M`) then `cap M − E ∈ Σ(Prop M)`
  (upper-centre complement);
* `hPB3small`: if `cap M < E` and `E − q < A` then `E − q ∈ Σ(Prop M)`;
* `hPBexcl`: if `cap M < E` then `q ≤ E` (arithmetic, from the `E`-formula;
  see md §4 — `cap M < E < q` is impossible for admissible pairs);
* `hPBw`: if `w := q + cap M − E < A` (and `E ≤ cap M + q`) then `w ∈ Σ(Prop M)`
  (complement of `E − q` in `M`, the `s2 = 1` route in the band
  `cap M − A + q < E ≤ cap M + q`);
* `hPBmixed`: if `cap M + q < E` then `E = s1 + q·s2` with
  `s1, s2 ∈ Σ(Prop M)` (the residual mixed case, md §4). -/
theorem w904_boundaryN_of_centre_and_pres {M q E A : ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hM1 : 1 < M)
    (h2A : 2 * A ≤ cap M)
    (hcentre : Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors)
    (hPB1 : E < A → E ∈ Sumset M.properDivisors)
    (hPB2 : cap M - E < A → E ≤ cap M → cap M - E ∈ Sumset M.properDivisors)
    (hPB3small : cap M < E → E - q < A → E - q ∈ Sumset M.properDivisors)
    (hPBexcl : cap M < E → q ≤ E)
    (hPBw : q + cap M - E < A → E ≤ cap M + q
      → q + cap M - E ∈ Sumset M.properDivisors)
    (hPBmixed : cap M + q < E → ∃ s1 ∈ Sumset M.properDivisors,
      ∃ s2 ∈ Sumset M.properDivisors, s1 + q * s2 = E) :
    E ∈ Sumset (M * q).properDivisors := by
  have hqpos : 0 < q := hq.pos
  have hM0 : 0 < M := by omega
  have hmono : ∀ x ∈ Sumset M.properDivisors, x ∈ Sumset (M * q).properDivisors :=
    fun x hx => Sumset.mono (properDivisors_subset_mul hqpos) hx
  by_cases hsmall : E < A
  · exact hmono E (hPB1 hsmall)
  -- now A ≤ E
  by_cases hcent : E ≤ cap M - A
  · exact hmono E (hcentre ⟨by omega, hcent⟩)
  -- now cap M − A < E
  have hupper : cap M - A < E := by omega
  by_cases hbig : cap M + q < E
  · obtain ⟨s1, hs1, s2, hs2, heq⟩ := hPBmixed hbig
    have h := mixed_sumset hqpos hqM hM0 hs1 hs2
    rwa [heq] at h
  · -- E ≤ cap M + q
    have hEle : E ≤ cap M + q := by omega
    by_cases hcap : E ≤ cap M
    · -- complement in M
      have hv : cap M - E ∈ Sumset M.properDivisors :=
        hPB2 (by omega) hcap
      have hEM : E ∈ Sumset M.properDivisors := by
        have hiff := Sumset.compl_iff (S := M.properDivisors) (t := E)
          (by rw [sum_properDivisors]; exact hcap)
        exact hiff.mpr (by rw [sum_properDivisors]; exact hv)
      exact hmono E hEM
    · -- cap M < E ≤ cap M + q
      have hcaplt : cap M < E := by omega
      have hqE : q ≤ E := hPBexcl hcaplt
      have h1mem : (1 : ℕ) ∈ Sumset M.properDivisors := w904_one_mem_sumset_proper hM1
      by_cases hband : E ≤ cap M - A + q
      · -- s2 = 1, s1 = E − q in centre or small
        have hs1 : E - q ∈ Sumset M.properDivisors := by
          by_cases hs1small : E - q < A
          · exact hPB3small hcaplt hs1small
          · exact hcentre ⟨by omega, by omega⟩
        have h := mixed_sumset hqpos hqM hM0 hs1 h1mem
        have heq : (E - q) + q * 1 = E := by omega
        rwa [heq] at h
      · -- cap M − A + q < E ≤ cap M + q : s2 = 1 via complement w
        have hwA : q + cap M - E < A := by omega
        have hw : q + cap M - E ∈ Sumset M.properDivisors := hPBw hwA hEle
        have hs1le : E - q ≤ cap M := by omega
        have hs1 : E - q ∈ Sumset M.properDivisors := by
          have hiff := Sumset.compl_iff (S := M.properDivisors) (t := E - q)
            (by rw [sum_properDivisors]; exact hs1le)
          refine hiff.mpr ?_
          rw [sum_properDivisors]
          have hweq : cap M - (E - q) = q + cap M - E := by omega
          rw [hweq]
          exact hw
        have h := mixed_sumset hqpos hqM hM0 hs1 h1mem
        have heq : (E - q) + q * 1 = E := by omega
        rwa [heq] at h

/-- **Assembly-N (T2b) modulo GrowthM + ceil-growth at `t=⌈M/q⌉` + PRES-Boundary.**
Combines: SeedN from SeedM (`w807_seedN_of_seedM`, via
`w807_assemblyN_of_seedM_growth_boundary`), GrowthN from GrowthM
(`w904_growthN_of_growthM`, with `hTopM` from the ceil-growth hypothesis
`hceil` via `w904_hTopM_of_ceil_growth`), and BoundaryN from the centre
interval for `M` (from SeedM+GrowthM via `interval_of_batch_and_growth`)
plus the specific-value PRES hypotheses for `E0 = σ(Mq) − 2(Mq)`. -/
theorem w904_assemblyN_of_growthM_ceil_pres {M q A : ℕ} {BM : Finset ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : 0 < M) (hM1 : 1 < M)
    (hBM : BM ⊆ M.properDivisors)
    (hseedM : Set.Icc A ((∑ s ∈ BM, s) - A) ⊆ Sumset BM)
    (hA2M : 2 * A ≤ ∑ s ∈ BM, s)
    (hlen : q ≤ (∑ s ∈ BM, s) - 2 * A + 1)
    (hgrowthM : ∀ D ∈ M.properDivisors \ BM, D + 2 * A ≤ PsiStar M BM D + 1)
    (hceil : ((M - 1) / q + 1) + 2 * A ≤ PsiStar M BM ((M - 1) / q + 1) + 1)
    (hAN : (q + 1) * A ≤ M * q)
    (hσ : 2 * (M * q) ≤ sigma (M * q))
    (hPB1 : sigma (M * q) - 2 * (M * q) < A
      → sigma (M * q) - 2 * (M * q) ∈ Sumset M.properDivisors)
    (hPB2 : cap M - (sigma (M * q) - 2 * (M * q)) < A
      → sigma (M * q) - 2 * (M * q) ≤ cap M
      → cap M - (sigma (M * q) - 2 * (M * q)) ∈ Sumset M.properDivisors)
    (hPB3small : cap M < sigma (M * q) - 2 * (M * q)
      → (sigma (M * q) - 2 * (M * q)) - q < A
      → (sigma (M * q) - 2 * (M * q)) - q ∈ Sumset M.properDivisors)
    (hPBexcl : cap M < sigma (M * q) - 2 * (M * q) → q ≤ sigma (M * q) - 2 * (M * q))
    (hPBw : q + cap M - (sigma (M * q) - 2 * (M * q)) < A
      → sigma (M * q) - 2 * (M * q) ≤ cap M + q
      → q + cap M - (sigma (M * q) - 2 * (M * q)) ∈ Sumset M.properDivisors)
    (hPBmixed : cap M + q < sigma (M * q) - 2 * (M * q)
      → ∃ s1 ∈ Sumset M.properDivisors, ∃ s2 ∈ Sumset M.properDivisors,
        s1 + q * s2 = sigma (M * q) - 2 * (M * q)) :
    Pseudoperfect (M * q) := by
  have hover : q + 2 * A ≤ (∑ s ∈ BM, s) + 1 := by omega
  have hTopM := w904_hTopM_of_ceil_growth hq hM hBM hover hceil
  have hgrowthN := w904_growthN_of_growthM hq hqM hM hBM hA2M hover hgrowthM hTopM
  have hcentre : Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors :=
    interval_of_batch_and_growth hBM hseedM hA2M hgrowthM
  have h2A : 2 * A ≤ cap M := le_trans hA2M (w904_sum_batch_le_cap hBM)
  have hBoundary : sigma (M * q) - 2 * (M * q) < (q + 1) * A
      → (sigma (M * q) - 2 * (M * q)) ∈ Sumset (M * q).properDivisors := by
    intro _
    exact w904_boundaryN_of_centre_and_pres hq hqM hM1 h2A hcentre
      hPB1 hPB2 hPB3small hPBexcl hPBw hPBmixed
  exact w807_assemblyN_of_seedM_growth_boundary hq hqM hM hBM hseedM hA2M hlen
    hgrowthN hAN hσ hBoundary

end Erdos470
