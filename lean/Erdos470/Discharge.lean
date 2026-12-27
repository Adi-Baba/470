import Erdos470.Assembly
import Erdos470.AssemblyT2
import Erdos470.ThmR
import Erdos470.Lemma42
import Erdos470.RmaxLift
import Mathlib.Tactic.IntervalCases

/-!
# Wave-6 W6-E: discharge Assembly hypotheses from T2a components

Scratch, transplantable, ZERO gaps. Namespace `Erdos470`, all new names `w606*`.

Contents:
1. T2a named inputs (Base47, (Rmax71), (Rmid71 incl. e=M), (margin47)) in exact
   forms of wave5_07_assembly.md §4, M-branch / q-branch fit lemmas separately,
   sorted-prefix glue (`W0 + l₁.sum = Psi N d`) via `ThmR.toFinset_prefix_sort`,
   band via `AssemblyT2.coverage_list_of_prefix_fit`, pseudoperfect via
   `AssemblyT2.pseudoperfect_of_band`; hence `ExcessReprN (M*q)` in Assembly's
   `hRegimeI` conclusion shape, on the T2a scope (`pmax ≤ 23`).  Full
   `hRegimeI` discharge additionally takes the T2b leaf for `¬ pmax≤23`
   (wave5_07 §5: Base47/Fit71 false there; not closable from these inputs).
   NOTE: the pointwise glue below does not use `q > pmax` (cf. wave5_07 §4.3):
   the three fit inputs already encode the `q`-position; `pmax≤23` is the
   scope in which those inputs are expected to be provable.
2. `hcentre` adapter: Assembly's `hcentre` hypothesis is *verbatim*
   `Regime2.centre_hypothesis` (incl. `ht : 88 ≤ cap - dq`, `hE : dq ≤ cap`);
   proved as a pure identity adapter between the two ∀-forms (the open hole
   `Regime2.centre_hypothesis` itself is never applied).
3. Tiny skeleton `htiny_of_lemma42re_and_witnesses`: `lemma42_re` (q-prime
   replica of current `Lemma42.lean` form, taken as hypothesis), T8 witness
   classification (corrected five disjuncts, wave5_07 §6.2) as hypotheses,
   Assembly `six/eighteen_mem_sumset` lemmas for representability; square leaf
   T7 (`r=0`) and q=3 leaf T0a (plus T6/T0b/T0c) are named hypotheses, not proved.
-/

namespace Erdos470

open Finset

/-! ## 1. T2a inputs and branch fits -/

/-- T2a scope: every prime divisor of `M` is `≤ 23` (`pmax ≤ 23`). -/
def w606PmaxLE23 (M : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23

/-- Batch `S₀ = {d ∣ N : d ≤ 47, d < N}` (wave5_07 §4). -/
def w606B47 (N : ℕ) : Finset ℕ := N.properDivisors.filter (· ≤ 47)

/-- **(Base47)**: `[24, W₀-24] ⊆ Σ(S₀)` for `S₀` = divisors of `N=Mq` up to 47,
plus the size side-condition `24 ≤ W₀` (wave5_07 §4 proof: "N > 24 …
in general add hypothesis"; `24 ≤ W₀` is what turns the covered top
`W₀-24+l.sum` into `cap N - 24`). -/
def w606Base47 (M q : ℕ) : Prop :=
  Set.Icc 24 ((∑ d ∈ w606B47 (M * q), d) - 24) ⊆ Sumset (w606B47 (M * q)) ∧
    24 ≤ ∑ d ∈ w606B47 (M * q), d

/-- **(Rmax71)**: `∀ e ∣ M, 47 < e < q ⟹ slack_M(e) ≥ 71` (wave5_07 §4). -/
def w606Rmax71 (M q : ℕ) : Prop :=
  ∀ e : ℕ, e ∣ M → 47 < e → e < q → (71 : ℤ) ≤ slack M e

/-- **(Rmid71)**: `∀ e ∣ M, q ≤ e ≤ M ⟹ slack_M(e) + q·Ψ'_M(⌊e/q⌋) ≥ 71`
**⚠ AUDIT 2026-12-27: FALSE AS STATED: missing 47<e guard (cf. w606Rmax71; counterexample (135,7,9): 31<71). Restatement +47<e pending (audit S1 #5); Final chain unaffected (w8FitMain comp.2 has 47<e).**
(`e = M` included; wave5_07 §4). -/
def w606Rmid71 (M q : ℕ) : Prop :=
  ∀ e : ℕ, e ∣ M → q ≤ e → e ≤ M →
    (71 : ℤ) ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ)

/-- **(margin47)**: `∀ e ∣ M, e < M, qe > 47 ⟹ margin_{Mq}(qe) ≥ 47`, i.e.
`Psi (M*q) (q*e) - q*e ≥ 47` (wave5_07 §4). -/
def w606Margin47 (M q : ℕ) : Prop :=
  ∀ e : ℕ, e ∣ M → e < M → 47 < q * e →
    (47 : ℤ) ≤ (Psi (M * q) (q * e) : ℤ) - ((q * e : ℕ) : ℤ)

/-- **M-branch fit (T2a)**, separately: a proper divisor `D > 47` of `N=Mq`
with `D ∣ M` has `slack_{Mq}(D) ≥ 71`.  `D < q` is `slack_mul_prime_of_lt`
+ (Rmax71); `q ≤ D ≤ M` is `slack_mul_prime` (`fit_Mbranch`) + (Rmid71). -/
theorem w606_slack71_Mbranch {M q D : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hM0 : 0 < M) (hD : D ∣ M) (hD47 : 47 < D)
    (hRmax : w606Rmax71 M q) (hRmid : w606Rmid71 M q) :
    (71 : ℤ) ≤ slack (M * q) D := by
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  by_cases hDq : D < q
  · rw [slack_mul_prime_of_lt hq hqn hM hDq]
    exact hRmax D hD hD47 hDq
  · have hge : q ≤ D := by omega
    have hle : D ≤ M := Nat.le_of_dvd hM0 hD
    have h := hRmid D hD hge hle
    rw [fit_Mbranch (e := D) (K := 24) hq hqn hM]
    exact h

/-- **q-branch fit (T2a)**, separately: `D = q*e`, `e ∣ M`, `qe > 47`,
`qe < Mq` (so `e < M`) has `slack_{Mq}(qe) ≥ 71`, from (margin47) via
`AssemblyT2.fit_qbranch` (`2K+23 ≤ slack ⟺ 2K-1 ≤ margin`, `K=24`). -/
theorem w606_slack71_qbranch {M q e : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hM0 : 0 < M) (he : e ∣ M) (heM : e < M) (h47 : 47 < q * e)
    (hmargin : w606Margin47 M q) :
    (71 : ℤ) ≤ slack (M * q) (q * e) := by
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  have h := hmargin e he heM h47
  have hiff := (fit_qbranch (M := M) (q := q) (e := e) (K := 24) hq hqn hM he)
  apply hiff.mpr
  norm_num at hiff ⊢
  exact h

/-- **Fit71 at every `D > 47`** (T2a interleave of the two branches):
a proper divisor `D` of `Mq` with `D > 47` splits (`dvd_mul_prime_split`,
`Rmid.lean`) as `D ∣ M` or `D = q*e`, `e ∣ M`; both have `slack ≥ 71`. -/
theorem w606_slack71_of_T2a {M q D : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hM0 : 0 < M) (hDprop : D ∈ (M * q).properDivisors) (hD47 : 47 < D)
    (hRmax : w606Rmax71 M q) (hRmid : w606Rmid71 M q)
    (hmargin : w606Margin47 M q) :
    (71 : ℤ) ≤ slack (M * q) D := by
  obtain ⟨hDdvd, hDlt⟩ := Nat.mem_properDivisors.mp hDprop
  rcases dvd_mul_prime_split hq hqn hDdvd with hDM | ⟨e, heM, rfl⟩
  · exact w606_slack71_Mbranch hq hqn hM0 hDM hD47 hRmax hRmid
  · have heMlt : e < M := by
      by_contra hge
      have hge2 : M ≤ e := by omega
      have h1 : q * M ≤ q * e := Nat.mul_le_mul_left q hge2
      rw [Nat.mul_comm M q] at hDlt
      omega
    exact w606_slack71_qbranch hq hqn hM0 heM heMlt hD47 hmargin

/-! ## 1b. Sorted-prefix glue and the band -/

/-- **Sorted-prefix identity** (the glue flagged in wave5_07 §3):
for the batch `B = w606B47 N`, the remainder `R = properDivisors N \ B`
in increasing order, a split `R.sort = l₁ ++ d :: l₂` with `d > 47` gives
`(∑ B) + l₁.sum = Psi N d` (strict prefix sum before `d`).
Proof: `ThmR.toFinset_prefix_sort` identifies `l₁` with `R.filter (·<d)`;
`B` is entirely `< d`, and `Psi N d` is the sum over proper divisors `< d`
(`ThmR.psi_eq_sum_proper_filter_lt`, needs `d < N`, true as `d` proper). -/
theorem w606_prefix_sum_eq_Psi {N : ℕ} (hN : N ≠ 0) {l₁ l₂ : List ℕ} {d : ℕ}
    (hsplit : ((N.properDivisors \ w606B47 N).sort (· ≤ ·)) = l₁ ++ d :: l₂) :
    (∑ x ∈ w606B47 N, x) + l₁.sum = Psi N d := by
  have hdR : d ∈ N.properDivisors \ w606B47 N := by
    have hdmem : d ∈ (N.properDivisors \ w606B47 N).sort (· ≤ ·) := by
      rw [hsplit]; simp
    exact (Finset.mem_sort (· ≤ ·)).mp hdmem
  have hdprop : d ∈ N.properDivisors := (Finset.mem_sdiff.mp hdR).1
  have hdnotB : d ∉ w606B47 N := (Finset.mem_sdiff.mp hdR).2
  obtain ⟨hddvd, hdltN⟩ := Nat.mem_properDivisors.mp hdprop
  have hd47 : 47 < d := by
    by_contra hle
    have hle47 : d ≤ 47 := by omega
    exact hdnotB (Finset.mem_filter.mpr ⟨hdprop, hle47⟩)
  have hnd1 : l₁.Nodup := by
    have hnd : ((N.properDivisors \ w606B47 N).sort (· ≤ ·)).Nodup :=
      Finset.sort_nodup _ _
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).1
  have hl1sum : l₁.sum
      = ∑ e ∈ (N.properDivisors \ w606B47 N).filter (· < d), e := by
    rw [list_sum_eq_sum_toFinset hnd1, toFinset_prefix_sort hsplit]
  have hPsi : Psi N d = ∑ e ∈ N.properDivisors.filter (· < d), e :=
    psi_eq_sum_proper_filter_lt hdltN hN
  have hpart : (∑ e ∈ N.properDivisors.filter (· < d), e)
      = (∑ e ∈ w606B47 N, e)
        + ∑ e ∈ (N.properDivisors \ w606B47 N).filter (· < d), e := by
    have hEq : N.properDivisors.filter (· < d)
        = w606B47 N ∪ (N.properDivisors \ w606B47 N).filter (· < d) := by
      ext x
      simp only [w606B47, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxP, hxd⟩
        by_cases hxB : x ∈ N.properDivisors ∧ x ≤ 47
        · exact Or.inl hxB
        · exact Or.inr ⟨⟨hxP, hxB⟩, hxd⟩
      · rintro (⟨hxP, hxle⟩ | ⟨⟨hxP, _⟩, hxd⟩)
        · exact ⟨hxP, by omega⟩
        · exact ⟨hxP, hxd⟩
    have hDisj : Disjoint (w606B47 N)
        ((N.properDivisors \ w606B47 N).filter (· < d)) := by
      rw [Finset.disjoint_left]
      intro x hxB hxR
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxR).1).2 hxB
    rw [hEq, Finset.sum_union hDisj]
  rw [hl1sum, hPsi, hpart]

/-- **Band from Base47 + Fit71** (generic `N`, no `M,q` arithmetic):
`[24, W₀-24] ⊆ Σ(B47)` and `24 ≤ W₀` (Base47 bundle), and
`71 ≤ slack N D` at every proper `D > 47` (the T2a fit outputs), give
`[24, cap N - 24] ⊆ Σ(N.properDivisors)`, via the sorted list of the
remainder and `AssemblyT2.coverage_list_of_prefix_fit`. -/
theorem w606_band24_of_fit71 {N : ℕ} (hN : N ≠ 0)
    (hbase : Set.Icc 24 ((∑ d ∈ w606B47 N, d) - 24) ⊆ Sumset (w606B47 N))
    (hW24 : 24 ≤ ∑ d ∈ w606B47 N, d)
    (hfit71 : ∀ D ∈ N.properDivisors \ w606B47 N, (71 : ℤ) ≤ slack N D) :
    Set.Icc 24 (cap N - 24) ⊆ Sumset N.properDivisors := by
  have hBsub : w606B47 N ⊆ N.properDivisors := Finset.filter_subset _ _
  have hfit : ∀ (l₁ l₂ : List ℕ) (d : ℕ),
      (N.properDivisors \ w606B47 N).sort (· ≤ ·) = l₁ ++ d :: l₂ →
      d + 2 * 24 ≤ (∑ x ∈ w606B47 N, x) + l₁.sum + 1 := by
    intro l₁ l₂ d hsplit
    have hdR : d ∈ N.properDivisors \ w606B47 N := by
      have hdmem : d ∈ (N.properDivisors \ w606B47 N).sort (· ≤ ·) := by
        rw [hsplit]; simp
      exact (Finset.mem_sort (· ≤ ·)).mp hdmem
    have hdprop : d ∈ N.properDivisors := (Finset.mem_sdiff.mp hdR).1
    have hddvd : d ∣ N := (Nat.mem_properDivisors.mp hdprop).1
    have h71 := hfit71 d hdR
    have hiff := (slack_ge_iff_Psi_ge (N := N) (D := d) (K := 24) hddvd hN).mp (by
      norm_num at h71 ⊢; exact h71)
    have hpre := w606_prefix_sum_eq_Psi hN hsplit
    have hnatPsi : d + 47 ≤ Psi N d := by
      have h1 : ((d + 47 : ℕ) : ℤ) ≤ ((Psi N d : ℕ) : ℤ) := by
        push_cast
        norm_num at hiff ⊢
        linarith [hiff]
      exact_mod_cast h1
    omega
  have hext := coverage_list_of_prefix_fit (S0 := w606B47 N) (K := 24)
    (W0 := ∑ x ∈ w606B47 N, x) hbase
    ((N.properDivisors \ w606B47 N).sort (· ≤ ·)) (Finset.sort_nodup _ _)
    (by
      intro d hd
      have hdR : d ∈ N.properDivisors \ w606B47 N :=
        (Finset.mem_sort (· ≤ ·)).mp hd
      exact (Finset.mem_sdiff.mp hdR).2)
    hfit
  have hsumR : ((N.properDivisors \ w606B47 N).sort (· ≤ ·)).sum
      = ∑ e ∈ N.properDivisors \ w606B47 N, e := by
    rw [list_sum_eq_sum_toFinset (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hcap : cap N = (∑ s ∈ w606B47 N, s)
      + ∑ e ∈ N.properDivisors \ w606B47 N, e := by
    have h := Finset.sum_sdiff (f := fun x : ℕ => x) hBsub
    rw [sum_properDivisors] at h
    omega
  have htop : ((∑ s ∈ w606B47 N, s) - 24)
      + ((N.properDivisors \ w606B47 N).sort (· ≤ ·)).sum = cap N - 24 := by
    omega
  rw [htop] at hext
  have hfin : w606B47 N
      ∪ ((N.properDivisors \ w606B47 N).sort (· ≤ ·)).toFinset
      = N.properDivisors := by
    rw [Finset.sort_toFinset]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hxB | ⟨hxP, _⟩)
      · exact hBsub hxB
      · exact hxP
    · intro hxP
      by_cases hxB : x ∈ w606B47 N
      · exact Or.inl hxB
      · exact Or.inr ⟨hxP, hxB⟩
  rwa [hfin] at hext

/-- Pseudoperfect ⟹ excess representation (complement; converse direction of
`Assembly.pseudoperfect_of_excessReprN`, which is the integrated direction). -/
theorem w606_excessReprN_of_pseudoperfect {N : ℕ} (h : Pseudoperfect N) :
    ExcessReprN N := by
  obtain ⟨S, hS, hsum⟩ := h
  have hSsub : S ⊆ N.properDivisors := by
    intro d hd
    rw [Nat.mem_properDivisors]
    exact hS d hd
  refine ⟨N.properDivisors \ S, Finset.sdiff_subset, ?_⟩
  have hsd := Finset.sum_sdiff (f := fun x : ℕ => x) hSsub
  have hcap := sum_properDivisors N
  have hsumid : S.sum id = ∑ t ∈ S, t := Finset.sum_congr rfl (fun x _ => rfl)
  rw [hsumid] at hsum
  have hdiff : (∑ t ∈ N.properDivisors \ S, t) + N = cap N := by omega
  have hcapz : (cap N : ℤ) = (sigma N : ℤ) - (N : ℤ) := by
    unfold cap
    rw [Nat.cast_sub (sigma_ge_self N)]
  have hz : ((∑ t ∈ N.properDivisors \ S, (t : ℤ))) = (sigma N : ℤ) - 2 * (N : ℤ) := by
    have h1 : ((∑ t ∈ N.properDivisors \ S, t : ℕ) : ℤ) = (cap N : ℤ) - (N : ℤ) := by
      have h2 : (((∑ t ∈ N.properDivisors \ S, t) + N : ℕ) : ℤ) = (cap N : ℤ) := by
        exact_mod_cast hdiff
      rw [Nat.cast_add] at h2
      linarith
    have hsumZ : (∑ t ∈ N.properDivisors \ S, (t : ℤ))
        = ((∑ t ∈ N.properDivisors \ S, t : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hsumZ, h1, hcapz]
    ring
  exact hz

/-- **Pointwise T2a discharge**: for one admissible-shaped pair `(M,q)`
(prime `q ∤ M`, excess `≥ 24` in Assembly's `2M-(q+1)d` form, `24 ≤ M*q`),
Base47 + (Rmax71) + (Rmid71) + (margin47) give `ExcessReprN (M*q)` —
the exact conclusion shape of Assembly's `hRegimeI` hypothesis. -/
theorem w606_excessReprN_of_T2a {M q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hM0 : 0 < M)
    (hE24 : (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M)
    (hN24 : 24 ≤ M * q)
    (hbase : w606Base47 M q) (hRmax : w606Rmax71 M q) (hRmid : w606Rmid71 M q)
    (hmargin : w606Margin47 M q) :
    ExcessReprN (M * q) := by
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  have hN : M * q ≠ 0 := mul_ne_zero hM hq.ne_zero
  obtain ⟨hbase', hW24⟩ := hbase
  have hfit71 : ∀ D ∈ (M * q).properDivisors \ w606B47 (M * q),
      (71 : ℤ) ≤ slack (M * q) D := by
    intro D hD
    have hDprop : D ∈ (M * q).properDivisors := (Finset.mem_sdiff.mp hD).1
    have hDnot : D ∉ w606B47 (M * q) := (Finset.mem_sdiff.mp hD).2
    have hD47 : 47 < D := by
      by_contra hle
      have hle47 : D ≤ 47 := by omega
      exact hDnot (Finset.mem_filter.mpr ⟨hDprop, hle47⟩)
    exact w606_slack71_of_T2a hq hqn hM0 hDprop hD47 hRmax hRmid hmargin
  have hband := w606_band24_of_fit71 hN hbase' hW24 hfit71
  have hnat : 24 + 2 * (M * q) ≤ sigma (M * q) := by
    have heq := excessInt_eq hq hqn
    have hz : (24 : ℤ) + 2 * ((M * q : ℕ) : ℤ) ≤ (sigma (M * q) : ℤ) := by
      linarith [hE24, heq]
    have hz' : ((24 + 2 * (M * q) : ℕ) : ℤ) ≤ ((sigma (M * q) : ℕ) : ℤ) := by
      push_cast
      push_cast at hz
      exact hz
    exact_mod_cast hz'
  have hpp : Pseudoperfect (M * q) :=
    pseudoperfect_of_band hband hN24 (by omega) hnat
  exact w606_excessReprN_of_pseudoperfect hpp

/-! ## 1c. Global `hRegimeI` discharge (T2a scope, then T2a+T2b) -/

/-- Assembly admissibility bundle for `(M,q)` (the antecedents shared by
`hRegimeI`, `hT4`, `hSmallT`, `htiny` in `main_lemma_of_regimes`). -/
def w606Adm (M q : ℕ) : Prop :=
  q.Prime ∧ ¬ q ∣ M ∧ Odd q ∧ 0 < M ∧ Odd M ∧ 0 < deficiency M ∧
    (2 * q : ℚ) / (q + 1) < I M ∧ I M < 2

/-- **`hRegimeI_of_T2a`** (T2a scope only): from the four T2a inputs
(Base47 bundle incl. `24 ≤ M*q`, (Rmax71), (Rmid71), (margin47); each
quantified over admissible `pmax≤23` pairs) conclude Assembly's
`hRegimeI` conclusion `ExcessReprN (M*q)` for admissible Regime-I pairs
with `pmax ≤ 23` and excess `≥ 24`. -/
theorem w606_hRegimeI_of_T2a
    (hBase : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M →
      w606Base47 M q ∧ 24 ≤ M * q)
    (hRmax : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmax71 M q)
    (hRmid : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmid71 M q)
    (hmargin : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Margin47 M q) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q) := by
  intro M q hq hqn hqodd hM0 hM hdef hIlo hIhi _hRI hpmax hE24
  have hadm : w606Adm M q := ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩
  obtain ⟨hbase, hN24⟩ := hBase M q hadm hpmax
  exact w606_excessReprN_of_T2a hq hqn hM0 hE24 hN24 hbase
    (hRmax M q hadm hpmax) (hRmid M q hadm hpmax) (hmargin M q hadm hpmax)

/-- **Full `hRegimeI` discharge shape**: T2a inputs (as above) plus the
T2b leaf `hT2b` (admissible Regime-I pairs with `¬ pmax≤23`, i.e.
`pmin ≤ 23 < pmax`; wave5_07 §5 shows Base47/Fit71 are false there, so
T2b is genuinely separate) give Assembly's `hRegimeI` hypothesis verbatim. -/
theorem w606_hRegimeI_of_T2a_and_T2b
    (hBase : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M →
      w606Base47 M q ∧ 24 ≤ M * q)
    (hRmax : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmax71 M q)
    (hRmid : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmid71 M q)
    (hmargin : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Margin47 M q)
    (hT2b : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → ¬ w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q)) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeI M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q) := by
  intro M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRI hE24
  by_cases hpmax : w606PmaxLE23 M
  · exact w606_hRegimeI_of_T2a hBase hRmax hRmid hmargin M q hq hqn hqodd
      hM0 hM hdef hIlo hIhi hRI hpmax hE24
  · exact hT2b M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRI hpmax hE24

/-! ## 2. `hcentre` adapter (Assembly `hcentre` = `Regime2.centre_hypothesis`) -/

/-- Assembly's `hcentre` hypothesis shape (copy of `main_lemma_of_regimes`
argument 2 in `Assembly.lean`), incl. `hE : dnat*q ≤ cap` and
`ht : 88 ≤ cap - dnat*q`. -/
def w606CentreAssembly : Prop :=
  ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
    (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime →
    (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
    88 ≤ cap M - dnat M * q →
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q

/-- `Regime2.centre_hypothesis` ∀-form (copy of its binder list in
`Regime2.lean`, incl. `ht : 88 ≤ cap M - dnat M * q`).  The open hole
itself is never applied here. -/
def w606CentreRegime2 : Prop :=
  ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
    (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime →
    (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
    88 ≤ cap M - dnat M * q →
    ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q

/-- **Centre adapter**: Assembly's `hcentre` assumed `ht:88` form is
*verbatim* `Regime2.centre_hypothesis` — same `hE`, same `ht:88`, same
binder order — so no strengthening/weakening adapter is needed: the two
∀-forms are definitionally equal.  (Verified against `Assembly.lean:174-179`
and `Regime2.lean:192-197`.) -/
theorem w606_centre_iff : w606CentreAssembly ↔ w606CentreRegime2 :=
  ⟨fun h => h, fun h => h⟩

/-- Plug-in form: `main_lemma_of_regimes` with the centre hypothesis supplied
in `Regime2.centre_hypothesis` ∀-form. -/
theorem w606_main_lemma_of_regimes_with_regime2_centre
    (hRegimeI : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeI M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M → ExcessReprN (M * q))
    (hcentreR2 : w606CentreRegime2)
    (hT4 : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) →
      Pseudoperfect (M * q))
    (hSmallT : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      cap M - dnat M * q < 88 → Pseudoperfect (M * q))
    (htiny : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M ≤ 22 →
      Pseudoperfect (M * q)) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q) := by
  intro M q hq hqn hqodd hM0 hM hdef hIlo hIhi
  exact main_lemma_of_regimes hRegimeI (w606_centre_iff.mpr hcentreR2)
    hT4 hSmallT htiny M q hq hqn hqodd hM0 hM hdef hIlo hIhi

/-- **Wave-14 pp-slot plug-in**: `main_lemma_of_regimes_pp` with the centre
slot supplied as a direct pseudoperfectness leaf (bypassing the false
`centre_hypothesis` ht88 form on GEND instances). -/
theorem w606_main_lemma_of_regimes_pp
    (hRegimeI : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeI M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M → ExcessReprN (M * q))
    (hcentrePP : ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
      (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime → ¬ q ∣ M →
      (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
      88 ≤ cap M - dnat M * q → Pseudoperfect (M * q))
    (hT4 : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) →
      Pseudoperfect (M * q))
    (hSmallT : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      cap M - dnat M * q < 88 → Pseudoperfect (M * q))
    (htiny : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M ≤ 22 →
      Pseudoperfect (M * q)) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q) := by
  intro M q hq hqn hqodd hM0 hM hdef hIlo hIhi
  exact main_lemma_of_regimes_pp hRegimeI hcentrePP
    hT4 hSmallT htiny M q hq hqn hqodd hM0 hM hdef hIlo hIhi

/-! ## 3. Tiny discharge skeleton -/

/-- Tiny admissibility bundle: `w606Adm` + Assembly `htiny` bound `E ≤ 22`. -/
def w606TinyAdm (M q : ℕ) : Prop :=
  w606Adm M q ∧ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M ≤ 22

/-- **`lemma42_re`, q-prime replica** of the current `Lemma42.lean` statement
(lines 160–163: `hm3 : 3 ≤ m`, `hq : Nat.Prime (2*m-1)`, `hdef : 0 ≤ deficiency`,
`Odd M`, `3 ∣ M`, `Even (deficiency M)`, `¬3∣m`, `¬3∣Int.toNat (deficiency M)`),
taken as a named hypothesis (the integrated theorem is an open hole). -/
def w606Lemma42RE : Prop :=
  ∀ M r m : ℕ, QuasiMiss M r m → 0 < m → 3 ≤ m → Nat.Prime (2 * m - 1) →
    0 ≤ deficiency M → Odd M → (3 : ℕ) ∣ M → Even (deficiency M) →
    ¬ (3 : ℕ) ∣ m → ¬ (3 : ℕ) ∣ Int.toNat (deficiency M) → 13 ≤ r

/-- **T8 witness, `E=6`**: `5 ∣ N` proper (wave5_07 §6.2: partitions of 6 into
distinct odd parts force `1+5`). -/
def w606W6 : Prop :=
  ∀ M q : ℕ, w606TinyAdm M q →
    2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 →
    5 ∣ M * q ∧ 5 < M * q

/-- Corrected T8 witness disjunction for `E=18` (wave5_07 §6.2; the five
disjuncts, each witness proper): `17`, `15`, `5∧13`, `7∧11`, `5∧9`. -/
def w606W18Disj (N : ℕ) : Prop :=
  (17 ∣ N ∧ 17 < N) ∨ (15 ∣ N ∧ 15 < N) ∨
    (5 ∣ N ∧ 13 ∣ N ∧ 13 < N) ∨ (7 ∣ N ∧ 11 ∣ N ∧ 11 < N) ∨
    (5 ∣ N ∧ 9 ∣ N ∧ 9 < N)

/-- **T8 witness classification, `E=18`** (wave5_07 §6.2 corrected form). -/
def w606W18 : Prop :=
  ∀ M q : ℕ, w606TinyAdm M q →
    2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18 →
    w606W18Disj (M * q)

/-- **T0a (`q=3` leaf)**: named hypothesis, not proved here (wave5_07 §6.3). -/
def w606T0a : Prop :=
  ∀ M q : ℕ, w606TinyAdm M q → q = 3 → Pseudoperfect (M * q)

/-- **T0b (`q=5`, `3∤M` leaf)**: classification only (wave5_07 §6.3). -/
def w606T0b : Prop :=
  ∀ M q : ℕ, w606TinyAdm M q → q = 5 → ¬ (3 : ℕ) ∣ M →
    2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 ∨
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18

/-- **T0c (`q=7`, `3∤M` leaf)**: classification only (wave5_07 §6.3). -/
def w606T0c : Prop :=
  ∀ M q : ℕ, w606TinyAdm M q → q = 7 → ¬ (3 : ℕ) ∣ M →
    2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 ∨
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18

/-- **T6**: tiny, `q ≥ 11` ⟹ `3 ∣ M` (wave5_07 §6.3). -/
def w606T6 : Prop :=
  ∀ M q : ℕ, w606TinyAdm M q → 11 ≤ q → (3 : ℕ) ∣ M

/-- **T7 (square leaf, `r=0`)**: square (`¬Even` deficiency) quasi-miss with
`m ≥ 3`, `(2m-1)` prime not dividing `M`, `r ≤ 11` ⟹ `r = 0` (wave5_07 §6.3).
Named hypothesis, not proved here. -/
def w606T7Square : Prop :=
  ∀ M r m : ℕ, QuasiMiss M r m → Odd M → 3 ≤ m → Nat.Prime (2 * m - 1) →
    ¬ ((2 * m - 1) ∣ M) → ¬ Even (deficiency M) → r ≤ 11 → r = 0

/-- Admissibility (`2q/(q+1) < I(M)`) forces positive excess `E > 0`. -/
theorem w606_excess_pos_of_adm {M q : ℕ} (hadm : w606Adm M q) :
    (0 : ℤ) < 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M := by
  obtain ⟨hq, hqn, _hqodd, hM0, _hM, _hdef, hIlo, _hIhi⟩ := hadm
  have hcrossQ : (2 * (q : ℚ)) * (M : ℚ) < (sigma M : ℚ) * ((q : ℚ) + 1) := by
    have h := (div_lt_div_iff₀ (show (0 : ℚ) < (q : ℚ) + 1 by positivity)
      (show (0 : ℚ) < (M : ℚ) by exact_mod_cast hM0)).mp hIlo
    exact h
  have hcrossZ : (2 : ℤ) * (q : ℤ) * (M : ℤ)
      < (sigma M : ℤ) * ((q : ℤ) + 1) := by
    have h1 : ((2 * (q : ℚ)) * (M : ℚ)) = ((2 * (q : ℤ) * (M : ℤ) : ℤ) : ℚ) := by
      push_cast; ring
    have h2 : ((sigma M : ℚ) * ((q : ℚ) + 1))
        = (((sigma M : ℤ) * ((q : ℤ) + 1) : ℤ) : ℚ) := by
      push_cast; ring
    rw [h1, h2] at hcrossQ
    exact_mod_cast hcrossQ
  have heq := excessInt_eq hq hqn
  have hsigZ : ((sigma (M * q) : ℕ) : ℤ)
      = (sigma M : ℤ) * ((q : ℤ) + 1) := by
    rw [sigma_mul_of_not_dvd hq hqn]; push_cast; ring
  have hMqZ : (((M * q : ℕ)) : ℤ) = (M : ℤ) * (q : ℤ) := by push_cast; ring
  rw [heq, hsigZ, hMqZ]
  nlinarith [hcrossZ]

/-- Prime `q ≥ 5`, `q ≠ 5, 7` ⟹ `q ≥ 11`. -/
theorem w606_prime_ge11 {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (h5ne : q ≠ 5) (h7ne : q ≠ 7) : 11 ≤ q := by
  by_contra hlt
  have hlt11 : q < 11 := by omega
  interval_cases q <;> revert hq h5ne h7ne <;> decide

/-- Pair subset sum `18 = a + b` (distinct proper divisors). -/
theorem w606_mem_sumset_pair {N a b : ℕ} (hne : a ≠ b) (ha : a ∣ N)
    (hb : b ∣ N) (haN : a < N) (hbN : b < N) (hsum : a + b = 18) :
    18 ∈ Sumset N.properDivisors := by
  refine mem_sumset_of_subset (T := {a, b}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨ha, haN⟩
    · exact ⟨hb, hbN⟩
  · rw [Finset.sum_pair hne]; exact hsum

/-- Excess value in `Σ(properDivisors)` ⟹ pseudoperfect (generic `v`). -/
theorem w606_pp_of_mem_excess {N v : ℕ}
    (hE : (sigma N : ℤ) - 2 * (N : ℤ) = ((v : ℕ) : ℤ))
    (hmem : v ∈ Sumset N.properDivisors) : Pseudoperfect N := by
  obtain ⟨T, hT, hsum⟩ := hmem
  refine pseudoperfect_of_excessReprN ⟨T, hT, ?_⟩
  have hsumZ : (∑ t ∈ T, (t : ℤ)) = ((∑ t ∈ T, t : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hsumZ, hE]
  exact_mod_cast hsum

/-- `E = 18` finish: each T8 disjunct gives `18 ∈ Σ(N)` (pairs `1+17`, `3+15`,
`5+13`, `7+11`; quadruple `1+3+5+9` via Assembly `eighteen_mem_sumset`). -/
theorem w606_finish18 {M q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hE18 : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18)
    (hdisj : w606W18Disj (M * q)) : Pseudoperfect (M * q) := by
  have hEσ : (sigma (M * q) : ℤ) - 2 * (((M * q : ℕ)) : ℤ) = ((18 : ℕ) : ℤ) := by
    have h := excessInt_eq hq hqn
    have h18 : (((18 : ℕ)) : ℤ) = (18 : ℤ) := by norm_num
    rw [h18, ← h]
    exact hE18
  rcases hdisj with ⟨h17, h17N⟩ | ⟨h15, h15N⟩ | ⟨h5, h13, h13N⟩ |
    ⟨h7, h11, h11N⟩ | ⟨h5, h9, h9N⟩
  · apply w606_pp_of_mem_excess hEσ
    exact w606_mem_sumset_pair (by norm_num) (one_dvd _) h17 (by omega) h17N (by norm_num)
  · apply w606_pp_of_mem_excess hEσ
    have h3 : (3 : ℕ) ∣ M * q := dvd_trans (by norm_num) h15
    exact w606_mem_sumset_pair (by norm_num) h3 h15 (by omega) h15N (by norm_num)
  · apply w606_pp_of_mem_excess hEσ
    exact w606_mem_sumset_pair (by norm_num) h5 h13 (by omega) h13N (by norm_num)
  · apply w606_pp_of_mem_excess hEσ
    exact w606_mem_sumset_pair (by norm_num) h7 h11 (by omega) h11N (by norm_num)
  · have h3 : (3 : ℕ) ∣ M * q := dvd_trans (by norm_num) h9
    exact pseudoperfect_of_excess_eq_eighteen (by
      have h := excessInt_eq hq hqn
      rw [← h]; exact hE18) h3 h5 h9 h9N

/-- Tiny finish from classification `E ∈ {6,18}` + T8 witnesses
(implications, so no witness is demanded in the wrong case). -/
theorem w606_finish_tiny {M q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hE : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 ∨
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18)
    (h6 : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 →
      5 ∣ M * q ∧ 5 < M * q)
    (h18 : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18 →
      w606W18Disj (M * q)) :
    Pseudoperfect (M * q) := by
  rcases hE with hE6 | hE18
  · have hw := h6 hE6
    exact pseudoperfect_Mq_of_excess_six hq hqn hE6 hw.1 hw.2
  · exact w606_finish18 hq hqn hE18 (h18 hE18)

/-- **L2 classification** (wave5_07 §6.1): `3∣M`, even deficiency, `m ≥ 3`,
`(2m-1)` prime, `0 < r ≤ 11` ⟹ `r ∈ {3,9}`.
Chain: if `3∤m` and `3∤d` then `lemma42_re` gives `r ≥ 13`, contradiction;
else `3 ∣ (M-r)` (from `M = m·d + r`), so `corollary_3_3` gives `3 ∣ r`;
with `r` odd (`residue_odd_of_even_deficiency`) and `r ≤ 11`, `r ∈ {3,9}`. -/
theorem w606_r_eq_three_or_nine_of_L2 (h42 : w606Lemma42RE) {M r m : ℕ}
    (hqm : QuasiMiss M r m) (hm3 : 3 ≤ m) (hqprime : Nat.Prime (2 * m - 1))
    (hdefnn : 0 ≤ deficiency M) (hM : Odd M) (hM3 : (3 : ℕ) ∣ M)
    (hde : Even (deficiency M)) (hr11 : r ≤ 11) (hrpos : 0 < r) :
    r = 3 ∨ r = 9 := by
  have hm0 : 0 < m := by omega
  have hodd : Odd r := residue_odd_of_even_deficiency hqm hm0 hM hdefnn hde
  obtain ⟨d, hdM, hddef⟩ := quasiMiss_decomp hqm hm0 hdefnn
  have hrleM : r ≤ M := by omega
  have hMr : M - r = m * d := by omega
  have h3r : (3 : ℕ) ∣ r := by
    by_cases h3m : (3 : ℕ) ∣ m
    · apply corollary_3_3 hM3 hrleM
      rw [hMr]
      exact dvd_mul_of_dvd_left h3m d
    · by_cases h3d : (3 : ℕ) ∣ Int.toNat (deficiency M)
      · have htoNat : Int.toNat (deficiency M) = d := by
          rw [hddef]; simp
        rw [htoNat] at h3d
        apply corollary_3_3 hM3 hrleM
        rw [hMr]
        exact dvd_mul_of_dvd_right h3d m
      · exfalso
        have hge := h42 M r m hqm hm0 hm3 hqprime hdefnn hM hM3 hde h3m h3d
        omega
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨l, hl⟩ := h3r
  interval_cases r <;> omega

/-- **Tiny discharge skeleton** (`htiny_of_lemma42re_and_witnesses`):
Assembly's `htiny` hypothesis (exact ∀-shape of `main_lemma_of_regimes`
argument 5) from: `lemma42_re` (q-prime replica, hypothesis), T8 witness
classification `E=6⟹5∣N`, `E=18⟹` five disjuncts (hypotheses; representability
then proved via Assembly `six/eighteen_mem_sumset` lemmas and pair variants),
square leaf T7 (`r=0`), `q=3` leaf T0a, and T6/T0b/T0c for the `3∤M` leaves
(named hypotheses, not proved).  Branch trace (wave5_07 §6.1):
`q=3` → T0a; `q≥5`, `¬Even d` (square) → T7 (`r=0` contradicts `E>0`);
`q≥5`, even `d`, `3∣M` → L2 (`lemma42_re` chain, `w606_r_eq_three_or_nine_of_L2`);
`q≥11`, `3∤M` → T6 contradicts `3∤M`; `q=5`/`q=7`, `3∤M` → T0b/T0c classification. -/
theorem w606_htiny_of_lemma42re_and_witnesses
    (h42 : w606Lemma42RE) (hW6 : w606W6) (hW18 : w606W18)
    (hT7 : w606T7Square) (hT0a : w606T0a) (hT0b : w606T0b)
    (hT0c : w606T0c) (hT6 : w606T6) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M ≤ 22 →
      Pseudoperfect (M * q) := by
  intro M q hq hqn hqodd hM0 hM hdef hIlo hIhi hE22
  have hadm : w606Adm M q := ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩
  have htinyAdm : w606TinyAdm M q := ⟨hadm, hE22⟩
  by_cases hq3 : q = 3
  · exact hT0a M q htinyAdm hq3
  have hqge5 : 5 ≤ q := by
    obtain ⟨t, ht⟩ := hqodd
    have h2 := hq.two_le
    omega
  obtain ⟨t, ht⟩ := hqodd
  set m := (q + 1) / 2 with hmdef
  have hm_eq : m = t + 1 := by omega
  have hmpos : 0 < m := by omega
  have hm3 : 3 ≤ m := by omega
  have h2m_eq : 2 * m - 1 = q := by omega
  have hprime2m : Nat.Prime (2 * m - 1) := by rw [h2m_eq]; exact hq
  have hq_int : (q : ℤ) = 2 * (m : ℤ) - 1 := by omega
  have hq1_int : ((q : ℤ) + 1) = 2 * (m : ℤ) := by omega
  have hEpos := w606_excess_pos_of_adm hadm
  obtain ⟨s, hs⟩ := even_excessInt hq ⟨t, ht⟩ hqn
  have hspos : 0 < s := by omega
  set r := s.toNat with hrdef
  have hrZ : (r : ℤ) = s := by
    rw [hrdef]; exact Int.toNat_of_nonneg hspos.le
  have hE2r : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 2 * (r : ℤ) := by
    rw [hs, hrZ]; ring
  have hrpos : 0 < r := by
    have h1 : (0 : ℤ) < (r : ℤ) := by rw [hrZ]; exact hspos
    exact_mod_cast h1
  have hr11 : r ≤ 11 := by
    have h1 : (r : ℤ) ≤ 11 := by linarith [hE22, hE2r]
    exact_mod_cast h1
  have hQuasi : QuasiMiss M r m := by
    refine ⟨Nat.ne_of_gt hM0, ?_⟩
    have heq := excessInt_eq hq hqn
    have hsigZ : ((sigma (M * q) : ℕ) : ℤ)
        = (sigma M : ℤ) * ((q : ℤ) + 1) := by
      rw [sigma_mul_of_not_dvd hq hqn]; push_cast; ring
    have hMqZ : (((M * q : ℕ)) : ℤ) = (M : ℤ) * (q : ℤ) := by push_cast; ring
    rw [hsigZ, hMqZ] at heq
    have hσq : (sigma M : ℤ) * ((q : ℤ) + 1)
        = 2 * (m : ℤ) * (sigma M : ℤ) := by rw [hq1_int]; ring
    have hMq2 : (M : ℤ) * (q : ℤ) = (2 * (m : ℤ) - 1) * (M : ℤ) := by
      rw [hq_int]; ring
    have hz : ((m * sigma M : ℕ) : ℤ) = (((2 * m - 1) * M + r : ℕ) : ℤ) := by
      have hsub : (((2 * m - 1 : ℕ)) : ℤ) = 2 * (m : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]; push_cast; ring
      push_cast
      rw [hsub]
      linarith [heq, hE2r, hσq, hMq2]
    exact_mod_cast hz
  by_cases hde : Even (deficiency M)
  · by_cases hM3 : (3 : ℕ) ∣ M
    · -- L2: 3∣M, even d, q≥5
      have hr39 := w606_r_eq_three_or_nine_of_L2 h42 hQuasi hm3 hprime2m
        hdef.le hM hM3 hde hr11 hrpos
      have hEclass : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 ∨
          2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18 := by
        rcases hr39 with h | h
        · left
          rw [h] at hE2r
          norm_num at hE2r
          exact hE2r
        · right
          rw [h] at hE2r
          norm_num at hE2r
          exact hE2r
      exact w606_finish_tiny hq hqn hEclass
        (fun hE6 => hW6 M q htinyAdm hE6) (fun hE18 => hW18 M q htinyAdm hE18)
    · -- 3∤M, even d, q≥5: T6 (q≥11) / T0b (q=5) / T0c (q=7)
      by_cases hq5 : q = 5
      · have hEclass := hT0b M q htinyAdm hq5 hM3
        exact w606_finish_tiny hq hqn hEclass
          (fun hE6 => hW6 M q htinyAdm hE6) (fun hE18 => hW18 M q htinyAdm hE18)
      · by_cases hq7 : q = 7
        · have hEclass := hT0c M q htinyAdm hq7 hM3
          exact w606_finish_tiny hq hqn hEclass
            (fun hE6 => hW6 M q htinyAdm hE6) (fun hE18 => hW18 M q htinyAdm hE18)
        · have hq11 : 11 ≤ q := w606_prime_ge11 hq hqge5 hq5 hq7
          have hM3' : (3 : ℕ) ∣ M := hT6 M q htinyAdm hq11
          exact absurd hM3' hM3
  · -- Square leaf (¬Even d): T7 gives r=0, contradicting E>0
    have hnotdvd : ¬ ((2 * m - 1) ∣ M) := by rw [h2m_eq]; exact hqn
    have hr0 : r = 0 := hT7 M r m hQuasi hM hm3 hprime2m hnotdvd hde hr11
    omega

/-- **Plug-in check**: the discharged `hRegimeI` (T2a+T2b) and `htiny`
(lemma42_re+witnesses skeleton) above have *exactly* the ∀-shapes
`Assembly.main_lemma_of_regimes` expects, and the centre hypothesis in
`Regime2` ∀-form plugs in via the identity adapter.  Remaining named
hypotheses after this discharge are listed in `wave6_06_discharge.md`. -/
theorem w606_main_lemma_of_named_leaves
    (hBase : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M →
      w606Base47 M q ∧ 24 ≤ M * q)
    (hRmax : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmax71 M q)
    (hRmid : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Rmid71 M q)
    (hmargin : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Margin47 M q)
    (hT2b : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → ¬ w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q))
    (hcentreR2 : w606CentreRegime2)
    (hT4 : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) →
      Pseudoperfect (M * q))
    (hSmallT : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      cap M - dnat M * q < 88 → Pseudoperfect (M * q))
    (h42 : w606Lemma42RE) (hW6 : w606W6) (hW18 : w606W18)
    (hT7 : w606T7Square) (hT0a : w606T0a) (hT0b : w606T0b)
    (hT0c : w606T0c) (hT6 : w606T6) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q) := by
  intro M q hq hqn hqodd hM0 hM hdef hIlo hIhi
  exact w606_main_lemma_of_regimes_with_regime2_centre
    (w606_hRegimeI_of_T2a_and_T2b hBase hRmax hRmid hmargin hT2b)
    hcentreR2 hT4 hSmallT
    (w606_htiny_of_lemma42re_and_witnesses h42 hW6 hW18 hT7 hT0a hT0b hT0c hT6)
    M q hq hqn hqodd hM0 hM hdef hIlo hIhi

end Erdos470
