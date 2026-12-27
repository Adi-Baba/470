import Erdos470.Wiring
import Erdos470.Cap276
import Erdos470.TopJ
import Erdos470.TinyLeaves
import Erdos470.Pres
import Erdos470.T4Tiny
import Erdos470.Margin1
import Erdos470.Rmid71
import Mathlib.Tactic

/-!
# Wave-8 W8-I (#09): final assembly discharge wiring (capstone v2)

Scratch only; no project files edited. Namespace `Erdos470`, names `w8*`.
Imports the integrated wave-6/7 modules: `Wiring` (→ `Discharge`, `Omega3`),
`Cap276` (Rmax71 D≤276 finite slice), `TopJ` (→ `TopScale` → `BatchCentre`
conditional centre), `TinyLeaves`, `Pres`, `T4Tiny`, `Margin1`, `Rmid71`.

## Capstone ledger (11 named hypotheses, each a wave-8 math target)

`w8_no_odd_weird_of_all` has conclusion `False` from `Odd n`, `Weird n`
(matching `Main.no_odd_weird` shape) and exactly these hypotheses:

1. `hBaseEnum` — Base47′ pattern enumeration: for admissible `pmax≤23` pairs,
   band₂₄ on `B47(Mq)`, or pattern βa with band₂₇, or pattern βb (`q=29`) with
   band₂₆ (wave7_02 §5; caps `min(v_p,c_p)`, `c=(3,2,1,1,1,1,1,1)`).
2. `hFitExc` — exceptional Fit₂₇/Fit₂₆: on βa completions `slack_{Mq} ≥ 77` at
   every proper `D>47` and excess `≥27`; on βb `slack ≥ 75` and excess `≥26`
   (wave7_02 §6–7; D≤276 script-verified, D>276 = wave8-G residual).
3. `hFitMain` — T2a fit trio: (Rmax71) in Ψ′≥2D+47 form for `276<D<q` (shape
   matching `RmaxLift.w508_Psi_ge_twoD_add_47_lift`; D≤276 discharged here from
   integrated `Cap276.w7_slack71_of_le_276`), (Rmid71*) e>47 form
   (wave7_01; k1/floor subcases discharged from `Rmid71` lemmas below), and
   Discharge's q-branch `margin47` (`w606Margin47`, via `fit_qbranch`).
4. `hT2b` — Regime-I `¬pmax≤23` leaf (Assembly-N form, wave5_07 §5).
5. `hCentreTopJ` — centre via `TopJ.centre_of_topScale_growth_J_bridge` data:
   (Hseed) seed on `B1(X)`, (H-X) `2A≤∑B1` + sizes, (MID-top) `hsmall`,
   (bridge) `hbridge`, (chain) `hchain` — restated exactly as in TopJ.lean.
   The MID-top range is discharged from `Ptop+2A≤∑B+1` by
   `psiStarGrowth_of_le_top` (`w8_small_of_top` below).
6. `hT4Char` — Regime-II `E<M` leaf as a disjunction of the integrated
   characterisations: centre-interval of `M` covering `E` (zone1),
   T4-tiny prime-presence (`T4Tiny.tiny_char`), d1top prime-presence
   (`T4Tiny.d1top_prime_char`).
7. `hSmallTPres` — Regime-II small-`t` prime-presence (`t` or `t−1` a subset
   sum of prime factors), discharged in `w8_hSmallT` via integrated
   `TinyLeaves.pseudoperfect_Mq_of_small_t_prime`.
8. `hL42` — `lemma42_re` in its current form (with `hq : Prime (2m−1)` and
   `hm3 : 3≤m`): verified binder-identical to Discharge's `w606Lemma42RE`
   replica (`w8_lemma42RE_iff_current` below; the integrated open theorem
   itself is never applied).
9. `hTinyRes` — tiny leaves: T0a/T0b/T0c/T6/T7 (Discharge shapes) plus
   PRES6/PRES18 restricted to `ω(M)≥3`. The `ω≤2` cases of PRES6/PRES18 are
   discharged here from integrated `Pres` shape lemmas
   (`w8_W6_of_pres`, `w8_W18_of_pres`), so the Lean residual is `ω≥3`
   (wave7_07 python covers ω=3; wave8-F target is ω≥4).
10. `hFamCond` — powerful ω=3 families `w7FamSlack` under abundance
    (slack≥71 at proper D>47 and `24+2N≤σ(N)`). NOTE: Wiring's unconditional
    `hFam` ∀a,b,c≥2 is false as stated (e.g. `3²5²13²` is deficient), so the
    abundance antecedent is made explicit; `w8_powerful_card_le_three`
    applies it only at abundant `N`. Wiring's `w7_pp_of_family` finite
    `decide` bands are used unchanged.
11. `hPowGe4` — `w7PowGe4`: powerful odd abundant `ω≥4` ⟹ pseudoperfect.

Discharged in this file (not hypotheses): `hdup`/`hbase` (Wiring, reused),
Rmax71 D≤276 (Cap276), Rmid71* k1/floor subcases (Rmid71.lean), MID-top range
(TopScale), T4 zone/mixed/tiny/d1top implications (T4/T4Tiny), small-t
implication (TinyLeaves), PRES6/PRES18 ω≤2 (Pres), lemma42_re shape adapter.
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-! ## 0. Common notation/helpers -/

/-- Excess of `Mq` in Assembly ℤ-form. -/
def w8EInt (M q : ℕ) : ℤ := 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M

/-- Excess as a natural (admissible pairs have `0 < w8EInt`). -/
def w8ENat (M q : ℕ) : ℕ := (w8EInt M q).toNat

/-- Prime odd `q` is `≥3`. -/
theorem w8_prime_ge_three {q : ℕ} (hq : q.Prime) (hqodd : Odd q) : 3 ≤ q := by
  obtain ⟨k, hk⟩ := hqodd
  have h2 := hq.two_le
  omega

/-- `E ≥ 0` cast form: the natural excess casts back to the ℤ excess. -/
theorem w8ENat_cast {M q : ℕ} (hadm : w606Adm M q) :
    ((w8ENat M q : ℕ) : ℤ) = w8EInt M q :=
  Int.toNat_of_nonneg (w606_excess_pos_of_adm hadm).le

/-- `2M = E + (q+1)·d` algebra (any prime `q ∤ M`). -/
theorem w8_twoM_eq {M q : ℕ} {c : ℤ} (hE : w8EInt M q = c) :
    2 * (M : ℤ) = c + ((q : ℤ) + 1) * deficiency M := by
  unfold w8EInt at hE
  linarith

/-- Excess represented in `Σ(proper Mq)` ⟹ pseudoperfect (nat form). -/
theorem w8_pp_of_ENat_mem {M q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hadm : w606Adm M q) (hmem : w8ENat M q ∈ Sumset (M * q).properDivisors) :
    Pseudoperfect (M * q) := by
  apply w606_pp_of_mem_excess _ hmem
  have hcast := w8ENat_cast hadm
  have heq := excessInt_eq hq hqn
  unfold w8EInt at hcast
  linarith

/-! ## 1. Lemma42 adapter: `w606Lemma42RE` is binder-identical to current `lemma42_re` -/

/-- Current `Lemma42.lean` `lemma42_re` statement as an explicit ∀-prop
(lines 160–163: `hm : 0<m`, `hm3 : 3≤m`, `hq : Prime (2m−1)`, `hdef`, `hM`,
`hM3`, `hde`, `h1`, `h2`). Compared with Discharge's `w606Lemma42RE`
(Discharge.lean:440–443): binder order and hypotheses are identical,
including `hq` (prime) and `hm3`. -/
def w8Lemma42Current : Prop :=
  ∀ M r m : ℕ, QuasiMiss M r m → 0 < m → 3 ≤ m → Nat.Prime (2 * m - 1) →
    0 ≤ deficiency M → Odd M → (3 : ℕ) ∣ M → Even (deficiency M) →
    ¬ (3 : ℕ) ∣ m → ¬ (3 : ℕ) ∣ Int.toNat (deficiency M) → 13 ≤ r

/-- **Adapter**: Discharge's `w606Lemma42RE` replica and the current
`lemma42_re` ∀-form are the same proposition (no hypothesis added/removed;
`hq` prime is present in both). The integrated open theorem `lemma42_re`
is never applied. -/
theorem w8_lemma42RE_iff_current : w606Lemma42RE ↔ w8Lemma42Current :=
  ⟨fun h => h, fun h => h⟩

/-! ## 2. Base47′ enumeration and exceptional fits -/

/-- Pattern βa over `(3,5,7,11,13,17,19,23)`, caps `(3,2,1,1,1,1,1,1)`:
`min(v_p,c_p) = (1,0,1,1,1,1,0,0)` (wave7_02 §4). -/
def w8BetaA (M : ℕ) : Prop :=
  min (M.factorization 3) 3 = 1 ∧ min (M.factorization 5) 2 = 0 ∧
    min (M.factorization 7) 1 = 1 ∧ min (M.factorization 11) 1 = 1 ∧
    min (M.factorization 13) 1 = 1 ∧ min (M.factorization 17) 1 = 1 ∧
    min (M.factorization 19) 1 = 0 ∧ min (M.factorization 23) 1 = 0

/-- Pattern βb: `min(v_p,c_p) = (3,0,0,1,0,1,1,1)` (wave7_02 §4). -/
def w8BetaB (M : ℕ) : Prop :=
  min (M.factorization 3) 3 = 3 ∧ min (M.factorization 5) 2 = 0 ∧
    min (M.factorization 7) 1 = 0 ∧ min (M.factorization 11) 1 = 1 ∧
    min (M.factorization 13) 1 = 0 ∧ min (M.factorization 17) 1 = 1 ∧
    min (M.factorization 19) 1 = 1 ∧ min (M.factorization 23) 1 = 1

/-- Band_K on the B47 batch of `N`. -/
def w8BandK (N K : ℕ) : Prop :=
  Set.Icc K ((∑ d ∈ w606B47 N, d) - K) ⊆ Sumset (w606B47 N)

/-- **(H1) Base47′ pattern enumeration** (wave7_02 §5, finite part proved
there by enumeration + Lean `decide` on the exceptional lists; here it is
the named hypothesis). The `2K+46 ≤ W0` clauses are the band-K extension
side conditions (necessary cases have `W0 ≥ 100`). -/
def w8BaseEnum : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M →
    (w8BandK (M * q) 24 ∧ 2 * 24 + 46 ≤ ∑ d ∈ w606B47 (M * q), d ∧ 24 ≤ M * q) ∨
    (w8BetaA M ∧ w8BandK (M * q) 27 ∧ 2 * 27 + 46 ≤ ∑ d ∈ w606B47 (M * q), d) ∨
    (w8BetaB M ∧ q = 29 ∧ w8BandK (M * q) 26 ∧
      2 * 26 + 46 ≤ ∑ d ∈ w606B47 (M * q), d)

/-- **(H2) Exceptional fits Fit₂₇/Fit₂₆** (wave7_02 §6–7): βa completions get
`slack_{Mq} ≥ 77` (=2·27+23) at every proper `D>47` and excess ≥27; βb gets
`≥75` and excess ≥26. D≤276 is script-verified (raw Ψ′−2D ≥94/92, wave7_02
§6a); D>276 general completions are the wave8-G residual. -/
def w8FitExc : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    (∀ D ∈ (M * q).properDivisors, 47 < D → (77 : ℤ) ≤ slack (M * q) D) ∧
      27 ≤ M * q ∧ 27 + 2 * (M * q) ≤ sigma (M * q)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    (∀ D ∈ (M * q).properDivisors, 47 < D → (75 : ℤ) ≤ slack (M * q) D) ∧
      26 ≤ M * q ∧ 26 + 2 * (M * q) ≤ sigma (M * q))

/-! ## 3. General-K band (variable-K′ repair, wave7_02 §6) -/

/-- **Band at arbitrary `K`**: batch `S0 ⊆ properDivisors N`, elements `≤47`,
`2K+46 ≤ ∑S0`, `[K, W0−K] ⊆ Σ(S0)`, and `slack N D ≥ 2K+23` at every proper
`D>47` give `[K, cap N−K] ⊆ Σ(proper)`. (K=24 case is Wiring's `w7_band24`.) -/
theorem w8_bandK {N K : ℕ} {S0 : Finset ℕ} (hN : N ≠ 0)
    (hS0sub : S0 ⊆ N.properDivisors)
    (hS0le : ∀ s ∈ S0, s ≤ 47)
    (hW : 2 * K + 46 ≤ ∑ s ∈ S0, s)
    (hbase : Set.Icc K ((∑ s ∈ S0, s) - K) ⊆ Sumset S0)
    (hfitK : ∀ D ∈ N.properDivisors, 47 < D → (2 * (K : ℤ) + 23 ≤ slack N D)) :
    Set.Icc K (cap N - K) ⊆ Sumset N.properDivisors := by
  have hfit : ∀ (l1 l2 : List ℕ) (d : ℕ),
      (N.properDivisors \ S0).sort (· ≤ ·) = l1 ++ d :: l2 →
      d + 2 * K ≤ (∑ x ∈ S0, x) + l1.sum + 1 := by
    intro l1 l2 d hsplit
    have hdR : d ∈ N.properDivisors \ S0 := by
      have hdmem : d ∈ (N.properDivisors \ S0).sort (· ≤ ·) := by
        rw [hsplit]; simp
      exact (Finset.mem_sort (· ≤ ·)).mp hdmem
    have hdprop : d ∈ N.properDivisors := (Finset.mem_sdiff.mp hdR).1
    have hddvd : d ∣ N := (Nat.mem_properDivisors.mp hdprop).1
    by_cases hd47 : 47 < d
    · have h71 := hfitK d hdprop hd47
      have hiff := (slack_ge_iff_Psi_ge (N := N) (D := d) (K := K) hddvd hN).mp h71
      have hpre := w7_prefix_sum_eq_Psi hN hS0sub hsplit
        (fun s hs => lt_of_le_of_lt (hS0le s hs) hd47)
      omega
    · omega
  have hext := coverage_list_of_prefix_fit (S0 := S0) (K := K)
    (W0 := ∑ x ∈ S0, x) hbase
    ((N.properDivisors \ S0).sort (· ≤ ·)) (Finset.sort_nodup _ _)
    (by
      intro d hd
      have hdR : d ∈ N.properDivisors \ S0 :=
        (Finset.mem_sort (· ≤ ·)).mp hd
      exact (Finset.mem_sdiff.mp hdR).2)
    hfit
  have hsumR : ((N.properDivisors \ S0).sort (· ≤ ·)).sum
      = ∑ e ∈ N.properDivisors \ S0, e := by
    rw [list_sum_eq_sum_toFinset (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hcap : cap N = (∑ s ∈ S0, s)
      + ∑ e ∈ N.properDivisors \ S0, e := by
    have h := Finset.sum_sdiff (f := fun x : ℕ => x) hS0sub
    rw [sum_properDivisors] at h
    omega
  have htop : ((∑ s ∈ S0, s) - K)
      + ((N.properDivisors \ S0).sort (· ≤ ·)).sum = cap N - K := by
    omega
  rw [htop] at hext
  have hfin : S0
      ∪ ((N.properDivisors \ S0).sort (· ≤ ·)).toFinset
      = N.properDivisors := by
    rw [Finset.sort_toFinset]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hxB | ⟨hxP, _⟩)
      · exact hS0sub hxB
      · exact hxP
    · intro hxP
      by_cases hxB : x ∈ S0
      · exact Or.inl hxB
      · exact Or.inr ⟨hxP, hxB⟩
  rwa [hfin] at hext

/-- Pseudoperfect + excess representation at band width `K`. -/
theorem w8_excessRepr_of_bandK {N K : ℕ} (_hN : N ≠ 0)
    (hband : Set.Icc K (cap N - K) ⊆ Sumset N.properDivisors)
    (hKN : K ≤ N) (hE : K + 2 * N ≤ sigma N) :
    ExcessReprN N := by
  have hpp : Pseudoperfect N := pseudoperfect_of_band hband hKN (by omega) hE
  exact w606_excessReprN_of_pseudoperfect hpp

/-! ## 4. T2a fit trio: Rmax71 (Ψ′ form, D>276 residual), Rmid71*, margin47 -/

/-- **(H3) T2a fit residual**, three components:
* (Rmax71, Ψ′≥2D+47 form matching `w508_Psi_ge_twoD_add_47_lift` conclusion)
  for `276 < D < q` — the D≤276 slice is discharged in `w8_rmax71star`
  from integrated Cap276;
* (Rmid71*) e>47 form (wave7_01 corrected range);
* Discharge q-branch margin47 (`w606Margin47`). -/
def w8FitMain : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → ∀ D : ℕ, D ∣ M → 47 < D → D < q →
    276 < D → 2 * (D : ℤ) + 47 ≤ (Psi M (D + 1) : ℤ)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → ∀ e : ℕ, e ∣ M → q ≤ e → e ≤ M →
    47 < e → (71 : ℤ) ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w606Margin47 M q)

/-- **Rmax71 star discharged modulo D>276**: `slack M D ≥ 71` for `47<D<q`.
D≤276 is integrated `Cap276.w7_slack71_of_le_276`; D>276 is H3.1. -/
theorem w8_rmax71star (hFit : w8FitMain) {M q D : ℕ} (hadm : w606Adm M q)
    (hpmax : w606PmaxLE23 M) (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q) :
    (71 : ℤ) ≤ slack M D := by
  have hadm' := hadm
  obtain ⟨hq, _hqn, _hqodd, hM0, hM, _hdef, hIlo, _hIhi⟩ := hadm'
  by_cases h276 : D ≤ 276
  · exact w7_slack71_of_le_276 (Nat.ne_of_gt hM0) hM hpmax hD h276 h47 hDq hIlo
  · have hPsi := hFit.1 M q hadm hpmax D hD h47 hDq (by omega)
    unfold slack
    linarith

/-- **Rmid71\* k1 subcase from margin47 on M** (integrated `Rmid71` lemma):
`Psi M q ≥ q+47` and `e/q = 1` give the star bound at `e`. -/
theorem w8_rmid71star_k1 {M q e : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (he : e ∣ M) (hge : q ≤ e) (hk1 : e / q = 1)
    (hmargin : q + 47 ≤ Psi M q) :
    (71 : ℤ) ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) :=
  rmid71_of_margin47_k1 hM hq he hge hk1 hmargin

/-- **Rmid71\* floor≥2 subcase** (integrated `Rmid71` lemma): if
`2 ≤ e/q`, `e/q ∣ M` and `47 ≤ Psi M q`, the star bound holds at `e`. -/
theorem w8_rmid71star_floor {M q e : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (he : e ∣ M) (hge : q ≤ e) (hk2 : 2 ≤ e / q) (hk : e / q ∣ M)
    (hS : 47 ≤ Psi M q) :
    (71 : ℤ) ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) :=
  rmid71_of_floor_dvd hM hq he hge hk2 hk hS

/-- **Fit71 at every proper `D>47` of `Mq`** (T2a interleave, star forms):
M-branch via Rmax71\*/Rmid71\*, q-branch via margin47 (`w606_slack71_qbranch`). -/
theorem w8_slack71_of_T2a (hFit : w8FitMain) {M q D : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hDprop : D ∈ (M * q).properDivisors) (hD47 : 47 < D) :
    (71 : ℤ) ≤ slack (M * q) D := by
  have hadm' := hadm
  obtain ⟨hq, hqn, _hqodd, hM0, _hM, _hdef, _hIlo, _hIhi⟩ := hadm'
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  obtain ⟨hDdvd, hDlt⟩ := Nat.mem_properDivisors.mp hDprop
  rcases dvd_mul_prime_split hq hqn hDdvd with hDM | ⟨e, heM, rfl⟩
  · by_cases hDq : D < q
    · rw [slack_mul_prime_of_lt hq hqn hM hDq]
      exact w8_rmax71star hFit hadm hpmax hDM hD47 hDq
    · have hge : q ≤ D := by omega
      have hle : D ≤ M := Nat.le_of_dvd hM0 hDM
      have h := hFit.2.1 M q hadm hpmax D hDM hge hle hD47
      rw [fit_Mbranch (e := D) (K := 24) hq hqn hM]
      exact h
  · have heMlt : e < M := by
      by_contra hge
      have hge2 : M ≤ e := by omega
      have h1 : q * M ≤ q * e := Nat.mul_le_mul_left q hge2
      rw [Nat.mul_comm M q] at hDlt
      omega
    exact w606_slack71_qbranch hq hqn hM0 heM heMlt hD47
      (hFit.2.2 M q hadm hpmax)

/-! ## 5. hRegimeI discharge (variable K′ assembly) -/

/-- **hRegimeI from H1+H2+H3+H4**: Assembly's `hRegimeI` ∀-shape.
Case split: `¬pmax≤23` → H4 (T2b); band₂₄ → K=24 fit71; βa → K=27 fit77;
βb → K=26 fit75. -/
theorem w8_hRegimeI (hBaseEnum : w8BaseEnum) (hFitExc : w8FitExc)
    (hFit : w8FitMain)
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
  have hadm : w606Adm M q := ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩
  have hN0 : M * q ≠ 0 := mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
  by_cases hpmax : w606PmaxLE23 M
  · rcases hBaseEnum M q hadm hpmax with h24 | h27 | h26
    · obtain ⟨hband24, hW24, h24N⟩ := h24
      have hband := w8_bandK hN0 (Finset.filter_subset _ _)
        (fun s hs => (Finset.mem_filter.mp hs).2) hW24 hband24
        (fun D hD h47 => by
          have h := w8_slack71_of_T2a hFit hadm hpmax hD h47
          norm_num at h ⊢; exact h)
      have hnat : 24 + 2 * (M * q) ≤ sigma (M * q) := by
        have heq := excessInt_eq hq hqn
        have hz : (24 : ℤ) + 2 * ((M * q : ℕ) : ℤ) ≤ (sigma (M * q) : ℤ) := by
          linarith [hE24, heq]
        have hz' : ((24 + 2 * (M * q) : ℕ) : ℤ) ≤ ((sigma (M * q) : ℕ) : ℤ) := by
          push_cast
          push_cast at hz
          exact hz
        exact_mod_cast hz'
      exact w8_excessRepr_of_bandK hN0 hband h24N hnat
    · obtain ⟨hBetaA, hband27, hW27⟩ := h27
      obtain ⟨hfit77, h27N, hE27⟩ := hFitExc.1 M q hadm hpmax hBetaA
      have hband := w8_bandK hN0 (Finset.filter_subset _ _)
        (fun s hs => (Finset.mem_filter.mp hs).2) hW27 hband27
        (fun D hD h47 => by
          have h := hfit77 D hD h47
          norm_num at h ⊢; exact h)
      exact w8_excessRepr_of_bandK hN0 hband h27N hE27
    · obtain ⟨hBetaB, _hq29, hband26, hW26⟩ := h26
      obtain ⟨hfit75, h26N, hE26⟩ := hFitExc.2 M q hadm hpmax hBetaB
      have hband := w8_bandK hN0 (Finset.filter_subset _ _)
        (fun s hs => (Finset.mem_filter.mp hs).2) hW26 hband26
        (fun D hD h47 => by
          have h := hfit75 D hD h47
          norm_num at h ⊢; exact h)
      exact w8_excessRepr_of_bandK hN0 hband h26N hE26
  · exact hT2b M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRI hpmax hE24

/-! ## 6. Centre via TopJ bridge data -/

/-- **GENDend** (`M = U·p^α`, `p > σ(U)+1` last prime): the σ-gap-at-end
configuration in which `A ≤ pmax` emergence provably fails (digitwise
Minkowski argument, wave13#03 Thm B1/F1; `GendCentre.lean` gap lemmas).
Moved here from `GendCentre.lean` (wave14 surgery stage 2) so the capstone
can reference the repaired H5 without an import cycle. -/
def w13GENDend (M : ℕ) : Prop :=
  ∃ U p α : ℕ, M = U * p ^ α ∧ 1 ≤ α ∧ p.Prime ∧ Nat.Coprime U p ∧
    Odd U ∧ sigma U + 1 < p ∧ ∀ r : ℕ, r.Prime → r ∣ M → r ≤ p

/-- **Repaired H5-centre** (`w8CentreTopJ` with `¬GENDend` antecedent):
the literal `w8CentreTopJ`/`centre_hypothesis` (ht88 form) is FALSE on
GEND instances with small `q` (conditional on an odd almost-perfect `U`);
under `¬GENDend` the B1 obstruction disappears. -/
def w13CentreTopJ' : Prop :=
  ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
    (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime →
    (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
    88 ≤ cap M - dnat M * q → ¬ w13GENDend M →
    ∃ (A X J PJ PJ1 : ℕ) (S : Finset ℕ),
      M ≠ 0 ∧ (∀ p ∈ S, p.Prime ∧ p ∣ M) ∧
      Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
        ⊆ Sumset (divisorBatchLE M X) ∧
      2 * A ≤ ∑ s ∈ divisorBatchLE M X, s ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ PJ →
        D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1) ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ < D → D ≤ PJ1 →
        (∀ T ∈ S.powersetCard J, (∏ p ∈ T, p) < D) ∧
        D + 2 * A ≤ E S J
          + (∑ T ∈ (S.powersetCard (J + 1)).filter
              (fun T => (∏ p ∈ T, p) ≤ PJ), ∏ p ∈ T, p) + 1) ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ1 < D →
        D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1) ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q

/-- **⚠ FALSE AS STATED (wave17#03, digit criterion):** parametric families
(e.g. `(U,p,q)=(1155,7001,2)`) satisfy every antecedent but `dq ∉ Σ(M)`
(digit0 `= p − Q·σ(U) ∈ (σ(U),p)` is a hole). Do NOT try to discharge this
Prop; the live repair is the mixed-form leaf (`E = s1 + q·s2`, scratch
`wave17_03_genddirect.lean`, pending integration at H5-target time).
Kept verbatim because `H5Restructure.w14_no_odd_weird_of_H5'` references it.

**GEND direct branch** (R-C, original intent): for GEND instances with
`dq ≤ cap`, the Main-Lemma leaf needs the point membership `dq ∈ Σ(M)`
(then the complement trick closes `Mq`); centre cannot work (F1/F2). -/
def w13GENDdirect : Prop :=
  ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M → q.Prime →
    (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M → w13GENDend M →
    dnat M * q ∈ Sumset M.properDivisors

/-- **(H5) Centre TopJ data**: for every centre-antecedent pair, ∃ data
`A X J PJ PJ1 S` with seed (Hseed), `2A≤∑B1(X)` (H-X size), MID-top range
(hsmall, D≤PJ), bridge range (hbridge, PJ<D≤PJ1), chain range (hchain,
D>PJ1), and size bounds — exactly the hypotheses of
`TopJ.centre_of_topScale_growth_J_bridge`. -/
def w8CentreTopJ : Prop :=
  ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
    (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime →
    (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
    88 ≤ cap M - dnat M * q →
    ∃ (A X J PJ PJ1 : ℕ) (S : Finset ℕ),
      M ≠ 0 ∧ (∀ p ∈ S, p.Prime ∧ p ∣ M) ∧
      Set.Icc A ((∑ s ∈ divisorBatchLE M X, s) - A)
        ⊆ Sumset (divisorBatchLE M X) ∧
      2 * A ≤ ∑ s ∈ divisorBatchLE M X, s ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ PJ →
        D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1) ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ < D → D ≤ PJ1 →
        (∀ T ∈ S.powersetCard J, (∏ p ∈ T, p) < D) ∧
        D + 2 * A ≤ E S J
          + (∑ T ∈ (S.powersetCard (J + 1)).filter
              (fun T => (∏ p ∈ T, p) ≤ PJ), ∏ p ∈ T, p) + 1) ∧
      (∀ D ∈ M.properDivisors \ divisorBatchLE M X, PJ1 < D →
        D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1) ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q

/-- **MID-top range discharged** from the TopScale top condition
`PJ + 2A ≤ ∑B1(X) + 1` (integrated `psiStarGrowth_of_le_top`). -/
theorem w8_small_of_top {M X A PJ : ℕ}
    (hTop : PJ + 2 * A ≤ (∑ s ∈ divisorBatchLE M X, s) + 1) :
    ∀ D ∈ M.properDivisors \ divisorBatchLE M X, D ≤ PJ →
      D + 2 * A ≤ PsiStar M (divisorBatchLE M X) D + 1 := by
  intro D hD hle
  have hDM : D < M :=
    (Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp hD).1).2
  exact psiStarGrowth_of_le_top (divisorBatchLE_subset M X) hDM hle hTop

/-- **Centre adapter**: H5 data ⟹ `Regime2.centre_hypothesis` ∀-form
(`w606CentreRegime2`), via `centre_of_topScale_growth_J_bridge`. -/
theorem w8_centreRegime2_of_topJ (hC : w8CentreTopJ) : w606CentreRegime2 := by
  intro M q h1M hOdd hdef hpmin hq hIlo hdqcap ht88
  obtain ⟨A, X, J, PJ, PJ1, S, hM0, hS, hseed, hA2, hsmall, hbridge, hchain,
    hsize1, hsize2⟩ :=
    hC M q h1M hOdd hdef hpmin hq hIlo hdqcap ht88
  exact centre_of_topScale_growth_J_bridge hM0 hS hseed hA2 hsmall hbridge
    hchain hsize1 hsize2 hdqcap

/-! ## 7. Regime-II leaves: T4 characterisation and small-t presence -/

/-- **(H6) T4 characterisation residual**: in the `E<M` leaf, one of:
centre-interval of `M` covers `E_nat` (zone1), tiny prime-presence
(tiny_char), or d1top prime-presence (d1top_prime_char). -/
def w8T4Char : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M → w8EInt M q < (M : ℤ) →
    (∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ w8ENat M q ∧ w8ENat M q ≤ cap M - A) ∨
    (w8ENat M q < 841 ∧ w8ENat M q < q ∧ w8ENat M q < M ∧
      (w8ENat M q ∈ Sumset M.primeFactors ∨
        w8ENat M q - 1 ∈ Sumset M.primeFactors)) ∨
    (sigma M = 2 * M - 1 ∧ M < q ∧ q < 2 * M - 1 ∧ q - M < 841 ∧
      ((q - M) ∈ Sumset M.primeFactors ∨
        (q - M) - 1 ∈ Sumset M.primeFactors)) ∨
    (∃ A s1 s2 : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      s1 ∈ Set.Icc A (cap M - A) ∧ s2 ∈ Set.Icc A (cap M - A) ∧
      w8ENat M q = s1 + q * s2) ∨
    (w8ENat M q ≤ cap M ∧ cap M - w8ENat M q < 841 ∧ w8ENat M q < M ∧
      (cap M - w8ENat M q ∈ Sumset M.primeFactors ∨
        cap M - w8ENat M q - 1 ∈ Sumset M.primeFactors))

/-- **General-d sliver membership** (transplanted from `T4Char.lean`
`w12_04_mem_of_gensliver`, wave12#04): prime presence at `cap − E`
implies `E ∈ Σ((M*q).properDivisors)` by complementation in `Σ(M)`. -/
theorem w8_mem_of_gensliver {M q E : ℕ} (hMpos : 0 < M) (hqpos : 0 < q)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hEcap : E ≤ cap M) (hcapM : cap M < M) (hj841 : cap M - E < 841)
    (hpres : cap M - E ∈ Sumset M.primeFactors ∨
      cap M - E - 1 ∈ Sumset M.primeFactors) :
    E ∈ Sumset (M * q).properDivisors := by
  have hjM : cap M - E < M := by omega
  have hjmem : cap M - E ∈ Sumset M.properDivisors := by
    by_cases hj0 : cap M - E = 0
    · rw [hj0]
      exact Sumset.zero _
    · exact (small_char_M hMpos (by omega) hj841 hjM hpmin).mpr hpres
  have hEmem : E ∈ Sumset M.properDivisors := by
    have hiff := (Sumset.compl_iff (S := M.properDivisors) (t := E)
      (by rw [sum_properDivisors]; exact hEcap))
    apply hiff.mpr
    rwa [sum_properDivisors]
  exact Sumset.mono (properDivisors_subset_mul hqpos) hEmem

/-- **hT4 adapter**: H6 ⟹ Assembly `hT4` ∀-shape, via integrated
`zone1` / `tiny_char` / `d1top_prime_char`. -/
theorem w8_hT4_of_char (hT4 : w8T4Char) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M < (M : ℤ) →
      Pseudoperfect (M * q) := by
  intro M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRII hElt
  have hadm : w606Adm M q := ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩
  have hEge1 : 1 ≤ w8ENat M q := by
    have hpos := w606_excess_pos_of_adm hadm
    have hcast := w8ENat_cast hadm
    have h1 : (1 : ℤ) ≤ ((w8ENat M q : ℕ) : ℤ) := by
      rw [hcast]; unfold w8EInt at hpos ⊢; omega
    exact_mod_cast h1
  rcases hT4 M q hadm hRII hElt with hzone | htiny | hd1 | htop | hsliver
  · obtain ⟨A, hc, hA1, hA2⟩ := hzone
    have hmem : w8ENat M q ∈ Sumset (M * q).properDivisors :=
      zone1 hq.pos hc ⟨hA1, hA2⟩
    exact w8_pp_of_ENat_mem hq hqn hadm hmem
  · obtain ⟨h841, hEq, hEM, hpres⟩ := htiny
    have hmem : w8ENat M q ∈ Sumset (M * q).properDivisors :=
      (tiny_char hM0 hq hEge1 h841 hEq hEM hRII).mpr hpres
    exact w8_pp_of_ENat_mem hq hqn hadm hmem
  · obtain ⟨hσ, hMq, hq1t, hj841, hpres⟩ := hd1
    have hmem : (2 * M - q - 1) ∈ Sumset (M * q).properDivisors :=
      (d1top_prime_char hM0 hσ hq hqn hMq hq1t hj841 hRII).mpr hpres
    have hEeq : w8ENat M q = 2 * M - q - 1 := by
      have hdef1 : deficiency M = 1 := by
        unfold deficiency
        have hσZ : ((sigma M : ℕ) : ℤ) = 2 * (M : ℤ) - 1 := by
          rw [hσ]
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        linarith
      have hcast := w8ENat_cast hadm
      have hright : ((2 * M - q - 1 : ℕ) : ℤ) = w8EInt M q := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        unfold w8EInt
        rw [hdef1]
        ring
      have h2 : ((w8ENat M q : ℕ) : ℤ) = ((2 * M - q - 1 : ℕ) : ℤ) := by
        rw [hcast, hright]
      exact_mod_cast h2
    rw [← hEeq] at hmem
    exact w8_pp_of_ENat_mem hq hqn hadm hmem
  · obtain ⟨A, s1, s2, hc, hs1, hs2, hEeq⟩ := htop
    have hmem : w8ENat M q ∈ Sumset (M * q).properDivisors :=
      top_mixed hq.pos hqn hM0 hc hs1 hs2 hEeq
    exact w8_pp_of_ENat_mem hq hqn hadm hmem
  · obtain ⟨hEcap, hj841, hEM, hpres⟩ := hsliver
    have hcapM : cap M < M := by
      have hσlt : sigma M < 2 * M := by
        have h1 : (sigma M : ℤ) < 2 * (M : ℤ) := by
          have hd := hdef
          unfold deficiency at hd
          linarith
        exact_mod_cast h1
      unfold cap
      omega
    have hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p := hRII
    exact w8_pp_of_ENat_mem hq hqn hadm
      (w8_mem_of_gensliver hM0 hq.pos hpmin hEcap hcapM hj841 hpres)

/-- **(H7) Small-t prime-presence residual** (Regime-II, `E≥M`, `t<88`):
`t = 0`, or `1≤t<M` and `t`/`t−1` is a prime-factor subset sum. -/
def w8SmallTPres : Prop :=
  ∀ M q : ℕ, w606Adm M q → RegimeII M →
    (M : ℤ) ≤ w8EInt M q → cap M - dnat M * q < 88 →
    cap M - dnat M * q = 0 ∨
      (1 ≤ cap M - dnat M * q ∧ cap M - dnat M * q < M ∧
        (cap M - dnat M * q ∈ Sumset M.primeFactors ∨
          cap M - dnat M * q - 1 ∈ Sumset M.primeFactors))

/-- `E≥M` forces `dnat·q ≤ cap` (Lemma 4, ℤ form). -/
theorem w8_dq_le_cap_of_EgeM {M q : ℕ} (hdef : 0 < deficiency M)
    (hEge : (M : ℤ) ≤ w8EInt M q) : dnat M * q ≤ cap M := by
  have hdZ : (dnat M : ℤ) = deficiency M := dnat_cast M hdef
  have hcapZ : ((cap M : ℕ) : ℤ) = (M : ℤ) - deficiency M := by
    unfold cap deficiency
    rw [Nat.cast_sub (sigma_ge_self M)]
    push_cast
    ring
  have hleZ : ((dnat M * q : ℕ) : ℤ) ≤ ((cap M : ℕ) : ℤ) := by
    rw [hcapZ]
    have h1 : ((dnat M * q : ℕ) : ℤ) = deficiency M * (q : ℤ) := by
      push_cast
      rw [hdZ]
    rw [h1]
    unfold w8EInt at hEge
    linarith
  exact_mod_cast hleZ

/-- **hSmallT adapter**: H7 ⟹ Assembly `hSmallT` ∀-shape, via integrated
`pseudoperfect_Mq_of_small_t` (t=0) and
`pseudoperfect_Mq_of_small_t_prime` (t≥1). -/
theorem w8_hSmallT_of_pres (hS : w8SmallTPres) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 → RegimeII M →
      (M : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      cap M - dnat M * q < 88 → Pseudoperfect (M * q) := by
  intro M q hq hqn hqodd hM0 hM hdef hIlo hIhi hRII hEge ht88
  have hadm : w606Adm M q := ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, hIhi⟩
  have hEge' : (M : ℤ) ≤ w8EInt M q := hEge
  have hdqcap : dnat M * q ≤ cap M := w8_dq_le_cap_of_EgeM hdef hEge'
  rcases hS M q hadm hRII hEge' ht88 with ht0 | ⟨ht1, htM, hpres⟩
  · exact pseudoperfect_Mq_of_small_t hq hqn hM0 hdef hdqcap ht0
      ⟨∅, Finset.empty_subset _, by simp⟩
  · exact pseudoperfect_Mq_of_small_t_prime hq hqn hM0 hdef hdqcap rfl ht1
      ht88 htM hRII hpres

/-! ## 8. Tiny leaves: ω≤2 PRES discharge (Pres.lean), ω≥3 residual -/

/-- Ordered form for odd `N` with `ω(N) ≤ 2`: `1`, `p^a`, or `p^a·s^b`. -/
theorem w8_card_le_two_form {N : ℕ} (hN0 : N ≠ 0) (hOdd : Odd N)
    (hcard : N.primeFactors.card ≤ 2) :
    N = 1 ∨ (∃ p a : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 ≤ a ∧ N = p ^ a) ∨
      (∃ p s a b : ℕ, p.Prime ∧ s.Prime ∧ p < s ∧ 3 ≤ p ∧ 1 ≤ a ∧ 1 ≤ b ∧
        N = p ^ a * s ^ b) := by
  have hfactpos : ∀ {z : ℕ}, z ∈ N.primeFactors → 1 ≤ N.factorization z := by
    intro z hz
    have hzsupp : z ∈ N.factorization.support := by
      rw [Nat.support_factorization]
      exact hz
    have hne0 : N.factorization z ≠ 0 := Finsupp.mem_support_iff.mp hzsupp
    omega
  have hcases : N.primeFactors.card = 0 ∨ N.primeFactors.card = 1 ∨
      N.primeFactors.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · left
    have hempty : N.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hN0⟩
    rw [hempty] at hmem
    simp at hmem
  · right; left
    obtain ⟨p, hpPF⟩ := Finset.card_eq_one.mp h1
    have hpS : p ∈ N.primeFactors := by rw [hpPF]; exact Finset.mem_singleton_self p
    obtain ⟨hp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpS
    have hp3 : 3 ≤ p := w7_prime_ge_three_of_odd hp hpdvd hOdd
    refine ⟨p, N.factorization p, hp, hp3, hfactpos hpS, ?_⟩
    have hprod := Nat.prod_primeFactors_pow_factorization hN0
    rw [hpPF, Finset.prod_singleton] at hprod
    exact hprod
  · right; right
    obtain ⟨x, y, hxy, hPF⟩ := Finset.card_eq_two.mp h2
    have hxS : x ∈ N.primeFactors := by rw [hPF]; simp
    have hyS : y ∈ N.primeFactors := by rw [hPF]; simp
    obtain ⟨hx, hxdvd, _⟩ := Nat.mem_primeFactors.mp hxS
    obtain ⟨hy, hydvd, _⟩ := Nat.mem_primeFactors.mp hyS
    have hNf : N = x ^ (N.factorization x) * y ^ (N.factorization y) := by
      have hprod := Nat.prod_primeFactors_pow_factorization hN0
      rw [hPF, Finset.prod_pair hxy] at hprod
      exact hprod
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨x, y, N.factorization x, N.factorization y, hx, hy, hlt,
        w7_prime_ge_three_of_odd hx hxdvd hOdd, hfactpos hxS, hfactpos hyS, hNf⟩
    · exact ⟨y, x, N.factorization y, N.factorization x, hy, hx, hlt,
        w7_prime_ge_three_of_odd hy hydvd hOdd, hfactpos hyS, hfactpos hxS,
        hNf.trans (mul_comm _ _)⟩

/-- `Mq > 5` from `E = 6` (via `2M = 6 + (q+1)d`, `d≥1`, `q≥3`). -/
theorem w8_Mq_gt_five_of_E6 {M q : ℕ} (hdef : 0 < deficiency M)
    (hq3 : 3 ≤ q) (hE : w8EInt M q = 6) : 5 < M * q := by
  have h2M := w8_twoM_eq hE
  have hd1 : (1 : ℤ) ≤ deficiency M := by omega
  have hq3Z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
  have h4 : (4 : ℤ) ≤ ((q : ℤ) + 1) * deficiency M := by
    have h := mul_le_mul (show (4 : ℤ) ≤ (q : ℤ) + 1 by omega) hd1
      (by omega) (by omega)
    simpa using h
  have hM5Z : (5 : ℤ) ≤ (M : ℤ) := by linarith
  have hM5 : 5 ≤ M := by exact_mod_cast hM5Z
  calc 5 < 5 * 3 := by norm_num
    _ ≤ M * q := Nat.mul_le_mul hM5 hq3

/-- `Mq > 17` from `E = 18` (via `2M = 18 + (q+1)d`). -/
theorem w8_Mq_gt_seventeen_of_E18 {M q : ℕ} (hdef : 0 < deficiency M)
    (hq3 : 3 ≤ q) (hE : w8EInt M q = 18) : 17 < M * q := by
  have h2M := w8_twoM_eq hE
  have hd1 : (1 : ℤ) ≤ deficiency M := by omega
  have hq3Z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
  have h4 : (4 : ℤ) ≤ ((q : ℤ) + 1) * deficiency M := by
    have h := mul_le_mul (show (4 : ℤ) ≤ (q : ℤ) + 1 by omega) hd1
      (by omega) (by omega)
    simpa using h
  have hM11Z : (11 : ℤ) ≤ (M : ℤ) := by linarith
  have hM11 : 11 ≤ M := by exact_mod_cast hM11Z
  calc 17 < 11 * 3 := by norm_num
    _ ≤ M * q := Nat.mul_le_mul hM11 hq3

/-- `M = 1` contradicts admissibility (`I(1)=1 ≤ 3/2 ≤ T(q)`). -/
theorem w8_false_of_M_eq_one {M q : ℕ} (hq3 : 3 ≤ q) (hM1 : M = 1)
    (hIlo : (2 * q : ℚ) / (q + 1) < I M) : False := by
  have hσ1 : sigma 1 = 1 := by simp [sigma, Nat.divisors_one]
  have hI1 : I M = 1 := by
    rw [hM1]
    unfold I
    simp [hσ1]
  rw [hI1] at hIlo
  have hT := T_ge_three_half hq3
  linarith

/-- **PRES6 discharge modulo ω≥3**: `E=6 ⟹ 5∣Mq ∧ 5<Mq`. ω≤2 cases are
integrated `Pres.pres6_omega1/2_shape_false`; ω≥3 is the named residual. -/
theorem w8_W6_of_pres
    (hPres6 : ∀ M q : ℕ, w606TinyAdm M q →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 →
      3 ≤ M.primeFactors.card → 5 ∣ M * q) :
    w606W6 := by
  intro M q htiny hE6
  have htiny' := htiny
  obtain ⟨hadm, _hE22⟩ := htiny'
  obtain ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, _hIhi⟩ := hadm
  have hq3 : 3 ≤ q := w8_prime_ge_three hq hqodd
  have hE6' : w8EInt M q = 6 := hE6
  have hgt5 : 5 < M * q := w8_Mq_gt_five_of_E6 hdef hq3 hE6'
  refine ⟨?_, hgt5⟩
  by_contra hnot5
  have h5nM : ¬ (5 : ℕ) ∣ M := fun h5M => hnot5 (dvd_trans h5M (dvd_mul_right M q))
  have hq5 : q ≠ 5 := by
    rintro rfl
    exact hnot5 (dvd_mul_left 5 M)
  have hM0' : M ≠ 0 := Nat.ne_of_gt hM0
  by_cases hcard : M.primeFactors.card ≤ 2
  · rcases w8_card_le_two_form hM0' hM hcard with hM1 | hform | hform
    · exact w8_false_of_M_eq_one hq3 hM1 hIlo
    · obtain ⟨p, a, hp, hp3, _ha, hform⟩ := hform
      have hIlo' : 2 * (q : ℚ) / ((q : ℚ) + 1)
          < (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) := by
        have h := hIlo
        rw [hform] at h
        unfold I at h
        push_cast at h
        exact h
      exact pres6_omega1_shape_false hp hp3 hq hq3 hIlo'
    · obtain ⟨p, s, a, b, hp, hs, hps, hp3, ha, hb, hform⟩ := hform
      have hp5 : p ≠ 5 := by
        rintro rfl
        apply h5nM
        rw [hform]
        exact dvd_trans (dvd_pow_self 5 (by omega)) (dvd_mul_right _ _)
      have hs5 : s ≠ 5 := by
        rintro rfl
        apply h5nM
        rw [hform]
        exact dvd_trans (dvd_pow_self 5 (by omega)) (dvd_mul_left _ _)
      have hqn' : ¬ q ∣ p ^ a * s ^ b := by rw [← hform]; exact hqn
      have hIlo' : 2 * (q : ℚ) / ((q : ℚ) + 1)
          < (sigma (p ^ a * s ^ b) : ℚ) / ((p ^ a * s ^ b : ℕ) : ℚ) := by
        have h := hIlo
        rw [hform] at h
        unfold I at h
        exact h
      exact pres6_omega2_shape_false hp hs hps hp3 hp5 hs5 ha hb hq hq3 hq5
        hqn' hIlo'
  · exact hnot5 (hPres6 M q htiny hE6 (by omega))

/-- **PRES18 discharge modulo ω≥3**: `E=18 ⟹` five-disjunct witness.
ω≤2 cases are integrated `Pres.pres18_omega1/2_shape_false`. -/
theorem w8_W18_of_pres
    (hPres18 : ∀ M q : ℕ, w606TinyAdm M q →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18 →
      3 ≤ M.primeFactors.card → w606W18Disj (M * q)) :
    w606W18 := by
  intro M q htiny hE18
  have htiny' := htiny
  obtain ⟨hadm, _hE22⟩ := htiny'
  obtain ⟨hq, hqn, hqodd, hM0, hM, hdef, hIlo, _hIhi⟩ := hadm
  have hq3 : 3 ≤ q := w8_prime_ge_three hq hqodd
  have hE18' : w8EInt M q = 18 := hE18
  have hgt17 : 17 < M * q := w8_Mq_gt_seventeen_of_E18 hdef hq3 hE18'
  by_contra hnotDisj
  have hM0' : M ≠ 0 := Nat.ne_of_gt hM0
  by_cases hcard : M.primeFactors.card ≤ 2
  · rcases w8_card_le_two_form hM0' hM hcard with hM1 | hform | hform
    · exact w8_false_of_M_eq_one hq3 hM1 hIlo
    · obtain ⟨p, a, hp, hp3, _ha, hform⟩ := hform
      have hIlo' : 2 * (q : ℚ) / ((q : ℚ) + 1)
          < (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) := by
        have h := hIlo
        rw [hform] at h
        unfold I at h
        push_cast at h
        exact h
      exact pres18_omega1_shape_false hp hp3 hq hq3 hIlo'
    · obtain ⟨p, s, a, b, hp, hs, hps, hp3, ha, hb, hform⟩ := hform
      have hqn' : ¬ q ∣ p ^ a * s ^ b := by rw [← hform]; exact hqn
      have hfail : ¬ (17 ∣ p ^ a * s ^ b * q ∨ 15 ∣ p ^ a * s ^ b * q ∨
          (5 ∣ p ^ a * s ^ b * q ∧ 13 ∣ p ^ a * s ^ b * q) ∨
          (7 ∣ p ^ a * s ^ b * q ∧ 11 ∣ p ^ a * s ^ b * q) ∨
          (5 ∣ p ^ a * s ^ b * q ∧ 9 ∣ p ^ a * s ^ b * q)) := by
        intro hplain
        apply hnotDisj
        have hMq : p ^ a * s ^ b * q = M * q := by rw [← hform]
        rw [hMq] at hplain
        rcases hplain with h | h | ⟨h5, h13⟩ | ⟨h7, h11⟩ | ⟨h5, h9⟩
        · exact Or.inl ⟨h, hgt17⟩
        · exact Or.inr (Or.inl ⟨h, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h5, h13, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, h11, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, h9, by omega⟩)))
      have hIlo' : 2 * (q : ℚ) / ((q : ℚ) + 1)
          < (sigma (p ^ a * s ^ b) : ℚ) / ((p ^ a * s ^ b : ℕ) : ℚ) := by
        have h := hIlo
        rw [hform] at h
        unfold I at h
        exact h
      exact pres18_omega2_shape_false hp hs hps hp3 ha hb hq hq3 hqn' hfail hIlo'
  · exact hnotDisj (hPres18 M q htiny hE18 (by omega))

/-- **(H9) Tiny residual**: Discharge leaves T0a/T0b/T0c/T6/T7 plus
PRES6/PRES18 at `ω(M) ≥ 3` (ω≤2 discharged above from `Pres.lean`). -/
def w8TinyResidual : Prop :=
  w606T0a ∧ w606T0b ∧ w606T0c ∧ w606T6 ∧ w606T7Square ∧
  (∀ M q : ℕ, w606TinyAdm M q →
    2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 →
    3 ≤ M.primeFactors.card → 5 ∣ M * q) ∧
  (∀ M q : ℕ, w606TinyAdm M q →
    2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18 →
    3 ≤ M.primeFactors.card → w606W18Disj (M * q))

/-- **htiny adapter**: H8 (lemma42_re) + H9 ⟹ Assembly `htiny` ∀-shape,
via Discharge's `w606_htiny_of_lemma42re_and_witnesses` skeleton
(L2 classification + TinyLeaves/Assembly representability). -/
theorem w8_htiny_of_residual (h42 : w606Lemma42RE) (hT : w8TinyResidual) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M ≤ 22 →
      Pseudoperfect (M * q) :=
  w606_htiny_of_lemma42re_and_witnesses h42
    (w8_W6_of_pres hT.2.2.2.2.2.1) (w8_W18_of_pres hT.2.2.2.2.2.2)
    hT.2.2.2.2.1 hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1

/-! ## 9. Powerful families: w7FamSlack under abundance (w7FamSlack fix) -/

/-- **(H10) Family slack under abundance**: for `N = 3^a·5^b·r^c`
(`a,b,c≥2`, `r∈{7,11,13}`) abundant, `slack N ≥ 71` at all proper `D>47`
and `24+2N≤σ(N)`. (Wiring's unconditional `hFam` is false without the
abundance antecedent: `3²5²13²` is deficient.) -/
def w8FamCond : Prop :=
  ∀ a b c r : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → (r = 7 ∨ r = 11 ∨ r = 13) →
    (2 * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℤ)) <
      (sigma (3 ^ a * 5 ^ b * r ^ c) : ℤ) →
    (∀ D ∈ (3 ^ a * 5 ^ b * r ^ c).properDivisors, 47 < D →
      (71 : ℤ) ≤ slack (3 ^ a * 5 ^ b * r ^ c) D) ∧
    24 + 2 * (3 ^ a * 5 ^ b * r ^ c) ≤ sigma (3 ^ a * 5 ^ b * r ^ c)

/-- Powerful + `ω ≤ 3` + abundant ⟹ pseudoperfect, modulo H10.
(Adaptation of Wiring's `w7_powerful_card_le_three` with the abundance
antecedent made explicit; finite `decide` bands are Wiring's
`w7_pp_of_family`.) -/
theorem w8_powerful_card_le_three (hFam : w8FamCond)
    (N : ℕ) (hOdd : Odd N) (hab : (2 * (N : ℤ)) < (sigma N : ℤ))
    (hpowN : w7Powerful N) (hcard : N.primeFactors.card ≤ 3) :
    Pseudoperfect N := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp [sigma] at hab
  by_cases h3 : N.primeFactors.card = 3
  · obtain ⟨p, q, r, a, b, c, hp, hq, hr, hpq, hqr, hp3, ha1, hb1, hc1, hNf⟩ :=
      w7_card_three_form hN0 hOdd h3
    subst hNf
    obtain ⟨hp3eq, hq5eq, hr13⟩ := w7_lock hp hq hr hpq hqr hp3 hab
    subst hp3eq
    subst hq5eq
    have hr789 : r = 7 ∨ r = 11 ∨ r = 13 := by
      interval_cases r <;> norm_num at hr <;> norm_num
    obtain ⟨ha2, hb2, hc2⟩ := w7_exp_ge_two_of_powerful ha1 hb1 hc1 hr789 hpowN
    obtain ⟨hslack1, hslack2⟩ := hFam a b c r ha2 hb2 hc2 hr789 hab
    exact w7_pp_of_family ha2 hb2 hc2 hr789 ⟨hslack1, hslack2⟩
  · exfalso
    exact w7_not_abundant_card_le_two hN0 hOdd (by omega) hab

/-- Powerful odd abundant ⟹ pseudoperfect, from H10 + H11 (`w7PowGe4`). -/
theorem w8_powerful_all (hFam : w8FamCond) (hge4 : w7PowGe4) :
    ∀ (N : ℕ), Odd N → (2 * (N : ℤ)) < (sigma N : ℤ) →
      w7Powerful N → Pseudoperfect N := by
  intro N hOdd hab hpowN
  by_cases hcard : N.primeFactors.card ≤ 3
  · exact w8_powerful_card_le_three hFam N hOdd hab hpowN hcard
  · exact hge4 N hOdd hab hpowN (by omega)

/-! ## 10. Capstone v2 -/

/-- **Main Lemma v2**: H1–H9 ⟹ odd-`q` Main Lemma (Assembly shape). -/
theorem w8_main_lemma_of_all
    (hBaseEnum : w8BaseEnum) (hFitExc : w8FitExc) (hFit : w8FitMain)
    (hT2b : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → ¬ w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q))
    (hCentreTopJ : w8CentreTopJ)
    (hT4Char : w8T4Char) (hSmallTPres : w8SmallTPres)
    (hL42 : w606Lemma42RE) (hTinyRes : w8TinyResidual) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q) :=
  w606_main_lemma_of_regimes_with_regime2_centre
    (w8_hRegimeI hBaseEnum hFitExc hFit hT2b)
    (w8_centreRegime2_of_topJ hCentreTopJ)
    (w8_hT4_of_char hT4Char)
    (w8_hSmallT_of_pres hSmallTPres)
    (w8_htiny_of_residual hL42 hTinyRes)

/-- **Capstone v2: no odd weird number**, modulo the 11-hypothesis ledger
H1–H11 (see header). Conclusion matches `Main.no_odd_weird` shape. -/
theorem w8_no_odd_weird_of_all
    (hBaseEnum : w8BaseEnum) (hFitExc : w8FitExc) (hFit : w8FitMain)
    (hT2b : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → ¬ w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q))
    (hCentreTopJ : w8CentreTopJ)
    (hT4Char : w8T4Char) (hSmallTPres : w8SmallTPres)
    (hL42 : w606Lemma42RE) (hTinyRes : w8TinyResidual)
    (hFamCond : w8FamCond) (hPowGe4 : w7PowGe4)
    (n : ℕ) (hn : Odd n) (hw : Weird n) : False :=
  w7_no_odd_weird_aux
    (w8_main_lemma_of_all hBaseEnum hFitExc hFit hT2b hCentreTopJ
      hT4Char hSmallTPres hL42 hTinyRes)
    (w8_powerful_all hFamCond hPowGe4) n hn hw

/-- **Wave-14 main lemma (pp-slot H5′)**: like `w8_main_lemma_of_all` but the
centre slot is the direct pseudoperfectness leaf (supplied downstream by
`w14_pp_of_w13_or_GEND` in `H5Restructure.lean` from `w13CentreTopJ'` +
`w13GENDdirect`), bypassing the false `centre_hypothesis` ht88 form. -/
theorem w14_main_lemma_of_all
    (hBaseEnum : w8BaseEnum) (hFitExc : w8FitExc) (hFit : w8FitMain)
    (hT2b : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → ¬ w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q))
    (hCentrePP : ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
      (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime → ¬ q ∣ M →
      (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
      88 ≤ cap M - dnat M * q → Pseudoperfect (M * q))
    (hT4Char : w8T4Char) (hSmallTPres : w8SmallTPres)
    (hL42 : w606Lemma42RE) (hTinyRes : w8TinyResidual) :
    ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      Pseudoperfect (M * q) :=
  w606_main_lemma_of_regimes_pp
    (w8_hRegimeI hBaseEnum hFitExc hFit hT2b)
    hCentrePP
    (w8_hT4_of_char hT4Char)
    (w8_hSmallT_of_pres hSmallTPres)
    (w8_htiny_of_residual hL42 hTinyRes)

/-- **Capstone v3 (wave-14): no odd weird number**, modulo the ledger with
H5 replaced by the pp-leaf (H5′ from `w13CentreTopJ'` + `w13GENDdirect`
via `H5Restructure.w14_pp_of_w13_or_GEND`; composition theorem there).
The v2 capstone above retains the FALSE `w8CentreTopJ` hypothesis and is
deprecated (kept for the Wiring v1 chain). -/
theorem w14_no_odd_weird_of_all
    (hBaseEnum : w8BaseEnum) (hFitExc : w8FitExc) (hFit : w8FitMain)
    (hT2b : ∀ (M q : ℕ), q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
      0 < deficiency M → (2 * q : ℚ) / (q + 1) < I M → I M < 2 →
      RegimeI M → ¬ w606PmaxLE23 M →
      (24 : ℤ) ≤ 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M →
      ExcessReprN (M * q))
    (hCentrePP : ∀ (M q : ℕ), 1 < M → Odd M → 0 < deficiency M →
      (∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) → q.Prime → ¬ q ∣ M →
      (2 * q : ℚ) / (q + 1) < I M → dnat M * q ≤ cap M →
      88 ≤ cap M - dnat M * q → Pseudoperfect (M * q))
    (hT4Char : w8T4Char) (hSmallTPres : w8SmallTPres)
    (hL42 : w606Lemma42RE) (hTinyRes : w8TinyResidual)
    (hFamCond : w8FamCond) (hPowGe4 : w7PowGe4)
    (n : ℕ) (hn : Odd n) (hw : Weird n) : False :=
  w7_no_odd_weird_aux
    (w14_main_lemma_of_all hBaseEnum hFitExc hFit hT2b hCentrePP
      hT4Char hSmallTPres hL42 hTinyRes)
    (w8_powerful_all hFamCond hPowGe4) n hn hw

end Erdos470
