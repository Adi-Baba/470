import Erdos470.Assembly
import Erdos470.T4Leaves

/-!
Scratch (wave6_07, W6-E2 tiny per-leaf lemmas). Compile from project `lean/`:
`lake env lean /tmp/opencode/wave6_07_tinyleaves.lean`

Proved here (no sorry; only the named presence hypotheses remain):

* **Necessity (T8 proper).** For odd `N`: `6 ∈ Σ(Prop N) ⟹ 5 ∣ N`, and
  `18 ∈ Σ(Prop N) ⟹ 17∣N ∨ 15∣N ∨ (5∧13) ∨ (7∧11) ∨ (5∧9)`.  Finite
  subset-sum check over odd parts `≤ 18` (kernel `decide`, 512 subsets).
* **Sufficiency per disjunct.**  Whichever disjunct holds (incl. the three
  witnesses `1+17`, `3+15`, `5+13` not in `Assembly`), excess `18` gives
  pseudoperfectness; pair form for `N = M*q`.
* **q = 5 leaf, E = 6 automatic.**  The divisor `5` witnessing `6 = 1+5`
  is `q` itself.
* **Square leaf conditional.**  Excess `0` (the T7 conclusion `r = 0`)
  gives pseudoperfectness (perfect ⟹ pp).
* **Tiny closure modulo presence.**  Classification `E ∈ {6,18}` plus the
  per-value presence hypotheses (exactly PRES6/PRES18) give pp.
* **hSmallT sufficiency.**  Regime-II small-`t` leaf (`E ≥ M`, `t = cap − dq`):
  `t ∈ Σ(Prop M)` (equivalently, via `small_char_M`, the prime-divisor
  presence for `t`/`t−1`) implies pp, via `excess_repr_of_complement`.

The presence hypotheses themselves (PRES6, PRES18, T7, T9′) are NOT proved
here; see `/tmp/opencode/wave6_07_tinyleaves.md` for the exact residuals.
-/

namespace Erdos470

open Finset

/-! ## Necessity: witness classification for 6 and 18 -/

set_option maxRecDepth 100000 in
theorem aux_six : ∀ T ∈ ({1, 3, 5} : Finset ℕ).powerset, (∑ t ∈ T, t) = 6 →
    1 ∈ T ∧ 5 ∈ T := by
  decide

set_option maxRecDepth 100000 in
theorem aux_eighteen : ∀ T ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17} : Finset ℕ).powerset,
    (∑ t ∈ T, t) = 18 →
    (1 ∈ T ∧ 17 ∈ T) ∨ (3 ∈ T ∧ 15 ∈ T) ∨ (5 ∈ T ∧ 13 ∈ T) ∨
      (7 ∈ T ∧ 11 ∈ T) ∨ (1 ∈ T ∧ 3 ∈ T ∧ 5 ∈ T ∧ 9 ∈ T) := by
  decide

/-- Every element of a representing finset for `6` in odd `N` is an odd
divisor `≤ 6`, hence in `{1,3,5}`; the auxiliary check forces `5 ∈ T`. -/
theorem five_dvd_of_six_mem {N : ℕ} (hN : Odd N) (h : 6 ∈ Sumset N.properDivisors) :
    5 ∣ N := by
  obtain ⟨T, hT, hsum⟩ := h
  have hsub : T ⊆ ({1, 3, 5} : Finset ℕ) := by
    intro t ht
    have htdvd : t ∣ N := (Nat.mem_properDivisors.mp (hT ht)).1
    have htN : t < N := (Nat.mem_properDivisors.mp (hT ht)).2
    obtain ⟨hodd, -⟩ := odd_of_dvd_odd hN htdvd (by omega)
    obtain ⟨x, hx⟩ := hodd
    have hle : t ≤ 6 := by
      have h1 : t ≤ ∑ y ∈ T, y := Finset.single_le_sum (fun i _ => Nat.zero_le i) ht
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h5T : 5 ∈ T := (aux_six T (Finset.mem_powerset.mpr hsub) hsum).2
  exact (Nat.mem_properDivisors.mp (hT h5T)).1

/-- Every element of a representing finset for `18` in odd `N` is an odd
divisor `≤ 18`; the auxiliary check gives one of the five witness patterns,
hence one of the five divisor-presence disjuncts. -/
theorem eighteen_disj_of_mem {N : ℕ} (hN : Odd N) (h : 18 ∈ Sumset N.properDivisors) :
    17 ∣ N ∨ 15 ∣ N ∨ (5 ∣ N ∧ 13 ∣ N) ∨ (7 ∣ N ∧ 11 ∣ N) ∨ (5 ∣ N ∧ 9 ∣ N) := by
  obtain ⟨T, hT, hsum⟩ := h
  have hdvd : ∀ t ∈ T, t ∣ N := fun t ht => (Nat.mem_properDivisors.mp (hT ht)).1
  have hsub : T ⊆ ({1, 3, 5, 7, 9, 11, 13, 15, 17} : Finset ℕ) := by
    intro t ht
    have htN : t < N := (Nat.mem_properDivisors.mp (hT ht)).2
    obtain ⟨hodd, -⟩ := odd_of_dvd_odd hN (hdvd t ht) (by omega)
    obtain ⟨x, hx⟩ := hodd
    have hle : t ≤ 18 := by
      have h1 : t ≤ ∑ y ∈ T, y := Finset.single_le_sum (fun i _ => Nat.zero_le i) ht
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rcases aux_eighteen T (Finset.mem_powerset.mpr hsub) hsum with
    ⟨-, h17⟩ | ⟨-, h15⟩ | ⟨h5, h13⟩ | ⟨h7, h11⟩ | ⟨-, -, h5, h9⟩
  · exact Or.inl (hdvd 17 h17)
  · exact Or.inr (Or.inl (hdvd 15 h15))
  · exact Or.inr (Or.inr (Or.inl ⟨hdvd 5 h5, hdvd 13 h13⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hdvd 7 h7, hdvd 11 h11⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hdvd 5 h5, hdvd 9 h9⟩)))

/-! ## Sufficiency: the three witnesses missing from `Assembly` -/

theorem eighteen_mem_of_17_dvd {N : ℕ} (h17 : 17 ∣ N) (h17N : 17 < N) :
    18 ∈ Sumset N.properDivisors := by
  refine mem_sumset_of_subset (T := {1, 17}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨one_dvd N, by omega⟩
    · exact ⟨h17, h17N⟩
  · decide

theorem eighteen_mem_of_15_dvd {N : ℕ} (h15 : 15 ∣ N) (h15N : 15 < N) :
    18 ∈ Sumset N.properDivisors := by
  have h3 : 3 ∣ N := dvd_trans (by norm_num) h15
  refine mem_sumset_of_subset (T := {3, 15}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨h3, by omega⟩
    · exact ⟨h15, h15N⟩
  · decide

theorem eighteen_mem_of_5_13 {N : ℕ} (h5 : 5 ∣ N) (h13 : 13 ∣ N) (h13N : 13 < N) :
    18 ∈ Sumset N.properDivisors := by
  refine mem_sumset_of_subset (T := {5, 13}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨h5, by omega⟩
    · exact ⟨h13, h13N⟩
  · decide

/-- Excess `18` represented in the sumset ⟹ pseudoperfect (generic bridge). -/
theorem pseudoperfect_of_excess_eq_eighteen_of_mem {N : ℕ}
    (hE : (sigma N : ℤ) - 2 * (N : ℤ) = 18)
    (hmem : 18 ∈ Sumset N.properDivisors) : Pseudoperfect N := by
  obtain ⟨T, hT, hsumN⟩ := hmem
  refine pseudoperfect_of_excessReprN ⟨T, hT, ?_⟩
  have h18 : (∑ t ∈ T, (t : ℤ)) = 18 := by
    have hcast : ((∑ t ∈ T, t : ℕ) : ℤ) = 18 := by exact_mod_cast hsumN
    push_cast at hcast
    exact hcast
  rw [h18, hE]

/-- Excess `18` + any one of the five presence disjuncts ⟹ pseudoperfect. -/
theorem pseudoperfect_of_excess_eq_eighteen_disj {N : ℕ}
    (hE : (sigma N : ℤ) - 2 * (N : ℤ) = 18) (h17N : 17 < N)
    (hd : 17 ∣ N ∨ 15 ∣ N ∨ (5 ∣ N ∧ 13 ∣ N) ∨ (7 ∣ N ∧ 11 ∣ N) ∨
      (5 ∣ N ∧ 9 ∣ N)) :
    Pseudoperfect N := by
  apply pseudoperfect_of_excess_eq_eighteen_of_mem hE
  rcases hd with h | h | ⟨h5, h13⟩ | ⟨h7, h11⟩ | ⟨h5, h9⟩
  · exact eighteen_mem_of_17_dvd h (by omega)
  · exact eighteen_mem_of_15_dvd h (by omega)
  · exact eighteen_mem_of_5_13 h5 h13 (by omega)
  · exact eighteen_mem_sumset' h7 h11 (by omega)
  · have h3 : 3 ∣ N := dvd_trans (by norm_num) h9
    exact eighteen_mem_sumset h3 h5 h9 (by omega)

/-- Pair form: excess `18` (Main repr) + any presence disjunct for `M*q`. -/
theorem pseudoperfect_Mq_of_excess_eighteen_disj {M q : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ M)
    (hE : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18) (h17N : 17 < M * q)
    (hd : 17 ∣ M * q ∨ 15 ∣ M * q ∨ (5 ∣ M * q ∧ 13 ∣ M * q) ∨
      (7 ∣ M * q ∧ 11 ∣ M * q) ∨ (5 ∣ M * q ∧ 9 ∣ M * q)) :
    Pseudoperfect (M * q) :=
  pseudoperfect_of_excess_eq_eighteen_disj
    (by rw [← excessInt_eq hq hqn]; exact hE) h17N hd

/-! ## q = 5 leaf (E = 6 automatic) and square leaf (E = 0) -/

/-- **q = 5, E = 6, automatic.** The witnessing divisor `5` is `q` itself:
no support hypothesis on `M` is needed (only admissibility's `¬5 ∣ M`). -/
theorem pseudoperfect_M5_of_excess_six {M : ℕ} (hM : 1 < M) (h5n : ¬ (5 : ℕ) ∣ M)
    (hE : 2 * (M : ℤ) - ((5 : ℤ) + 1) * deficiency M = 6) :
    Pseudoperfect (M * 5) := by
  have hq5 : Nat.Prime 5 := by decide
  exact pseudoperfect_Mq_of_excess_six hq5 h5n hE ⟨M, by ring⟩ (by nlinarith)

/-- **Square leaf, conditional on T7 (`r = 0`, i.e. excess `0`).** Then
`M*q` is perfect, hence pseudoperfect. -/
theorem pseudoperfect_Mq_of_excess_eq_zero {M q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hM : 0 < M)
    (hE : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 0) :
    Pseudoperfect (M * q) := by
  have hσ : sigma (M * q) = 2 * (M * q) := by
    have hz : (sigma (M * q) : ℤ) - 2 * ((M * q : ℕ) : ℤ) = 0 := by
      rw [← excessInt_eq hq hqn]; exact hE
    have hz2 : (sigma (M * q) : ℤ) = 2 * ((M * q : ℕ) : ℤ) := by linarith
    exact_mod_cast hz2
  exact pseudoperfect_of_perfect (Nat.mul_pos hM hq.pos) hσ

/-! ## Tiny closure modulo (classification + presence) -/

/-- **Tiny leaf closure, exact hypotheses.** Classification `E ∈ {6,18}`
(e.g. `tiny_pair_excess`, or the per-leaf T5/T6/T7/T0 chains) plus presence
`5 ∣ M*q` at `E = 6` (PRES6) and one of the five disjuncts at `E = 18`
(PRES18) imply pseudoperfectness.  These presence hypotheses are the exact
residual; nothing else is hidden. -/
theorem pseudoperfect_Mq_tiny_of_classification_and_presence {M q : ℕ}
    (hq : q.Prime) (hqn : ¬ q ∣ M) (h17N : 17 < M * q)
    (hclass : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 ∨
      2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18)
    (hpres6 : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 6 → 5 ∣ M * q)
    (hpres18 : 2 * (M : ℤ) - ((q : ℤ) + 1) * deficiency M = 18 →
      17 ∣ M * q ∨ 15 ∣ M * q ∨ (5 ∣ M * q ∧ 13 ∣ M * q) ∨
        (7 ∣ M * q ∧ 11 ∣ M * q) ∨ (5 ∣ M * q ∧ 9 ∣ M * q)) :
    Pseudoperfect (M * q) := by
  rcases hclass with h6 | h18
  · exact pseudoperfect_Mq_of_excess_six hq hqn h6 (hpres6 h6) (by omega)
  · exact pseudoperfect_Mq_of_excess_eighteen_disj hq hqn h18 h17N (hpres18 h18)

/-! ## hSmallT sufficiency (Regime-II boundary `E ≥ M`, `t = cap − dq < 88`) -/

/-- If the leftover `t = cap M − d·q` (in ℕ, in the branch `d·q ≤ cap M`)
is a subset sum of proper divisors of `M`, then `M*q` is pseudoperfect,
witnessed by `insert M S`.  This is the pointwise complement trick
(`excess_repr_of_complement`); no centre interval is needed. -/
theorem pseudoperfect_Mq_of_small_t {M q t : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hM0 : 0 < M) (hdef : 0 < deficiency M) (hdq : dnat M * q ≤ cap M)
    (ht : cap M - dnat M * q = t) (htmem : t ∈ Sumset M.properDivisors) :
    Pseudoperfect (M * q) := by
  obtain ⟨S, hS, hsum⟩ := htmem
  have hdZ : (dnat M : ℤ) = deficiency M := dnat_cast M hdef
  have hcapZ : (deficiency M : ℤ) * (q : ℤ) ≤ (cap M : ℤ) := by
    have hz : ((dnat M * q : ℕ) : ℤ) ≤ (cap M : ℤ) := by exact_mod_cast hdq
    push_cast at hz
    rw [hdZ] at hz
    exact hz
  have hsumZ : (∑ a ∈ S, (a : ℤ)) = (cap M : ℤ) - (deficiency M : ℤ) * (q : ℤ) := by
    have hcast : ((∑ a ∈ S, a : ℕ) : ℤ) = (t : ℤ) := by exact_mod_cast hsum
    have htZ : (t : ℤ) = (cap M : ℤ) - (dnat M : ℤ) * (q : ℤ) := by
      rw [← ht]
      rw [Nat.cast_sub hdq]
      push_cast
      ring
    push_cast at hcast
    rw [hcast, htZ, hdZ]
  refine pseudoperfect_of_excessReprN ⟨insert M S, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxM | hxS
    · rw [hxM, Nat.mem_properDivisors]
      refine ⟨Nat.dvd_mul_right M q, ?_⟩
      have h2 : 2 ≤ q := hq.two_le
      calc M = M * 1 := by ring
        _ < M * q := (Nat.mul_lt_mul_left hM0).mpr (by omega)
    · exact properDivisors_subset_mul hq.pos (hS hxS)
  · have h := excess_repr_of_complement hq hqn hcapZ hS hsumZ
    exact h.symm

/-- **hSmallT in prime-presence form.** Under `t < 88 ≤ 841`, `t < M`,
`pmin(M) ≥ 29`, the condition `t ∈ Σ(Prop M)` is equivalent (via
`small_char_M`) to `t` or `t−1` being a subset sum of distinct prime
divisors of `M`; that presence implies pseudoperfectness. -/
theorem pseudoperfect_Mq_of_small_t_prime {M q t : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M)
    (hM0 : 0 < M) (hdef : 0 < deficiency M) (hdq : dnat M * q ≤ cap M)
    (ht : cap M - dnat M * q = t) (htpos : 1 ≤ t) (ht88 : t < 88) (htM : t < M)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hpres : t ∈ Sumset M.primeFactors ∨ t - 1 ∈ Sumset M.primeFactors) :
    Pseudoperfect (M * q) := by
  apply pseudoperfect_Mq_of_small_t hq hqn hM0 hdef hdq ht
  exact (small_char_M hM0 htpos (by omega) htM hpmin).mpr hpres

end Erdos470
