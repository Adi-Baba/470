import Erdos470.Regime2

/-!
swarm470_04 (scratch, sorry-free): necessity lemmas for `centre_hypothesis`.

* `small_not_mem_sumset`: if every element of `S` is `1` or `≥ 29`, no `k` with
  `2 ≤ k ≤ 28` is a subset sum.  (Applied to `M.properDivisors` when `p_min(M) ≥ 29`.)
* `centre_false_of_dq_gt_cap`: on the leaf `cap < d*q` (the `E < M` leaf), natural
  subtraction forces `A = 0`, and then `2 ∈ [A, cap-A] ⊆ Σ(S)` — contradiction.
  Hence the ORIGINAL `centre_hypothesis` (Regime2.lean:171, before the `hE` patch)
  is false whenever an admissible Regime-II pair with `d*q > cap` exists
  (exact-rational certificates: #10's 353-prime pair, and swarm04 C3 below).
* `centre_A_ge_29`: any centre witness satisfies `A ≥ 29` (given `A + 28 ≤ cap`),
  so on the patched `E ≥ M` branch one still needs `cap - d*q ≥ A ≥ 29`:
  the small-leftover leaf `cap - d*q ≤ 28` cannot be handled by a centre interval.
-/
namespace Erdos470

open Finset

theorem small_not_mem_sumset {S : Finset ℕ}
    (hS : ∀ d ∈ S, d = 1 ∨ 29 ≤ d) {k : ℕ} (hk2 : 2 ≤ k) (hk28 : k ≤ 28) :
    k ∉ Sumset S := by
  rintro ⟨T, hT, hsum⟩
  by_cases hex : ∃ t ∈ T, 29 ≤ t
  · obtain ⟨t, htT, ht29⟩ := hex
    have hle : t ≤ ∑ x ∈ T, x :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i) htT
    omega
  · push Not at hex
    have hsub : T ⊆ {1} := by
      intro t ht
      simp only [Finset.mem_singleton]
      rcases hS t (hT ht) with h1 | h29
      · exact h1
      · exact absurd h29 (by simpa using hex t ht)
    have hle : (∑ x ∈ T, x) ≤ ∑ x ∈ ({1} : Finset ℕ), x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by simp)
    simp at hle
    omega

theorem two_not_mem_sumset {S : Finset ℕ}
    (hS : ∀ d ∈ S, d = 1 ∨ 29 ≤ d) : 2 ∉ Sumset S :=
  small_not_mem_sumset hS (by norm_num) (by norm_num)

theorem centre_false_of_dq_gt_cap {S : Finset ℕ} {cap dq A : ℕ}
    (h2 : 2 ∉ Sumset S) (hcap : 2 ≤ cap) (hdq : cap < dq)
    (hcentre : Set.Icc A (cap - A) ⊆ Sumset S) (hA : A ≤ cap - dq) : False := by
  have h0 : cap - dq = 0 := Nat.sub_eq_zero_of_le (le_of_lt hdq)
  have hA0 : A = 0 := by omega
  subst hA0
  apply h2
  apply hcentre
  simp only [Set.mem_Icc, Nat.sub_zero]
  omega

theorem centre_A_ge_29 {S : Finset ℕ} {cap A : ℕ}
    (h28 : 28 ∉ Sumset S) (hcap : A + 28 ≤ cap)
    (hcentre : Set.Icc A (cap - A) ⊆ Sumset S) : 29 ≤ A := by
  by_contra hlt
  push Not at hlt
  apply h28
  apply hcentre
  simp only [Set.mem_Icc]
  omega

/-- Every proper divisor of `M` is `1` or `≥ 29`, assuming every prime divisor
of `M` is `≥ 29`. -/
theorem properDivisor_one_or_ge {M : ℕ}
    (hmin : ∀ p, p.Prime → p ∣ M → 29 ≤ p) :
    ∀ d ∈ M.properDivisors, d = 1 ∨ 29 ≤ d := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨hdvd, hdlt⟩ := hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 from hd1)
    have hpM : p ∣ M := dvd_trans hpdvd hdvd
    have hp29 := hmin p hpprime hpM
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · subst h0
        have hM0 : M = 0 := Nat.eq_zero_of_zero_dvd hdvd
        omega
      · exact hpos
    have hpd : p ≤ d := Nat.le_of_dvd hdpos hpdvd
    omega

/-- Corollary: the original (unpatched) `centre_hypothesis` conclusion is
impossible on the `E < M` leaf `cap M < dnat M * q`, for any `M` with
`p_min(M) ≥ 29` and `2 ≤ cap M`.  (Existence of such an admissible pair is the
exact-rational certificate C3/#10; this lemma is the implication.) -/
theorem no_centre_of_E_lt_M {M q : ℕ}
    (hmin : ∀ p, p.Prime → p ∣ M → 29 ≤ p) (hcap : 2 ≤ cap M)
    (hdq : cap M < dnat M * q) :
    ¬ ∃ A : ℕ, Set.Icc A (cap M - A) ⊆ Sumset M.properDivisors ∧
      A ≤ dnat M * q ∧ A ≤ cap M - dnat M * q := by
  rintro ⟨A, hc, _, hA⟩
  exact centre_false_of_dq_gt_cap
    (two_not_mem_sumset (properDivisor_one_or_ge hmin)) hcap hdq hc hA

end Erdos470
