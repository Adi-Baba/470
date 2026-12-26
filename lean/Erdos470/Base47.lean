import Mathlib.Tactic

set_option maxRecDepth 20000

/-! Wave7-02 Lean component (scratch, standalone; project definitions f/subsums are
local copies for the finite checks — integration into Erdos470 names is #08's task).

Content:
* `w702_cross`: chain-crossing lemma (the analytic step making pattern
  necessary conditions I_lo<2<I_hi_sup, L*Rmax<2 sufficient for an admissible
  completion, by induction on the first crossing index).
* Step ratios f_p(cap+1)/f_p(cap) for caps at 47; Rmax=57/56; L*Rmax<2 numerics.
* Exceptional patterns: beta_a S0 lists: 26 not in subset sums, band_27 holds;
  beta_b: 25 not in, band_26 holds (decide over explicit lists).
* Headline completions arithmetic: I(M) exact Fractions in (L,2) for
  M=3*7^2*11^2*13*17 (q=29) and the beta_b q=29 completion exponents. -/

namespace Erdos470

/-- Local abundancy factor f_p(a) = sigma(p^a)/p^a. -/
noncomputable def f (p a : ℕ) : ℚ := ((p : ℚ) ^ (a + 1) - 1) / ((p : ℚ) ^ a * (p - 1))

/-- Subset sums of a list (with multiplicity of representations collapsed by
membership; duplicates in the list are harmless for membership checks). -/
def subsums : List ℕ → List ℕ
  | [] => [0]
  | (d :: r) => subsums r ++ (subsums r).map (· + d)

/-- Chain crossing: values v_n with step ratio ≤ R, v_0 ≤ L, some v_n > L,
and L*R < 2, give a crossing value in (L,2). Proof: induction to first crossing. -/
theorem w702_cross {L R : ℚ} {v : ℕ → ℚ} (hR : 0 ≤ R) (hLR : L * R < 2)
    (hstep : ∀ i, v (i + 1) ≤ R * v i) (h0 : v 0 ≤ L) :
    (∃ n, L < v n) → ∃ n, L < v n ∧ v n < 2 := by
  have key : ∀ n, L < v n → ∃ m, L < v m ∧ v m < 2 := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact absurd hn (by linarith)
    | succ n ih =>
      intro hn
      by_cases h : L < v n
      · obtain ⟨m, hm1, hm2⟩ := ih h
        exact ⟨m, hm1, hm2⟩
      · have hle : v n ≤ L := le_of_not_gt h
        have hbound : v (n + 1) ≤ R * L :=
          le_trans (hstep n) (mul_le_mul_of_nonneg_left hle hR)
        exact ⟨n + 1, hn, lt_of_le_of_lt hbound (by rw [mul_comm]; exact hLR)⟩
  intro hex
  obtain ⟨n, hn⟩ := hex
  exact key n hn

/-! ## Step ratios at caps47 (exact) -/

theorem w702_step3 : f 3 4 / f 3 3 = 121 / 120 := by norm_num [f]
theorem w702_step5 : f 5 3 / f 5 2 = 156 / 155 := by norm_num [f]
theorem w702_step7 : f 7 2 / f 7 1 = 57 / 56 := by norm_num [f]
theorem w702_step11 : f 11 2 / f 11 1 = 133 / 132 := by norm_num [f]
theorem w702_step13 : f 13 2 / f 13 1 = 183 / 182 := by norm_num [f]
theorem w702_step17 : f 17 2 / f 17 1 = 307 / 306 := by norm_num [f]
theorem w702_step19 : f 19 2 / f 19 1 = 381 / 380 := by norm_num [f]
theorem w702_step23 : f 23 2 / f 23 1 = 553 / 552 := by norm_num [f]

/-- Rmax = 57/56 works against every threshold L in the T2a q-cases. -/
theorem w702_LR_53 : (53 / 27 : ℚ) * (57 / 56) < 2 := by norm_num
theorem w702_LR_47 : (47 / 24 : ℚ) * (57 / 56) < 2 := by norm_num
theorem w702_LR_43 : (43 / 22 : ℚ) * (57 / 56) < 2 := by norm_num
theorem w702_LR_41 : (41 / 21 : ℚ) * (57 / 56) < 2 := by norm_num
theorem w702_LR_37 : (37 / 19 : ℚ) * (57 / 56) < 2 := by norm_num
theorem w702_LR_31 : (31 / 16 : ℚ) * (57 / 56) < 2 := by norm_num
theorem w702_LR_29 : (29 / 15 : ℚ) * (57 / 56) < 2 := by norm_num

/-! ## Exceptional pattern beta_a = [1,0,1,1,1,1,0,0] over (3,5,7,11,13,17,19,23):
S_M = [1,3,7,11,13,17,21,33,39]; per q-case add q (or nothing for q>47).
26 is missing in every case; band_27 holds in every case. -/

theorem w702_a_miss26_gt47 : 26 ∉ subsums [1, 3, 7, 11, 13, 17, 21, 33, 39] := by decide

theorem w702_a_band27_gt47 :
    (List.range 146).all (fun x => decide (27 ≤ x ∧ x ≤ 118) → x ∈ subsums [1, 3, 7, 11, 13, 17, 21, 33, 39]) = true := by decide

theorem w702_a_miss26_r29 : 26 ∉ subsums [1, 3, 7, 11, 13, 17, 21, 29, 33, 39] := by decide

theorem w702_a_band27_r29 :
    (List.range 175).all (fun x => decide (27 ≤ x ∧ x ≤ 147) → x ∈ subsums [1, 3, 7, 11, 13, 17, 21, 29, 33, 39]) = true := by decide

theorem w702_a_miss26_r47 : 26 ∉ subsums [1, 3, 7, 11, 13, 17, 21, 33, 39, 47] := by decide

theorem w702_a_band27_r47 :
    (List.range 193).all (fun x => decide (27 ≤ x ∧ x ≤ 165) → x ∈ subsums [1, 3, 7, 11, 13, 17, 21, 33, 39, 47]) = true := by decide

/-! ## Exceptional pattern beta_b = [3,0,0,1,0,1,1,1], q=29 case:
S0 = [1,3,9,11,17,19,23,27,29,33], W0=172. 25 missing; band_26 holds. -/

theorem w702_b_miss25 : 25 ∉ subsums [1, 3, 9, 11, 17, 19, 23, 27, 29, 33] := by decide

theorem w702_b_band26 :
    (List.range 173).all (fun x => decide (26 ≤ x ∧ x ≤ 146) → x ∈ subsums [1, 3, 9, 11, 17, 19, 23, 27, 29, 33]) = true := by decide

/-! ## Headline completion arithmetic -/

/-- M = 3 * 7^2 * 11^2 * 13 * 17, q=29: I(M)=51984/26741 in (29/15, 2). -/
theorem w702_headline_I :
    f 3 1 * f 7 2 * f 11 2 * f 13 1 * f 17 1 = 51984 / 26741 := by norm_num [f]

theorem w702_headline_adm : (29 / 15 : ℚ) < 51984 / 26741 ∧ (51984 / 26741 : ℚ) < 2 := by norm_num

theorem w702_headline_M : 3 * 7 ^ 2 * 11 ^ 2 * 13 * 17 = 3930927 := by norm_num

/-- beta_b completion exponents a=(7,0,0,3,0,2,2,2), q=29:
I(M) in (29/15, 2), exact value as computed. -/
theorem w702_b_completion_I :
    f 3 7 * f 11 3 * f 17 2 * f 19 2 * f 23 2
      = 34511266186880 / 17850280530753 := by norm_num [f]

theorem w702_b_completion_adm :
    (29 / 15 : ℚ) < 34511266186880 / 17850280530753
      ∧ (34511266186880 / 17850280530753 : ℚ) < 2 := by norm_num

end Erdos470
