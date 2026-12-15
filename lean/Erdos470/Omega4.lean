import Erdos470.Omega3
import Mathlib.Tactic

/-!
# `{3,5}` seven-lift cells — modular continuation of the frozen `Omega3`

`Erdos470.Omega3` is **frozen** (0 errors, 0 `sorry`): it carries the `ω(M)=3`
assembly machinery, the split/Ψ bridges (`psi_ge_split`), the σ closed forms, the
support-`{3}`/`{5}`/`{7}` star lemmas, the `D = M` corner, and the `{3,5}` cells
(i) `star_357_class35_lift3` (`x < a`) and (ii-a) `star_357_class35_lift5`
(`x = a ∧ y < b`, `a ≥ 2`).

This module carries the remaining `{3,5}` cells that need the seven-lift families:

* `star_357_class35_a1`: the `a = 1` cells — `D = 3·5^y`, `y ≥ 1`, `y ≤ b`
  (covers both the (ii) corner `y < b` and the (iii) corner `y = b` at `a = 1`,
  since the seven-family members never divide `D`);
* future: `{3,7}` / `{5,7}` mirrors and the full-support `{3,5,7}` cell.

Standing hypotheses inherited from the `ω(M) = 3` carrier `M = 3^a·5^b·7^c`:
`a, b, c ≥ 1`.
-/

namespace Erdos470

/-- **`{3,5}` support, the `a = 1` cells of (ii)/(iii).**  For `D = 3·5^y` (`y ≥ 1`,
    `y ≤ b`, `c ≥ 1`) inside the carrier `M = 3·5^b·7^c`, the two seven-lift families
    `{7·5^j : j < y}` and `{21·5^j : j < y − 1}` plus σ(D) certify the star inequality:
    `σ(D) = 5B − 1`, `4F₁ = 7(B−1)`, `4F₂ = 21(B₅−1)` with `B = 5·B₅`, hence
    `4(σ + F₁ + F₂) − 4(2D − 24) = 3B + 21B₅ + 64 ≥ 0`.  Note `y ≤ b` suffices: every
    family member carries a factor `7`, so none divides `D` whether or not `y = b` —
    this closes the `a = 1` corner of cell (iii) as well. -/
lemma star_357_class35_a1 (y b c : ℕ) (hy1 : 1 ≤ y) (hyb : y ≤ b) (hc1 : 1 ≤ c) :
    (2 * (3 * 5 ^ y) : ℤ) - 24 ≤
      ((Psi (3 * 5 ^ b * 7 ^ c) (3 * 5 ^ y + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 * 5 ^ b * 7 ^ c := by positivity
  have hpp5 : ((5:ℕ) ^ (y + 1)) = ((5:ℕ)) * ((5:ℕ) ^ y) := by rw [Nat.pow_succ, mul_comm]
  have hpp5p : ((5:ℕ) ^ y) = ((5:ℕ)) * ((5:ℕ) ^ (y - 1)) := by
    have hshift : ((5:ℕ) ^ y) = ((5:ℕ) ^ (1 + (y - 1))) := by
      rw [show (1:ℕ) + (y - 1) = y from by omega]
    calc ((5:ℕ) ^ y) = ((5:ℕ) ^ 1) * ((5:ℕ) ^ (y - 1)) := by rw [hshift, Nat.pow_add]
      _ = ((5:ℕ)) * ((5:ℕ) ^ (y - 1)) := by rw [Nat.pow_one]
  have hDM : ((3:ℕ)) * ((5:ℕ) ^ y) ∣ 3 * 5 ^ b * 7 ^ c := by
    have h5b : (5:ℕ) ^ b = ((5:ℕ) ^ y) * ((5:ℕ) ^ (b - y)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hyb]
    exact ⟨((5:ℕ) ^ (b - y)) * ((7:ℕ) ^ c), by rw [h5b]; ring⟩
  have hpow7 : ((7:ℕ) ^ c) = ((7:ℕ)) * ((7:ℕ) ^ (c - 1)) := by
    have hshift : ((7:ℕ) ^ c) = ((7:ℕ) ^ (1 + (c - 1))) := by
      rw [show (1:ℕ) + (c - 1) = c from by omega]
    calc ((7:ℕ) ^ c) = ((7:ℕ) ^ 1) * ((7:ℕ) ^ (c - 1)) := by rw [hshift, Nat.pow_add]
      _ = ((7:ℕ)) * ((7:ℕ) ^ (c - 1)) := by rw [Nat.pow_one]
  have hnot7 : ¬ ((7:ℕ)) ∣ ((3:ℕ)) * ((5:ℕ) ^ y) := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime ((7:ℕ)))).mp h with h73 | h75
    · exact absurd h73 (by
        intro hh
        have hle := Nat.le_of_dvd (by norm_num : (0:ℕ) < (3:ℕ)) hh
        omega)
    · exact cop_not_dvd_pow (by decide : Nat.Coprime ((7:ℕ)) ((5:ℕ)))
        (by norm_num : 1 < (7:ℕ)) h75
  have hmem7 : ∀ j < y, ((7:ℕ)) * ((5:ℕ) ^ j) ∣ 3 * 5 ^ b * 7 ^ c ∧
      ((7:ℕ)) * ((5:ℕ) ^ j) ≤ ((3:ℕ)) * ((5:ℕ) ^ y) ∧
      ¬ (((7:ℕ)) * ((5:ℕ) ^ j) ∣ ((3:ℕ)) * ((5:ℕ) ^ y)) := by
    intro j hj
    have hjb : j ≤ b := by omega
    refine ⟨⟨((3:ℕ)) * ((5:ℕ) ^ (b - j)) * ((7:ℕ) ^ (c - 1)), ?_⟩, ?_, ?_⟩
    · have h5bj : (5:ℕ) ^ b = ((5:ℕ) ^ j) * ((5:ℕ) ^ (b - j)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hjb]
      rw [h5bj, hpow7]
      ring
    · have h57 : ((7:ℕ)) * ((5:ℕ) ^ j) ≤ ((7:ℕ)) * ((5:ℕ) ^ (y - 1)) :=
        Nat.mul_le_mul_left (7:ℕ)
          (Nat.pow_le_pow_right (by norm_num : 0 < (5:ℕ)) (by omega : j ≤ y - 1))
      have heq15 : ((15:ℕ)) * ((5:ℕ) ^ (y - 1)) = ((3:ℕ)) * ((5:ℕ) ^ y) := by
        rw [show (15:ℕ) = (3:ℕ) * (5:ℕ) from by norm_num, Nat.mul_assoc, ← hpp5p]
      have h7y : ((7:ℕ)) * ((5:ℕ) ^ (y - 1)) ≤ ((3:ℕ)) * ((5:ℕ) ^ y) := by
        calc ((7:ℕ)) * ((5:ℕ) ^ (y - 1)) ≤ ((15:ℕ)) * ((5:ℕ) ^ (y - 1)) :=
            Nat.mul_le_mul_right ((5:ℕ) ^ (y - 1)) (by norm_num : (7:ℕ) ≤ (15:ℕ))
          _ = ((3:ℕ)) * ((5:ℕ) ^ y) := heq15
      calc ((7:ℕ)) * ((5:ℕ) ^ j) ≤ ((7:ℕ)) * ((5:ℕ) ^ (y - 1)) := h57
        _ ≤ ((3:ℕ)) * ((5:ℕ) ^ y) := h7y
    · intro hcon
      exact hnot7 (Nat.dvd_trans ⟨((5:ℕ) ^ j), rfl⟩ hcon)
  have hmem21 : ∀ j < y - 1, ((21:ℕ)) * ((5:ℕ) ^ j) ∣ 3 * 5 ^ b * 7 ^ c ∧
      ((21:ℕ)) * ((5:ℕ) ^ j) ≤ ((3:ℕ)) * ((5:ℕ) ^ y) ∧
      ¬ (((21:ℕ)) * ((5:ℕ) ^ j) ∣ ((3:ℕ)) * ((5:ℕ) ^ y)) := by
    intro j hj
    have hjb : j ≤ b := by omega
    have hy2 : 2 ≤ y := by omega
    refine ⟨⟨((5:ℕ) ^ (b - j)) * ((7:ℕ) ^ (c - 1)), ?_⟩, ?_, ?_⟩
    · have h5bj : (5:ℕ) ^ b = ((5:ℕ) ^ j) * ((5:ℕ) ^ (b - j)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hjb]
      rw [h5bj, hpow7]
      ring
    · have hpp5q : ((5:ℕ) ^ (y - 1)) = ((5:ℕ)) * ((5:ℕ) ^ (y - 2)) := by
        have hshift : ((5:ℕ) ^ (y - 1)) = ((5:ℕ) ^ (1 + (y - 2))) := by
          rw [show (1:ℕ) + (y - 2) = y - 1 from by omega]
        calc ((5:ℕ) ^ (y - 1)) = ((5:ℕ) ^ 1) * ((5:ℕ) ^ (y - 2)) := by rw [hshift, Nat.pow_add]
          _ = ((5:ℕ)) * ((5:ℕ) ^ (y - 2)) := by rw [Nat.pow_one]
      have h521 : ((21:ℕ)) * ((5:ℕ) ^ j) ≤ ((21:ℕ)) * ((5:ℕ) ^ (y - 2)) :=
        Nat.mul_le_mul_left (21:ℕ)
          (Nat.pow_le_pow_right (by norm_num : 0 < (5:ℕ)) (by omega : j ≤ y - 2))
      have heq75 : ((75:ℕ)) * ((5:ℕ) ^ (y - 2)) = ((3:ℕ)) * ((5:ℕ) ^ y) := by
        rw [show (75:ℕ) = (3:ℕ) * ((5:ℕ) ^ 2) from by norm_num, Nat.mul_assoc,
          ← Nat.pow_add, show (2:ℕ) + (y - 2) = y from by omega]
      have h21y : ((21:ℕ)) * ((5:ℕ) ^ (y - 2)) ≤ ((3:ℕ)) * ((5:ℕ) ^ y) := by
        calc ((21:ℕ)) * ((5:ℕ) ^ (y - 2)) ≤ ((75:ℕ)) * ((5:ℕ) ^ (y - 2)) :=
            Nat.mul_le_mul_right ((5:ℕ) ^ (y - 2)) (by norm_num : (21:ℕ) ≤ (75:ℕ))
          _ = ((3:ℕ)) * ((5:ℕ) ^ y) := heq75
      calc ((21:ℕ)) * ((5:ℕ) ^ j) ≤ ((21:ℕ)) * ((5:ℕ) ^ (y - 2)) := h521
        _ ≤ ((3:ℕ)) * ((5:ℕ) ^ y) := h21y
    · intro hcon
      exact hnot7 (Nat.dvd_trans ⟨((3:ℕ) * (5:ℕ) ^ j), by ring⟩ hcon)
  set t7 : Finset ℕ :=
    Finset.image (fun j : ℕ => ((7:ℕ)) * ((5:ℕ) ^ j)) (Finset.range y) with hfn7
  set t21 : Finset ℕ :=
    Finset.image (fun j : ℕ => ((21:ℕ)) * ((5:ℕ) ^ j)) (Finset.range (y - 1)) with hfn21
  have ht7 : ∀ e ∈ t7, e ∣ 3 * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ)) * ((5:ℕ) ^ y) ∧
      ¬ (e ∣ ((3:ℕ)) * ((5:ℕ) ^ y)) := by
    intro e he
    rw [hfn7, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem7 j (Finset.mem_range.mp hj)
  have ht21 : ∀ e ∈ t21, e ∣ 3 * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ)) * ((5:ℕ) ^ y) ∧
      ¬ (e ∣ ((3:ℕ)) * ((5:ℕ) ^ y)) := by
    intro e he
    rw [hfn21, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem21 j (Finset.mem_range.mp hj)
  have hInj7 : Set.InjOn (fun j : ℕ => ((7:ℕ)) * ((5:ℕ) ^ j)) (↑(Finset.range y)) := by
    intro j hj k hk h3
    have h5eq : ((5:ℕ) ^ j) = ((5:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (show ((7:ℕ)) ≠ 0 by positivity)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (5:ℕ)) h5eq
  have hInj21 : Set.InjOn (fun j : ℕ => ((21:ℕ)) * ((5:ℕ) ^ j))
      (↑(Finset.range (y - 1))) := by
    intro j hj k hk h3
    have h5eq : ((5:ℕ) ^ j) = ((5:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (show ((21:ℕ)) ≠ 0 by positivity)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (5:ℕ)) h5eq
  have hdisj : Disjoint t7 t21 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [hfn7, Finset.mem_image] at hx1
    rw [hfn21, Finset.mem_image] at hx2
    rcases hx1 with ⟨j, _, hxj⟩
    rcases hx2 with ⟨k, _, hxk⟩
    have hmul : ((21:ℕ)) * ((5:ℕ) ^ k) = ((7:ℕ)) * (((3:ℕ)) * ((5:ℕ) ^ k)) := by ring
    have heq : ((7:ℕ)) * ((5:ℕ) ^ j) = ((7:ℕ)) * (((3:ℕ)) * ((5:ℕ) ^ k)) :=
      hxj.trans (hxk.symm.trans hmul)
    have h5eq : ((5:ℕ) ^ j) = ((3:ℕ)) * ((5:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : (0:ℕ) < (7:ℕ)) heq
    exact cop_not_dvd_pow (by decide : Nat.Coprime ((3:ℕ)) ((5:ℕ)))
      (by norm_num : 1 < (3:ℕ)) ⟨(5:ℕ) ^ k, h5eq⟩
  have hsumfam : (t7 ∪ t21).sum id = t7.sum id + t21.sum id :=
    Finset.sum_union hdisj
  have hsplit : sigma (((3:ℕ)) * ((5:ℕ) ^ y)) + (t7 ∪ t21).sum id ≤
      Psi (3 * 5 ^ b * 7 ^ c) (((3:ℕ)) * ((5:ℕ) ^ y) + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    rw [Finset.mem_union] at he
    rcases he with h | h
    · exact ht7 e h
    · exact ht21 e h
  have hsplit2 : sigma (((3:ℕ)) * ((5:ℕ) ^ y)) + t7.sum id + t21.sum id ≤
      Psi (3 * 5 ^ b * 7 ^ c) (((3:ℕ)) * ((5:ℕ) ^ y) + 1) := by
    rw [Nat.add_assoc, ← hsumfam]
    exact hsplit
  -- σ side: σ(D) = 5B − 1
  have hSDcop : ((3:ℕ)).Coprime ((5:ℕ) ^ y) := by
    have h0 : Nat.Coprime ((3:ℕ)) (5:ℕ) := by decide
    exact Nat.Coprime.pow_right y h0
  have hSDc : ↑((sigma (((3:ℕ)) * ((5:ℕ) ^ y)) : ℕ))
      = ↑((sigma ((3:ℕ)) : ℕ)) * ↑((sigma ((5:ℕ) ^ y)) : ℕ) := by
    exact_mod_cast sigma_mul_of_coprime hSDcop
  have hCs : ((sigma ((3:ℕ)) * sigma ((5:ℕ) ^ y) : ℕ) : ℤ)
      = ↑(sigma ((3:ℕ))) * ↑(sigma ((5:ℕ) ^ y)) :=
    Nat.cast_mul (sigma ((3:ℕ))) (sigma ((5:ℕ) ^ y))
  have hS3N : sigma ((3:ℕ)) = 4 := by
    have h := sigma_three_pow 1
    norm_num at h ⊢
    omega
  have hS3z : ↑(sigma ((3:ℕ))) = ((4:ℤ)) := by exact_mod_cast hS3N
  have hS5 : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) + 1 = ↑((5:ℕ) ^ (y + 1)) := by
    exact_mod_cast sigma_five_pow y
  have hP5z : ↑((5:ℕ) ^ (y + 1)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) := by exact_mod_cast hpp5
  have h4s : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) - 1 := by
    linarith [hS5, hP5z]
  have e1 : ↑((sigma (((3:ℕ)) * ((5:ℕ) ^ y)) : ℕ))
      = ((5:ℤ)) * ↑((5:ℕ) ^ y) - 1 := by
    rw [hSDc, hCs, hS3z, h4s]
  -- family sums: 4F₁ = 7(B−1), 4F₂ = 21(B₅−1)
  have hEN : ((4:ℕ)) * ∑ j ∈ Finset.range y, ((5:ℕ) ^ j) + 1 = (5:ℕ) ^ y := by
    rw [show (y:ℕ) = y - 1 + 1 from by omega]
    exact geom_sum_prime (p := (5:ℕ)) (by norm_num) (y - 1)
  have hEz : ((4:ℤ)) * (↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j))) + 1 = ↑((5:ℕ) ^ y) := by
    exact_mod_cast hEN
  have hE2 : ((4:ℤ)) * (↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j))) = ↑((5:ℕ) ^ y) - 1 := by
    linarith [hEz]
  have hENp : ((4:ℕ)) * ∑ j ∈ Finset.range (y - 1), ((5:ℕ) ^ j) + 1 = (5:ℕ) ^ (y - 1) := by
    rcases Nat.eq_zero_or_pos (y - 1) with hz | hp
    · rw [hz]
      simp
    · rw [show (y - 1) = ((y - 1) - 1) + 1 from by omega]
      exact geom_sum_prime (p := (5:ℕ)) (by norm_num) ((y - 1) - 1)
  have hEzp : ((4:ℤ)) * (↑(∑ j ∈ Finset.range (y - 1), ((5:ℕ) ^ j))) + 1
      = ↑((5:ℕ) ^ (y - 1)) := by
    exact_mod_cast hENp
  have hE2p : ((4:ℤ)) * (↑(∑ j ∈ Finset.range (y - 1), ((5:ℕ) ^ j)))
      = ↑((5:ℕ) ^ (y - 1)) - 1 := by
    linarith [hEzp]
  have hS7 : ↑(t7.sum id) = ((7:ℤ)) * ↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j)) := by
    rw [hfn7, Finset.sum_image hInj7]
    simp only [id_eq]
    rw [← Finset.mul_sum, Nat.cast_mul]
    norm_cast
  have hS21 : ↑(t21.sum id) = ((21:ℤ)) * ↑(∑ j ∈ Finset.range (y - 1), ((5:ℕ) ^ j)) := by
    rw [hfn21, Finset.sum_image hInj21]
    simp only [id_eq]
    rw [← Finset.mul_sum, Nat.cast_mul]
    norm_cast
  have eS7 : ((4:ℤ)) * ↑(t7.sum id) = ((7:ℤ)) * (↑((5:ℕ) ^ y) - 1) := by
    rw [hS7]
    have hrec : ((4:ℤ)) * (((7:ℤ)) * ↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j)))
        = ((7:ℤ)) * (((4:ℤ)) * ↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j))) := by ring
    rw [hrec, hE2]
  have eS21 : ((4:ℤ)) * ↑(t21.sum id) = ((21:ℤ)) * (↑((5:ℕ) ^ (y - 1)) - 1) := by
    rw [hS21]
    have hrec : ((4:ℤ)) * (((21:ℤ)) * ↑(∑ j ∈ Finset.range (y - 1), ((5:ℕ) ^ j)))
        = ((21:ℤ)) * (((4:ℤ)) * ↑(∑ j ∈ Finset.range (y - 1), ((5:ℕ) ^ j))) := by ring
    rw [hrec, hE2p]
  have hB5rel : ↑((5:ℕ) ^ y) = ((5:ℤ)) * ↑((5:ℕ) ^ (y - 1)) := by exact_mod_cast hpp5p
  have hX : ((3 * 5 ^ y : ℕ) : ℤ) = ((3:ℤ)) * ↑((5:ℕ) ^ y) :=
    Nat.cast_mul (3:ℕ) ((5:ℕ) ^ y)
  have nB : ((0:ℤ)) ≤ ↑((5:ℕ) ^ y) := Nat.cast_nonneg _
  have nB5 : ((0:ℤ)) ≤ ↑((5:ℕ) ^ (y - 1)) := Nat.cast_nonneg _
  calc ((2:ℤ)) * ↑(((3:ℕ)) * ((5:ℕ) ^ y)) - 24
      ≤ ((sigma (((3:ℕ)) * ((5:ℕ) ^ y)) : ℕ) + (t7.sum id : ℕ) + (t21.sum id : ℕ) : ℤ) := by
        linarith [e1, eS7, eS21, hB5rel, hX, nB, nB5]
    _ ≤ ((Psi (3 * 5 ^ b * 7 ^ c) (3 * 5 ^ y + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit2

/-- **`{3,5}` support, cell (iii) at `a ≥ 2`: the fully-saturated `D = 3^a·5^b`.**
    With `C := 3^{a−1}`, `B := 5^b`, `X := 3^a·5^b`, `A := 3^a`, the mixed 7-row
    family `{7·3^i·5^b : i < a−1}` plus σ(D) certify the star inequality:
    `8σD = 15X − 3A − 5B + 1`, `6Σ = 7X − 21B`, hence
    `48(σ+Σ) − 48(2D−24) = 50X − 18A − 198B + 1158 =
    50(A−9)(B−5) + 232A + 252B − 1092 ≥ 0` (bands `A ≥ 9`, `B ≥ 5`). -/
lemma star_357_class35_sat7 (a b c : ℕ) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) :
    (2 * (3 ^ a * 5 ^ b) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ a * 5 ^ b + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hPP3 : ((3:ℕ) ^ a) = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by
    have hshift : ((3:ℕ) ^ a) = ((3:ℕ) ^ (1 + (a - 1))) := by
      rw [show (1:ℕ) + (a - 1) = a from by omega]
    have hadd : ((3:ℕ) ^ (1 + (a - 1))) = ((3:ℕ) ^ 1) * ((3:ℕ) ^ (a - 1)) :=
      Nat.pow_add (3:ℕ) 1 (a - 1)
    calc ((3:ℕ) ^ a) = ((3:ℕ) ^ 1) * ((3:ℕ) ^ (a - 1)) := by rw [hshift, hadd]
      _ = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by rw [Nat.pow_one]
  have hpow7 : ((7:ℕ) ^ c) = ((7:ℕ)) * ((7:ℕ) ^ (c - 1)) := by
    have hshift : ((7:ℕ) ^ c) = ((7:ℕ) ^ (1 + (c - 1))) := by
      rw [show (1:ℕ) + (c - 1) = c from by omega]
    calc ((7:ℕ) ^ c) = ((7:ℕ) ^ 1) * ((7:ℕ) ^ (c - 1)) := by rw [hshift, Nat.pow_add]
      _ = ((7:ℕ)) * ((7:ℕ) ^ (c - 1)) := by rw [Nat.pow_one]
  have hDM : ((3:ℕ) ^ a) * ((5:ℕ) ^ b) ∣ 3 ^ a * 5 ^ b * 7 ^ c :=
    ⟨((7:ℕ) ^ c), by ring⟩
  have hnot7D : ¬ ((7:ℕ)) ∣ ((3:ℕ) ^ a) * ((5:ℕ) ^ b) := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime ((7:ℕ)))).mp h with ha | hb
    · exact cop_not_dvd_pow (by decide : Nat.Coprime ((7:ℕ)) ((3:ℕ)))
        (by norm_num : 1 < (7:ℕ)) ha
    · exact cop_not_dvd_pow (by decide : Nat.Coprime ((7:ℕ)) ((5:ℕ)))
        (by norm_num : 1 < (7:ℕ)) hb
  have hmem : ∀ i < a - 1,
      ((7:ℕ)) * ((3:ℕ) ^ i) * ((5:ℕ) ^ b) ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      ((7:ℕ)) * ((3:ℕ) ^ i) * ((5:ℕ) ^ b) ≤ ((3:ℕ) ^ a) * ((5:ℕ) ^ b) ∧
      ¬ (((7:ℕ)) * ((3:ℕ) ^ i) * ((5:ℕ) ^ b) ∣ ((3:ℕ) ^ a) * ((5:ℕ) ^ b)) := by
    intro i hi
    have hia : i ≤ a := by omega
    refine ⟨⟨((3:ℕ) ^ (a - i)) * ((7:ℕ) ^ (c - 1)), ?_⟩, ?_, ?_⟩
    · have h3ai : (3:ℕ) ^ a = ((3:ℕ) ^ i) * ((3:ℕ) ^ (a - i)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hia]
      rw [h3ai, hpow7]
      ring
    · have hi2 : i ≤ a - 2 := by omega
      have h9 : ((9:ℕ)) = ((3:ℕ) ^ 2) := by norm_num
      have hexp : ((7:ℕ)) * ((3:ℕ) ^ i) ≤ ((3:ℕ) ^ a) := by
        calc ((7:ℕ)) * ((3:ℕ) ^ i) ≤ ((7:ℕ)) * ((3:ℕ) ^ (a - 2)) :=
            Nat.mul_le_mul_left (7:ℕ)
              (Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) hi2)
          _ ≤ ((9:ℕ)) * ((3:ℕ) ^ (a - 2)) :=
            Nat.mul_le_mul_right ((3:ℕ) ^ (a - 2)) (by norm_num : (7:ℕ) ≤ (9:ℕ))
          _ = ((3:ℕ) ^ a) := by rw [h9, ← Nat.pow_add,
            show (2:ℕ) + (a - 2) = a from by omega]
      calc ((7:ℕ)) * ((3:ℕ) ^ i) * ((5:ℕ) ^ b) = (((7:ℕ)) * ((3:ℕ) ^ i)) * ((5:ℕ) ^ b) := rfl
        _ ≤ ((3:ℕ) ^ a) * ((5:ℕ) ^ b) := Nat.mul_le_mul_right ((5:ℕ) ^ b) hexp
    · intro hcon
      exact hnot7D (Nat.dvd_trans ⟨((3:ℕ) ^ i) * ((5:ℕ) ^ b), by ring⟩ hcon)
  set s7 : Finset ℕ :=
    Finset.image (fun i : ℕ => ((7:ℕ)) * ((3:ℕ) ^ i) * ((5:ℕ) ^ b))
      (Finset.range (a - 1)) with hfn7
  have hs7 : ∀ e ∈ s7, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ) ^ a) * ((5:ℕ) ^ b) ∧
      ¬ (e ∣ ((3:ℕ) ^ a) * ((5:ℕ) ^ b)) := by
    intro e he
    rw [hfn7, Finset.mem_image] at he
    rcases he with ⟨i, hi, rfl⟩
    exact hmem i (Finset.mem_range.mp hi)
  have hInj : Set.InjOn (fun i : ℕ => ((7:ℕ)) * ((3:ℕ) ^ i) * ((5:ℕ) ^ b))
      (↑(Finset.range (a - 1))) := by
    intro i hi k hk h3
    have h37 : ((7:ℕ)) * ((3:ℕ) ^ i) = ((7:ℕ)) * ((3:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (show ((5:ℕ) ^ b) ≠ 0 by positivity)) h3
    have h3eq : ((3:ℕ) ^ i) = ((3:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (show ((7:ℕ)) ≠ 0 by positivity)) h37
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (3:ℕ)) h3eq
  have hsplit : sigma (((3:ℕ) ^ a) * ((5:ℕ) ^ b)) + s7.sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (((3:ℕ) ^ a) * ((5:ℕ) ^ b) + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    exact hs7 e he
  -- σ side: 8σD = 15X − 3A − 5B + 1
  have hSDcop : ((3:ℕ) ^ a).Coprime ((5:ℕ) ^ b) := Nat.Coprime.pow a b (by decide)
  have hSDc : ↑((sigma (((3:ℕ) ^ a) * ((5:ℕ) ^ b)) : ℕ))
      = ↑((sigma ((3:ℕ) ^ a)) : ℕ) * ↑((sigma ((5:ℕ) ^ b)) : ℕ) := by
    exact_mod_cast sigma_mul_of_coprime hSDcop
  have hCs : ((sigma ((3:ℕ) ^ a) * sigma ((5:ℕ) ^ b) : ℕ) : ℤ)
      = ↑(sigma ((3:ℕ) ^ a)) * ↑(sigma ((5:ℕ) ^ b)) :=
    Nat.cast_mul (sigma ((3:ℕ) ^ a)) (sigma ((5:ℕ) ^ b))
  have hpp3 : ((3:ℕ) ^ (a + 1)) = ((3:ℕ)) * ((3:ℕ) ^ a) := by rw [Nat.pow_succ, mul_comm]
  have hSz : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ a) : ℕ)) + 1 = ↑((3:ℕ) ^ (a + 1)) := by
    exact_mod_cast sigma_three_pow a
  have hS5 : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ b) : ℕ)) + 1 = ↑((5:ℕ) ^ (b + 1)) := by
    exact_mod_cast sigma_five_pow b
  have hP3z : ↑((3:ℕ) ^ (a + 1)) = ((3:ℤ)) * ↑((3:ℕ) ^ a) := by exact_mod_cast hpp3
  have hP5z : ↑((5:ℕ) ^ (b + 1)) = ((5:ℤ)) * ↑((5:ℕ) ^ b) := by
    exact_mod_cast (by rw [Nat.pow_succ, mul_comm] : (5:ℕ) ^ (b + 1) = 5 * (5:ℕ) ^ b)
  have h2s : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ a) : ℕ)) = ((3:ℤ)) * ↑((3:ℕ) ^ a) - 1 := by
    linarith [hSz, hP3z]
  have h4s : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ b) : ℕ)) = ((5:ℤ)) * ↑((5:ℕ) ^ b) - 1 := by
    linarith [hS5, hP5z]
  have hC35 : ((3 ^ a * 5 ^ b : ℕ) : ℤ) = ↑((3:ℕ) ^ a) * ↑((5:ℕ) ^ b) :=
    Nat.cast_mul ((3:ℕ) ^ a) ((5:ℕ) ^ b)
  have e1 : ((8:ℤ)) * ↑((sigma (((3:ℕ) ^ a) * ((5:ℕ) ^ b)) : ℕ))
      = ((15:ℤ)) * ((3 ^ a * 5 ^ b : ℕ) : ℤ)
        - ((3:ℤ)) * ↑((3:ℕ) ^ a) - ((5:ℤ)) * ↑((5:ℕ) ^ b) + 1 := by
    have hp : (((2:ℤ)) * ↑((sigma ((3:ℕ) ^ a)) : ℕ)) * (((4:ℤ)) * ↑((sigma ((5:ℕ) ^ b)) : ℕ))
        = ((8:ℤ)) * (↑((sigma ((3:ℕ) ^ a)) : ℕ) * ↑((sigma ((5:ℕ) ^ b)) : ℕ)) := by
      ring
    rw [hSDc, hCs, ← hp, h2s, h4s, hC35]
    ring
  -- family side: 2Σ = (7B)(C−1), i.e. 6Σ = 7X − 21B
  have hGN : ((2:ℕ)) * ∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i) + 1 = (3:ℕ) ^ (a - 1) := by
    rw [show (a - 1) = (a - 2) + 1 from by omega]
    exact geom_sum_prime (p := (3:ℕ)) (by norm_num) (a - 2)
  have hGNz : ((2:ℤ)) * (↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i))) + 1
      = ↑((3:ℕ) ^ (a - 1)) := by
    exact_mod_cast hGN
  have hG2z : ((2:ℤ)) * (↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)))
      = ↑((3:ℕ) ^ (a - 1)) - 1 := by
    linarith [hGNz]
  have hSz2 : ↑(s7.sum id)
      = ↑((7:ℕ) * ((5:ℕ) ^ b)) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)) := by
    rw [hfn7, Finset.sum_image hInj]
    simp only [id_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hU : ↑((7:ℕ) * ((5:ℕ) ^ b)) = ((7:ℤ)) * ↑((5:ℕ) ^ b) :=
    Nat.cast_mul (7:ℕ) ((5:ℕ) ^ b)
  have e2S : ((2:ℤ)) * ↑(s7.sum id)
      = (((7:ℤ)) * ↑((5:ℕ) ^ b)) * (↑((3:ℕ) ^ (a - 1)) - 1) := by
    rw [hSz2, Nat.cast_mul, hU]
    have hf : ((2:ℤ)) * (((7:ℤ)) * ↑((5:ℕ) ^ b) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)))
        = (((7:ℤ)) * ↑((5:ℕ) ^ b)) *
          ((2:ℤ) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i))) := by ring
    rw [hf, hG2z]
  have hPa : ↑((3:ℕ) ^ a) = ((3:ℤ)) * ↑((3:ℕ) ^ (a - 1)) := by exact_mod_cast hPP3
  have hX3CB : ((3 ^ a * 5 ^ b : ℕ) : ℤ) = ((3:ℤ)) * ↑((3:ℕ) ^ (a - 1)) * ↑((5:ℕ) ^ b) := by
    rw [hC35, hPa]
  have eS : ((6:ℤ)) * ↑(s7.sum id)
      = ((7:ℤ)) * ((3 ^ a * 5 ^ b : ℕ) : ℤ) - ((21:ℤ)) * ↑((5:ℕ) ^ b) := by
    have h6 : ((6:ℤ)) * ↑(s7.sum id) = ((3:ℤ)) * (((2:ℤ)) * ↑(s7.sum id)) := by ring
    rw [h6, e2S, hX3CB]
    ring
  -- bands A ≥ 9, B ≥ 5 and the product slack 50(A−9)(B−5)
  have hA9 : ((9:ℤ)) ≤ ↑((3:ℕ) ^ a) := by
    have h9a : ((9:ℕ)) ≤ ((3:ℕ) ^ a) := by
      calc ((9:ℕ)) = ((3:ℕ) ^ 2) := by norm_num
        _ ≤ ((3:ℕ) ^ a) := Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) ha2
    exact_mod_cast h9a
  have hB5 : ((5:ℤ)) ≤ ↑((5:ℕ) ^ b) := by
    have h5b : ((5:ℕ)) ≤ ((5:ℕ) ^ b) := by
      calc ((5:ℕ)) = ((5:ℕ) ^ 1) := (Nat.pow_one 5).symm
        _ ≤ ((5:ℕ) ^ b) := Nat.pow_le_pow_right (by norm_num : 0 < (5:ℕ)) hb1
    exact_mod_cast h5b
  have nA : ((0:ℤ)) ≤ ↑((3:ℕ) ^ a) - 9 := by linarith [hA9]
  have nB : ((0:ℤ)) ≤ ↑((5:ℕ) ^ b) - 5 := by linarith [hB5]
  have hPR : ((0:ℤ)) ≤ (↑((3:ℕ) ^ a) - 9) * (↑((5:ℕ) ^ b) - 5) := mul_nonneg nA nB
  have hPS : ((0:ℤ)) ≤ ((50:ℤ)) * ((3 ^ a * 5 ^ b : ℕ) : ℤ)
      - ((18:ℤ)) * ↑((3:ℕ) ^ a) - ((198:ℤ)) * ↑((5:ℕ) ^ b) + ((1158:ℤ)) := by
    rw [hC35]
    have hID : ((50:ℤ)) * (↑((3:ℕ) ^ a) * ↑((5:ℕ) ^ b)) - ((18:ℤ)) * ↑((3:ℕ) ^ a)
        - ((198:ℤ)) * ↑((5:ℕ) ^ b) + ((1158:ℤ))
        = ((50:ℤ)) * ((↑((3:ℕ) ^ a) - 9) * (↑((5:ℕ) ^ b) - 5))
          + ((232:ℤ)) * ↑((3:ℕ) ^ a) + ((252:ℤ)) * ↑((5:ℕ) ^ b) - ((1092:ℤ)) := by
      ring
    linarith [hID, hPR, hA9]
  calc ((2:ℤ)) * ↑(((3:ℕ) ^ a) * ((5:ℕ) ^ b)) - 24
      ≤ ((sigma (((3:ℕ) ^ a) * ((5:ℕ) ^ b)) : ℕ) + (s7.sum id : ℕ) : ℤ) := by
        linarith [e1, eS, hPS]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ a * 5 ^ b + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

/-- **`{3,7}` support, cell (i): the `3`-exponent lives.**  For `D = 3^x·7^z` with
    `x, z ≥ 1`, `x < a`, `z ≤ c` inside the carrier `M = 3^a·5^b·7^c`, the one-step
    lift family `{3^{x+1}·7^j : j < z}` plus σ(D) certifies the star inequality:
    `12σ(D) = 21X − 3A − 7C + 1`, `6F = 3X − 3A`, hence
    `12(σ+F) − 12(2D−24) = 3X − 9A − 7C + 289 =
    3(A−3)(C−7) + 12A + 2C + 226 ≥ 0` (`A ≥ 3`, `C ≥ 7`). -/
lemma star_357_class37_lift3 (x z a b c : ℕ) (hx1 : 1 ≤ x) (hz1 : 1 ≤ z)
    (hxa : x < a) (hzc : z ≤ c) :
    (2 * (3 ^ x * 7 ^ z) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ x * 7 ^ z + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hpp3 : ((3:ℕ) ^ (x + 1)) = ((3:ℕ)) * ((3:ℕ) ^ x) := by rw [Nat.pow_succ, mul_comm]
  have hpp7 : ((7:ℕ) ^ (z + 1)) = ((7:ℕ)) * ((7:ℕ) ^ z) := by rw [Nat.pow_succ, mul_comm]
  have hAt : ¬ ((3:ℕ) ∣ (7:ℕ) ^ z) := cop_not_dvd_pow (by decide) (by norm_num)
  have hDM : ((3:ℕ) ^ x) * ((7:ℕ) ^ z) ∣ 3 ^ a * 5 ^ b * 7 ^ c := by
    have h3a : (3:ℕ) ^ a = ((3:ℕ) ^ x) * ((3:ℕ) ^ (a - x)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel (show x ≤ a from hxa.le)]
    have h7c : (7:ℕ) ^ c = ((7:ℕ) ^ z) * ((7:ℕ) ^ (c - z)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hzc]
    exact ⟨((3:ℕ) ^ (a - x)) * ((5:ℕ) ^ b) * ((7:ℕ) ^ (c - z)), by rw [h3a, h7c]; ring⟩
  have hmem : ∀ j < z, ((3:ℕ) ^ (x + 1)) * ((7:ℕ) ^ j) ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      ((3:ℕ) ^ (x + 1)) * ((7:ℕ) ^ j) ≤ ((3:ℕ) ^ x) * ((7:ℕ) ^ z) ∧
      ¬ (((3:ℕ) ^ (x + 1)) * ((7:ℕ) ^ j) ∣ ((3:ℕ) ^ x) * ((7:ℕ) ^ z)) := by
    intro j hj
    have hx1a : x + 1 ≤ a := by omega
    have hjc : j ≤ c := by omega
    refine ⟨⟨((3:ℕ) ^ (a - (x + 1))) * ((5:ℕ) ^ b) * ((7:ℕ) ^ (c - j)), ?_⟩, ?_, ?_⟩
    · have h3a2 : (3:ℕ) ^ a = ((3:ℕ) ^ (x + 1)) * ((3:ℕ) ^ (a - (x + 1))) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hx1a]
      have h7cj : (7:ℕ) ^ c = ((7:ℕ) ^ j) * ((7:ℕ) ^ (c - j)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hjc]
      rw [h3a2, h7cj]
      ring
    · have h37c : ((3:ℕ)) * ((7:ℕ) ^ j) ≤ ((7:ℕ)) * ((7:ℕ) ^ j) := by
        calc ((3:ℕ)) * ((7:ℕ) ^ j) = ((7:ℕ) ^ j) * ((3:ℕ)) := by ring
          _ ≤ ((7:ℕ) ^ j) * ((7:ℕ)) :=
            Nat.mul_le_mul_left _ (by norm_num : ((3:ℕ)) ≤ (7:ℕ))
          _ = ((7:ℕ)) * ((7:ℕ) ^ j) := by ring
      have hstep : ((3:ℕ) ^ x) * (((3:ℕ)) * ((7:ℕ) ^ j))
          ≤ ((3:ℕ) ^ x) * (((7:ℕ)) * ((7:ℕ) ^ j)) := Nat.mul_le_mul_left _ h37c
      have hP : ((7:ℕ)) * ((7:ℕ) ^ j) = ((7:ℕ) ^ (j + 1)) := by
        rw [Nat.mul_comm, Nat.pow_succ]
      have hmono : ((7:ℕ) ^ (j + 1)) ≤ ((7:ℕ) ^ z) :=
        Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) (by omega : j + 1 ≤ z)
      have hprod : ((3:ℕ) ^ (x + 1)) * ((7:ℕ) ^ j)
          = ((3:ℕ) ^ x) * (((3:ℕ)) * ((7:ℕ) ^ j)) := by
        rw [hpp3]
        ring
      calc ((3:ℕ) ^ (x + 1)) * ((7:ℕ) ^ j)
          = ((3:ℕ) ^ x) * (((3:ℕ)) * ((7:ℕ) ^ j)) := hprod
        _ ≤ ((3:ℕ) ^ x) * (((7:ℕ)) * ((7:ℕ) ^ j)) := hstep
        _ = ((3:ℕ) ^ x) * ((7:ℕ) ^ (j + 1)) := by rw [hP]
        _ ≤ ((3:ℕ) ^ x) * ((7:ℕ) ^ z) := Nat.mul_le_mul_left _ hmono
    · intro hcon
      have hd1 : ((3:ℕ) ^ (x + 1)) ∣ ((3:ℕ) ^ x) * ((7:ℕ) ^ z) :=
        Nat.dvd_trans ⟨((7:ℕ) ^ j), rfl⟩ hcon
      rcases hd1 with ⟨w, hw⟩
      have haux : ((3:ℕ) ^ x) * (((3:ℕ)) * w) = ((3:ℕ) ^ (x + 1)) * w := by
        rw [hpp3]
        ring
      have h2 : ((3:ℕ) ^ x) * (((3:ℕ)) * w) = ((3:ℕ) ^ x) * ((7:ℕ) ^ z) := by
        rw [haux, hw]
      have h3 : ((3:ℕ)) * w = ((7:ℕ) ^ z) :=
        Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_ne_zero (show ((3:ℕ) ^ x) ≠ 0 by positivity)) h2
      exact hAt ⟨w, h3.symm⟩
  set s3 : Finset ℕ :=
    Finset.image (fun j : ℕ => ((3:ℕ) ^ (x + 1)) * ((7:ℕ) ^ j)) (Finset.range z) with hfn3
  have hs3 : ∀ e ∈ s3, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ) ^ x) * ((7:ℕ) ^ z) ∧
      ¬ (e ∣ ((3:ℕ) ^ x) * ((7:ℕ) ^ z)) := by
    intro e he
    rw [hfn3, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem j (Finset.mem_range.mp hj)
  have hInj : Set.InjOn (fun j : ℕ => ((3:ℕ) ^ (x + 1)) * ((7:ℕ) ^ j))
      (↑(Finset.range z)) := by
    intro j hj k hk h3
    have h7eq : ((7:ℕ) ^ j) = ((7:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (show ((3:ℕ) ^ (x + 1)) ≠ 0 by positivity)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (7:ℕ)) h7eq
  have hsplit : sigma (((3:ℕ) ^ x) * ((7:ℕ) ^ z)) + s3.sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (((3:ℕ) ^ x) * ((7:ℕ) ^ z) + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    exact hs3 e he
  -- σ-product split and the two σ closed forms, in ℤ
  have hSDcop : ((3:ℕ) ^ x).Coprime ((7:ℕ) ^ z) := Nat.Coprime.pow x z (by decide)
  have hSDc : ↑((sigma (((3:ℕ) ^ x) * ((7:ℕ) ^ z)) : ℕ))
      = ↑((sigma ((3:ℕ) ^ x)) : ℕ) * ↑((sigma ((7:ℕ) ^ z)) : ℕ) := by
    exact_mod_cast sigma_mul_of_coprime hSDcop
  have hCs : ((sigma ((3:ℕ) ^ x) * sigma ((7:ℕ) ^ z) : ℕ) : ℤ)
      = ↑(sigma ((3:ℕ) ^ x)) * ↑(sigma ((7:ℕ) ^ z)) :=
    Nat.cast_mul (sigma ((3:ℕ) ^ x)) (sigma ((7:ℕ) ^ z))
  have hSz : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ x) : ℕ)) + 1 = ↑((3:ℕ) ^ (x + 1)) := by
    exact_mod_cast sigma_three_pow x
  have hS7 : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) + 1 = ↑((7:ℕ) ^ (z + 1)) := by
    exact_mod_cast sigma_seven_pow z
  have hP3z : ↑((3:ℕ) ^ (x + 1)) = ((3:ℤ)) * ↑((3:ℕ) ^ x) := by exact_mod_cast hpp3
  have hP7z : ↑((7:ℕ) ^ (z + 1)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) := by exact_mod_cast hpp7
  have h2s : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ x) : ℕ)) = ((3:ℤ)) * ↑((3:ℕ) ^ x) - 1 := by
    linarith [hSz, hP3z]
  have h6s : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) - 1 := by
    linarith [hS7, hP7z]
  -- composite atom X and the two big facts, in ℤ
  have hC37 : ((3 ^ x * 7 ^ z : ℕ) : ℤ) = ↑((3:ℕ) ^ x) * ↑((7:ℕ) ^ z) :=
    Nat.cast_mul ((3:ℕ) ^ x) ((7:ℕ) ^ z)
  have e1 : ((12:ℤ)) * ↑((sigma (((3:ℕ) ^ x) * ((7:ℕ) ^ z)) : ℕ))
      = ((21:ℤ)) * ((3 ^ x * 7 ^ z : ℕ) : ℤ)
        - ((3:ℤ)) * ↑((3:ℕ) ^ x) - ((7:ℤ)) * ↑((7:ℕ) ^ z) + 1 := by
    have hp : (((2:ℤ)) * ↑((sigma ((3:ℕ) ^ x)) : ℕ)) * (((6:ℤ)) * ↑((sigma ((7:ℕ) ^ z)) : ℕ))
        = ((12:ℤ)) * (↑((sigma ((3:ℕ) ^ x)) : ℕ) * ↑((sigma ((7:ℕ) ^ z)) : ℕ)) := by
      ring
    rw [hSDc, hCs, ← hp, h2s, h6s, hC37]
    ring
  -- the lift family in ℤ: 6F = 3X − 3A
  have hGN : ((6:ℕ)) * ∑ j ∈ Finset.range z, ((7:ℕ) ^ j) + 1 = (7:ℕ) ^ z := by
    rw [show (z:ℕ) = z - 1 + 1 from by omega]
    exact geom_sum_prime (p := (7:ℕ)) (by norm_num) (z - 1)
  have hGNz : ((6:ℤ)) * (↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j))) + 1 = ↑((7:ℕ) ^ z) := by
    exact_mod_cast hGN
  have hG6z : ((6:ℤ)) * (↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j))) = ↑((7:ℕ) ^ z) - 1 := by
    linarith [hGNz]
  have hFz : ↑(s3.sum id)
      = ↑((3:ℕ) ^ (x + 1)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j)) := by
    rw [hfn3, Finset.sum_image hInj]
    simp only [id_eq]
    exact_mod_cast (Finset.mul_sum _ _ _).symm
  have eS : ((6:ℤ)) * ↑(s3.sum id)
      = ((3:ℤ)) * ((3 ^ x * 7 ^ z : ℕ) : ℤ) - ((3:ℤ)) * ↑((3:ℕ) ^ x) := by
    rw [hFz, Nat.cast_mul]
    have hf : ((6:ℤ)) * (↑((3:ℕ) ^ (x + 1)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j)))
        = ↑((3:ℕ) ^ (x + 1)) *
          ((6:ℤ) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j))) := by ring
    rw [hf, hG6z, hP3z, hC37]
    ring
  -- band facts A ≥ 3, C ≥ 7 and the product slack 3(A−3)(C−7)
  have hA3 : ((3:ℤ)) ≤ ↑((3:ℕ) ^ x) := by
    have h3x : ((3:ℕ)) ≤ ((3:ℕ) ^ x) := by
      calc ((3:ℕ)) = ((3:ℕ) ^ 1) := (Nat.pow_one 3).symm
        _ ≤ ((3:ℕ) ^ x) := Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) (by omega : 1 ≤ x)
    exact_mod_cast h3x
  have hC7 : ((7:ℤ)) ≤ ↑((7:ℕ) ^ z) := by
    have h7z : ((7:ℕ)) ≤ ((7:ℕ) ^ z) := by
      calc ((7:ℕ)) = ((7:ℕ) ^ 1) := (Nat.pow_one 7).symm
        _ ≤ ((7:ℕ) ^ z) := Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) (by omega : 1 ≤ z)
    exact_mod_cast h7z
  have nA : ((0:ℤ)) ≤ ↑((3:ℕ) ^ x) - 3 := by linarith [hA3]
  have nC : ((0:ℤ)) ≤ ↑((7:ℕ) ^ z) - 7 := by linarith [hC7]
  have hPR : ((0:ℤ)) ≤ (↑((3:ℕ) ^ x) - 3) * (↑((7:ℕ) ^ z) - 7) := mul_nonneg nA nC
  have hPS : ((0:ℤ)) ≤ ((3:ℤ)) * ((3 ^ x * 7 ^ z : ℕ) : ℤ)
      - ((9:ℤ)) * ↑((3:ℕ) ^ x) - ((7:ℤ)) * ↑((7:ℕ) ^ z) + ((289:ℤ)) := by
    rw [hC37]
    have hID : ((3:ℤ)) * (↑((3:ℕ) ^ x) * ↑((7:ℕ) ^ z)) - ((9:ℤ)) * ↑((3:ℕ) ^ x)
        - ((7:ℤ)) * ↑((7:ℕ) ^ z) + ((289:ℤ))
        = ((3:ℤ)) * ((↑((3:ℕ) ^ x) - 3) * (↑((7:ℕ) ^ z) - 7))
          + ((12:ℤ)) * ↑((3:ℕ) ^ x) + ((2:ℤ)) * ↑((7:ℕ) ^ z) + ((226:ℤ)) := by
      ring
    linarith [hID, hPR]
  calc ((2:ℤ)) * ↑(((3:ℕ) ^ x) * ((7:ℕ) ^ z)) - 24
      ≤ ((sigma (((3:ℕ) ^ x) * ((7:ℕ) ^ z)) : ℕ) + (s3.sum id : ℕ) : ℤ) := by
        linarith [e1, eS, hPS, nA, nC]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ x * 7 ^ z + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

/-- **`{3,7}` support, cell (ii): `x = a`, `z < c`, `a ≥ 2`.**  For `D = 3^a·7^z` inside
    `M = 3^a·5^b·7^c`, the seven-lift family `{3^i·7^{z+1} : i < a − 1}` plus σ(D)
    certifies the star inequality: `12σD = 21X − 3A − 7C + 1`, `6F = 7X − 21C`, hence
    `12(σ+F) − 12(2D−24) = 11X − 3A − 49C + 289 =
    11(A−9)(C−7) + 74A + 50C − 404 ≥ 0` (`A ≥ 9`, `C ≥ 7`). -/
lemma star_357_class37_lift7 (z a b c : ℕ) (hz1 : 1 ≤ z) (ha2 : 2 ≤ a) (hzc : z < c) :
    (2 * (3 ^ a * 7 ^ z) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ a * 7 ^ z + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hpp7 : ((7:ℕ) ^ (z + 1)) = ((7:ℕ)) * ((7:ℕ) ^ z) := by rw [Nat.pow_succ, mul_comm]
  have hPP3 : ((3:ℕ) ^ a) = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by
    have hshift : ((3:ℕ) ^ a) = ((3:ℕ) ^ (1 + (a - 1))) := by
      rw [show (1:ℕ) + (a - 1) = a from by omega]
    have hadd : ((3:ℕ) ^ (1 + (a - 1))) = ((3:ℕ) ^ 1) * ((3:ℕ) ^ (a - 1)) :=
      Nat.pow_add (3:ℕ) 1 (a - 1)
    calc ((3:ℕ) ^ a) = ((3:ℕ) ^ 1) * ((3:ℕ) ^ (a - 1)) := by rw [hshift, hadd]
      _ = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by rw [Nat.pow_one]
  have hAt7 : ¬ ((7:ℕ) ∣ (3:ℕ) ^ a) :=
    cop_not_dvd_pow (by decide : Nat.Coprime ((7:ℕ)) ((3:ℕ))) (by norm_num : 1 < (7:ℕ))
  have hDM : ((3:ℕ) ^ a) * ((7:ℕ) ^ z) ∣ 3 ^ a * 5 ^ b * 7 ^ c := by
    have h7c : (7:ℕ) ^ c = ((7:ℕ) ^ z) * ((7:ℕ) ^ (c - z)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hzc.le]
    exact ⟨((5:ℕ) ^ b) * ((7:ℕ) ^ (c - z)), by rw [h7c]; ring⟩
  have hmem : ∀ i < a - 1, ((3:ℕ) ^ i) * ((7:ℕ) ^ (z + 1)) ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      ((3:ℕ) ^ i) * ((7:ℕ) ^ (z + 1)) ≤ ((3:ℕ) ^ a) * ((7:ℕ) ^ z) ∧
      ¬ (((3:ℕ) ^ i) * ((7:ℕ) ^ (z + 1)) ∣ ((3:ℕ) ^ a) * ((7:ℕ) ^ z)) := by
    intro i hi
    have hia : i ≤ a := by omega
    have hz1c : z + 1 ≤ c := by omega
    refine ⟨⟨((3:ℕ) ^ (a - i)) * ((5:ℕ) ^ b) * ((7:ℕ) ^ (c - (z + 1))), ?_⟩, ?_, ?_⟩
    · have h3ai : (3:ℕ) ^ a = ((3:ℕ) ^ i) * ((3:ℕ) ^ (a - i)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hia]
      have h7cz : (7:ℕ) ^ c = ((7:ℕ) ^ (z + 1)) * ((7:ℕ) ^ (c - (z + 1))) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hz1c]
      rw [h3ai, h7cz]
      ring
    · have h37i : ((3:ℕ) ^ i) * ((7:ℕ)) ≤ ((3:ℕ) ^ a) := by
        have hi2 : i ≤ a - 2 := by omega
        calc ((3:ℕ) ^ i) * ((7:ℕ)) ≤ ((3:ℕ) ^ (a - 2)) * ((7:ℕ)) :=
            Nat.mul_le_mul_right (7:ℕ)
              (Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) hi2)
          _ ≤ ((3:ℕ) ^ (a - 2)) * ((9:ℕ)) :=
            Nat.mul_le_mul_left ((3:ℕ) ^ (a - 2)) (by norm_num : (7:ℕ) ≤ (9:ℕ))
          _ = ((3:ℕ) ^ a) := by
            rw [show ((9:ℕ)) = ((3:ℕ) ^ 2) from by norm_num, ← Nat.pow_add,
              Nat.sub_add_cancel (by omega : 2 ≤ a)]
      calc ((3:ℕ) ^ i) * ((7:ℕ) ^ (z + 1))
          = ((7:ℕ) ^ z) * (((3:ℕ) ^ i) * ((7:ℕ))) := by rw [Nat.pow_succ]; ring
        _ ≤ ((7:ℕ) ^ z) * ((3:ℕ) ^ a) := Nat.mul_le_mul_left ((7:ℕ) ^ z) h37i
        _ = ((3:ℕ) ^ a) * ((7:ℕ) ^ z) := by ring
    · intro hcon
      have hd7 : ((7:ℕ) ^ (z + 1)) ∣ ((3:ℕ) ^ a) * ((7:ℕ) ^ z) :=
        Nat.dvd_trans ⟨((3:ℕ) ^ i), Nat.mul_comm _ _⟩ hcon
      rw [Nat.pow_succ, Nat.mul_comm ((3:ℕ) ^ a)] at hd7
      obtain ⟨t, ht⟩ := hd7
      have heq : (3:ℕ) ^ a = (7:ℕ) * t :=
        Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_ne_zero (show ((7:ℕ) ^ z) ≠ 0 by positivity))
          (ht.trans (Nat.mul_assoc _ _ _))
      exact hAt7 ⟨t, heq⟩
  set s7z : Finset ℕ :=
    Finset.image (fun i : ℕ => ((3:ℕ) ^ i) * ((7:ℕ) ^ (z + 1))) (Finset.range (a - 1))
      with hfn7z
  have hs7z : ∀ e ∈ s7z, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ) ^ a) * ((7:ℕ) ^ z) ∧
      ¬ (e ∣ ((3:ℕ) ^ a) * ((7:ℕ) ^ z)) := by
    intro e he
    rw [hfn7z, Finset.mem_image] at he
    rcases he with ⟨i, hi, rfl⟩
    exact hmem i (Finset.mem_range.mp hi)
  have hInj : Set.InjOn (fun i : ℕ => ((3:ℕ) ^ i) * ((7:ℕ) ^ (z + 1)))
      (↑(Finset.range (a - 1))) := by
    intro i hi k hk h3
    have h7eq : ((3:ℕ) ^ i) = ((3:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_right
        (Nat.pos_of_ne_zero (show ((7:ℕ) ^ (z + 1)) ≠ 0 by positivity)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (3:ℕ)) h7eq
  have hsplit : sigma (((3:ℕ) ^ a) * ((7:ℕ) ^ z)) + s7z.sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (((3:ℕ) ^ a) * ((7:ℕ) ^ z) + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    exact hs7z e he
  -- σ-product split and the two σ closed forms, in ℤ
  have hSDcop : ((3:ℕ) ^ a).Coprime ((7:ℕ) ^ z) := Nat.Coprime.pow a z (by decide)
  have hSDc : ↑((sigma (((3:ℕ) ^ a) * ((7:ℕ) ^ z)) : ℕ))
      = ↑((sigma ((3:ℕ) ^ a)) : ℕ) * ↑((sigma ((7:ℕ) ^ z)) : ℕ) := by
    exact_mod_cast sigma_mul_of_coprime hSDcop
  have hCs : ((sigma ((3:ℕ) ^ a) * sigma ((7:ℕ) ^ z) : ℕ) : ℤ)
      = ↑(sigma ((3:ℕ) ^ a)) * ↑(sigma ((7:ℕ) ^ z)) :=
    Nat.cast_mul (sigma ((3:ℕ) ^ a)) (sigma ((7:ℕ) ^ z))
  have hSz : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ a) : ℕ)) + 1 = ↑((3:ℕ) ^ (a + 1)) := by
    exact_mod_cast sigma_three_pow a
  have hS7 : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) + 1 = ↑((7:ℕ) ^ (z + 1)) := by
    exact_mod_cast sigma_seven_pow z
  have hpp3 : ((3:ℕ) ^ (a + 1)) = ((3:ℕ)) * ((3:ℕ) ^ a) := by rw [Nat.pow_succ, mul_comm]
  have hP3z : ↑((3:ℕ) ^ (a + 1)) = ((3:ℤ)) * ↑((3:ℕ) ^ a) := by exact_mod_cast hpp3
  have hP7z : ↑((7:ℕ) ^ (z + 1)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) := by exact_mod_cast hpp7
  have h2s : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ a) : ℕ)) = ((3:ℤ)) * ↑((3:ℕ) ^ a) - 1 := by
    linarith [hSz, hP3z]
  have h6s : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) - 1 := by
    linarith [hS7, hP7z]
  -- composite atom X and its split form
  have hC37 : ((3 ^ a * 7 ^ z : ℕ) : ℤ) = ↑((3:ℕ) ^ a) * ↑((7:ℕ) ^ z) :=
    Nat.cast_mul ((3:ℕ) ^ a) ((7:ℕ) ^ z)
  have e1 : ((12:ℤ)) * ↑((sigma (((3:ℕ) ^ a) * ((7:ℕ) ^ z)) : ℕ))
      = ((21:ℤ)) * ((3 ^ a * 7 ^ z : ℕ) : ℤ)
        - ((3:ℤ)) * ↑((3:ℕ) ^ a) - ((7:ℤ)) * ↑((7:ℕ) ^ z) + 1 := by
    have hp : (((2:ℤ)) * ↑((sigma ((3:ℕ) ^ a)) : ℕ)) * (((6:ℤ)) * ↑((sigma ((7:ℕ) ^ z)) : ℕ))
        = ((12:ℤ)) * (↑((sigma ((3:ℕ) ^ a)) : ℕ) * ↑((sigma ((7:ℕ) ^ z)) : ℕ)) := by
      ring
    rw [hSDc, hCs, ← hp, h2s, h6s, hC37]
    ring
  -- the lift family in ℤ: 6F = 7X − 21C
  have hGN : ((2:ℕ)) * ∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i) + 1 = (3:ℕ) ^ (a - 1) := by
    rw [show (a - 1) = (a - 2) + 1 from by omega]
    exact geom_sum_prime (p := (3:ℕ)) (by norm_num) (a - 2)
  have hGNz : ((2:ℤ)) * (↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i))) + 1
      = ↑((3:ℕ) ^ (a - 1)) := by
    exact_mod_cast hGN
  have hG2z : ((2:ℤ)) * (↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)))
      = ↑((3:ℕ) ^ (a - 1)) - 1 := by
    linarith [hGNz]
  have hSz2 : ↑(s7z.sum id)
      = ↑((7:ℕ) ^ (z + 1)) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)) := by
    rw [hfn7z, Finset.sum_image hInj]
    simp only [id_eq]
    rw [← Finset.sum_mul, Nat.mul_comm]
  have e2S : ((2:ℤ)) * ↑(s7z.sum id)
      = ↑((7:ℕ) ^ (z + 1)) * (↑((3:ℕ) ^ (a - 1)) - 1) := by
    rw [hSz2, Nat.cast_mul]
    have hf : ((2:ℤ)) * (↑((7:ℕ) ^ (z + 1)) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)))
        = ↑((7:ℕ) ^ (z + 1)) *
          ((2:ℤ) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i))) := by ring
    rw [hf, hG2z]
  have eS : ((6:ℤ)) * ↑(s7z.sum id)
      = ((7:ℤ)) * ((3 ^ a * 7 ^ z : ℕ) : ℤ) - ((21:ℤ)) * ↑((7:ℕ) ^ z) := by
    have h6 : ((6:ℤ)) * ↑(s7z.sum id) = ((3:ℤ)) * (((2:ℤ)) * ↑(s7z.sum id)) := by ring
    rw [h6, e2S, hP7z]
    have hPa : ↑((3:ℕ) ^ a) = ((3:ℤ)) * ↑((3:ℕ) ^ (a - 1)) := by exact_mod_cast hPP3
    rw [hC37, hPa]
    ring
  -- band facts A ≥ 9, C ≥ 7 and the product slack 11(A−9)(C−7)
  have hA9 : ((9:ℤ)) ≤ ↑((3:ℕ) ^ a) := by
    have h9a : ((9:ℕ)) ≤ ((3:ℕ) ^ a) := by
      calc ((9:ℕ)) = ((3:ℕ) ^ 2) := by norm_num
        _ ≤ ((3:ℕ) ^ a) := Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) ha2
    exact_mod_cast h9a
  have hC7 : ((7:ℤ)) ≤ ↑((7:ℕ) ^ z) := by
    have h7z : ((7:ℕ)) ≤ ((7:ℕ) ^ z) := by
      calc ((7:ℕ)) = ((7:ℕ) ^ 1) := (Nat.pow_one 7).symm
        _ ≤ ((7:ℕ) ^ z) := Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) (by omega : 1 ≤ z)
    exact_mod_cast h7z
  have nA : ((0:ℤ)) ≤ ↑((3:ℕ) ^ a) - 9 := by linarith [hA9]
  have nC : ((0:ℤ)) ≤ ↑((7:ℕ) ^ z) - 7 := by linarith [hC7]
  have hPR : ((0:ℤ)) ≤ (↑((3:ℕ) ^ a) - 9) * (↑((7:ℕ) ^ z) - 7) := mul_nonneg nA nC
  have hPS : ((0:ℤ)) ≤ ((11:ℤ)) * ((3 ^ a * 7 ^ z : ℕ) : ℤ)
      - ((3:ℤ)) * ↑((3:ℕ) ^ a) - ((49:ℤ)) * ↑((7:ℕ) ^ z) + ((289:ℤ)) := by
    rw [hC37]
    have hID : ((11:ℤ)) * (↑((3:ℕ) ^ a) * ↑((7:ℕ) ^ z)) - ((3:ℤ)) * ↑((3:ℕ) ^ a)
        - ((49:ℤ)) * ↑((7:ℕ) ^ z) + ((289:ℤ))
        = ((11:ℤ)) * ((↑((3:ℕ) ^ a) - 9) * (↑((7:ℕ) ^ z) - 7))
          + ((74:ℤ)) * ↑((3:ℕ) ^ a) + ((50:ℤ)) * ↑((7:ℕ) ^ z) - ((404:ℤ)) := by
      ring
    linarith [hID, hPR, hA9]
  calc ((2:ℤ)) * ↑(((3:ℕ) ^ a) * ((7:ℕ) ^ z)) - 24
      ≤ ((sigma (((3:ℕ) ^ a) * ((7:ℕ) ^ z)) : ℕ) + (s7z.sum id : ℕ) : ℤ) := by
        linarith [e1, eS, hPS]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ a * 7 ^ z + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

/-- **`{3,7}` support, cell (iii): fully saturated `D = 3^a·7^c`, `a ≥ 2`.**  The
    carrier's five-row family `{5·3^i·7^c : i < a − 1}` plus σ(D) certifies the star
    inequality: `12σD = 21X − 3A − 7C + 1`, `12F = 10X − 30C`, hence
    `12(σ+F) − 12(2D−24) = 7X − 3A − 37C + 289 =
    7(A−9)(C−7) + 46A + 26C − 152 ≥ 0` (`A ≥ 9`, `C ≥ 7`, `b ≥ 1`). -/
lemma star_357_class37_sat5 (a b c : ℕ) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) :
    (2 * (3 ^ a * 7 ^ c) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ a * 7 ^ c + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hPP3 : ((3:ℕ) ^ a) = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by
    have hshift : ((3:ℕ) ^ a) = ((3:ℕ) ^ (1 + (a - 1))) := by
      rw [show (1:ℕ) + (a - 1) = a from by omega]
    have hadd : ((3:ℕ) ^ (1 + (a - 1))) = ((3:ℕ) ^ 1) * ((3:ℕ) ^ (a - 1)) :=
      Nat.pow_add (3:ℕ) 1 (a - 1)
    calc ((3:ℕ) ^ a) = ((3:ℕ) ^ 1) * ((3:ℕ) ^ (a - 1)) := by rw [hshift, hadd]
      _ = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by rw [Nat.pow_one]
  have hpow5 : ((5:ℕ) ^ b) = ((5:ℕ)) * ((5:ℕ) ^ (b - 1)) := by
    have hshift : ((5:ℕ) ^ b) = ((5:ℕ) ^ (1 + (b - 1))) := by
      rw [show (1:ℕ) + (b - 1) = b from by omega]
    calc ((5:ℕ) ^ b) = ((5:ℕ) ^ 1) * ((5:ℕ) ^ (b - 1)) := by rw [hshift, Nat.pow_add]
      _ = ((5:ℕ)) * ((5:ℕ) ^ (b - 1)) := by rw [Nat.pow_one]
  have hDM : ((3:ℕ) ^ a) * ((7:ℕ) ^ c) ∣ 3 ^ a * 5 ^ b * 7 ^ c :=
    ⟨((5:ℕ) ^ b), by ring⟩
  have hnot5 : ¬ ((5:ℕ)) ∣ ((3:ℕ) ^ a) * ((7:ℕ) ^ c) := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime ((5:ℕ)))).mp h with h53 | h57
    · exact cop_not_dvd_pow (by decide : Nat.Coprime ((5:ℕ)) ((3:ℕ)))
        (by norm_num : 1 < (5:ℕ)) h53
    · exact cop_not_dvd_pow (by decide : Nat.Coprime ((5:ℕ)) ((7:ℕ)))
        (by norm_num : 1 < (5:ℕ)) h57
  have hmem : ∀ i < a - 1,
      ((5:ℕ)) * ((3:ℕ) ^ i) * ((7:ℕ) ^ c) ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      ((5:ℕ)) * ((3:ℕ) ^ i) * ((7:ℕ) ^ c) ≤ ((3:ℕ) ^ a) * ((7:ℕ) ^ c) ∧
      ¬ (((5:ℕ)) * ((3:ℕ) ^ i) * ((7:ℕ) ^ c) ∣ ((3:ℕ) ^ a) * ((7:ℕ) ^ c)) := by
    intro i hi
    have hia : i ≤ a := by omega
    refine ⟨⟨((3:ℕ) ^ (a - i)) * ((5:ℕ) ^ (b - 1)), ?_⟩, ?_, ?_⟩
    · have h3ai : (3:ℕ) ^ a = ((3:ℕ) ^ i) * ((3:ℕ) ^ (a - i)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hia]
      rw [h3ai, hpow5]
      ring
    · have hi2 : i ≤ a - 2 := by omega
      have h9 : ((9:ℕ)) = ((3:ℕ) ^ 2) := by norm_num
      have hexp : ((5:ℕ)) * ((3:ℕ) ^ i) ≤ ((3:ℕ) ^ a) := by
        calc ((5:ℕ)) * ((3:ℕ) ^ i) ≤ ((5:ℕ)) * ((3:ℕ) ^ (a - 2)) :=
            Nat.mul_le_mul_left (5:ℕ)
              (Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) hi2)
          _ ≤ ((9:ℕ)) * ((3:ℕ) ^ (a - 2)) :=
            Nat.mul_le_mul_right ((3:ℕ) ^ (a - 2)) (by norm_num : (5:ℕ) ≤ (9:ℕ))
          _ = ((3:ℕ) ^ a) := by rw [h9, ← Nat.pow_add,
            show (2:ℕ) + (a - 2) = a from by omega]
      calc ((5:ℕ)) * ((3:ℕ) ^ i) * ((7:ℕ) ^ c) = (((5:ℕ)) * ((3:ℕ) ^ i)) * ((7:ℕ) ^ c) := rfl
        _ ≤ ((3:ℕ) ^ a) * ((7:ℕ) ^ c) := Nat.mul_le_mul_right ((7:ℕ) ^ c) hexp
    · intro hcon
      exact hnot5 (Nat.dvd_trans ⟨((3:ℕ) ^ i) * ((7:ℕ) ^ c), by ring⟩ hcon)
  set s5c : Finset ℕ :=
    Finset.image (fun i : ℕ => ((5:ℕ)) * ((3:ℕ) ^ i) * ((7:ℕ) ^ c))
      (Finset.range (a - 1)) with hfn5c
  have hs5c : ∀ e ∈ s5c, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ) ^ a) * ((7:ℕ) ^ c) ∧
      ¬ (e ∣ ((3:ℕ) ^ a) * ((7:ℕ) ^ c)) := by
    intro e he
    rw [hfn5c, Finset.mem_image] at he
    rcases he with ⟨i, hi, rfl⟩
    exact hmem i (Finset.mem_range.mp hi)
  have hInj : Set.InjOn (fun i : ℕ => ((5:ℕ)) * ((3:ℕ) ^ i) * ((7:ℕ) ^ c))
      (↑(Finset.range (a - 1))) := by
    intro i hi k hk h3
    have h57 : ((5:ℕ)) * ((3:ℕ) ^ i) = ((5:ℕ)) * ((3:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (show ((7:ℕ) ^ c) ≠ 0 by positivity)) h3
    have h3eq : ((3:ℕ) ^ i) = ((3:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (show ((5:ℕ)) ≠ 0 by positivity)) h57
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (3:ℕ)) h3eq
  have hsplit : sigma (((3:ℕ) ^ a) * ((7:ℕ) ^ c)) + s5c.sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (((3:ℕ) ^ a) * ((7:ℕ) ^ c) + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    exact hs5c e he
  -- σ side: 12σD = 21X − 3A − 7C + 1
  have hSDcop : ((3:ℕ) ^ a).Coprime ((7:ℕ) ^ c) := Nat.Coprime.pow a c (by decide)
  have hSDc : ↑((sigma (((3:ℕ) ^ a) * ((7:ℕ) ^ c)) : ℕ))
      = ↑((sigma ((3:ℕ) ^ a)) : ℕ) * ↑((sigma ((7:ℕ) ^ c)) : ℕ) := by
    exact_mod_cast sigma_mul_of_coprime hSDcop
  have hCs : ((sigma ((3:ℕ) ^ a) * sigma ((7:ℕ) ^ c) : ℕ) : ℤ)
      = ↑(sigma ((3:ℕ) ^ a)) * ↑(sigma ((7:ℕ) ^ c)) :=
    Nat.cast_mul (sigma ((3:ℕ) ^ a)) (sigma ((7:ℕ) ^ c))
  have hpp3 : ((3:ℕ) ^ (a + 1)) = ((3:ℕ)) * ((3:ℕ) ^ a) := by rw [Nat.pow_succ, mul_comm]
  have hSz : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ a) : ℕ)) + 1 = ↑((3:ℕ) ^ (a + 1)) := by
    exact_mod_cast sigma_three_pow a
  have hS7 : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ c) : ℕ)) + 1 = ↑((7:ℕ) ^ (c + 1)) := by
    exact_mod_cast sigma_seven_pow c
  have hP3z : ↑((3:ℕ) ^ (a + 1)) = ((3:ℤ)) * ↑((3:ℕ) ^ a) := by exact_mod_cast hpp3
  have hP7z : ↑((7:ℕ) ^ (c + 1)) = ((7:ℤ)) * ↑((7:ℕ) ^ c) := by
    exact_mod_cast (by rw [Nat.pow_succ, mul_comm] : (7:ℕ) ^ (c + 1) = 7 * (7:ℕ) ^ c)
  have h2s : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ a) : ℕ)) = ((3:ℤ)) * ↑((3:ℕ) ^ a) - 1 := by
    linarith [hSz, hP3z]
  have h6s : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ c) : ℕ)) = ((7:ℤ)) * ↑((7:ℕ) ^ c) - 1 := by
    linarith [hS7, hP7z]
  have hC37 : ((3 ^ a * 7 ^ c : ℕ) : ℤ) = ↑((3:ℕ) ^ a) * ↑((7:ℕ) ^ c) :=
    Nat.cast_mul ((3:ℕ) ^ a) ((7:ℕ) ^ c)
  have e1 : ((12:ℤ)) * ↑((sigma (((3:ℕ) ^ a) * ((7:ℕ) ^ c)) : ℕ))
      = ((21:ℤ)) * ((3 ^ a * 7 ^ c : ℕ) : ℤ)
        - ((3:ℤ)) * ↑((3:ℕ) ^ a) - ((7:ℤ)) * ↑((7:ℕ) ^ c) + 1 := by
    have hp : (((2:ℤ)) * ↑((sigma ((3:ℕ) ^ a)) : ℕ)) * (((6:ℤ)) * ↑((sigma ((7:ℕ) ^ c)) : ℕ))
        = ((12:ℤ)) * (↑((sigma ((3:ℕ) ^ a)) : ℕ) * ↑((sigma ((7:ℕ) ^ c)) : ℕ)) := by
      ring
    rw [hSDc, hCs, ← hp, h2s, h6s, hC37]
    ring
  -- family side: 2F = (5C)(C₁−1), i.e. 12F = 10X − 30C
  have hGN : ((2:ℕ)) * ∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i) + 1 = (3:ℕ) ^ (a - 1) := by
    rw [show (a - 1) = (a - 2) + 1 from by omega]
    exact geom_sum_prime (p := (3:ℕ)) (by norm_num) (a - 2)
  have hGNz : ((2:ℤ)) * (↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i))) + 1
      = ↑((3:ℕ) ^ (a - 1)) := by
    exact_mod_cast hGN
  have hG2z : ((2:ℤ)) * (↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)))
      = ↑((3:ℕ) ^ (a - 1)) - 1 := by
    linarith [hGNz]
  have hSz2 : ↑(s5c.sum id)
      = ↑((5:ℕ) * ((7:ℕ) ^ c)) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)) := by
    rw [hfn5c, Finset.sum_image hInj]
    simp only [id_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hU : ↑((5:ℕ) * ((7:ℕ) ^ c)) = ((5:ℤ)) * ↑((7:ℕ) ^ c) :=
    Nat.cast_mul (5:ℕ) ((7:ℕ) ^ c)
  have e2S : ((2:ℤ)) * ↑(s5c.sum id)
      = (((5:ℤ)) * ↑((7:ℕ) ^ c)) * (↑((3:ℕ) ^ (a - 1)) - 1) := by
    rw [hSz2, Nat.cast_mul, hU]
    have hf : ((2:ℤ)) * (((5:ℤ)) * ↑((7:ℕ) ^ c) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)))
        = (((5:ℤ)) * ↑((7:ℕ) ^ c)) *
          ((2:ℤ) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i))) := by ring
    rw [hf, hG2z]
  have hPa : ↑((3:ℕ) ^ a) = ((3:ℤ)) * ↑((3:ℕ) ^ (a - 1)) := by exact_mod_cast hPP3
  have hX3C1C : ((3 ^ a * 7 ^ c : ℕ) : ℤ)
      = ((3:ℤ)) * ↑((3:ℕ) ^ (a - 1)) * ↑((7:ℕ) ^ c) := by
    rw [hC37, hPa]
  have eS : ((12:ℤ)) * ↑(s5c.sum id)
      = ((10:ℤ)) * ((3 ^ a * 7 ^ c : ℕ) : ℤ) - ((30:ℤ)) * ↑((7:ℕ) ^ c) := by
    have h12 : ((12:ℤ)) * ↑(s5c.sum id) = ((6:ℤ)) * (((2:ℤ)) * ↑(s5c.sum id)) := by ring
    rw [h12, e2S, hX3C1C]
    ring
  -- bands A ≥ 9, C ≥ 7 and the product slack 7(A−9)(C−7)
  have hA9 : ((9:ℤ)) ≤ ↑((3:ℕ) ^ a) := by
    have h9a : ((9:ℕ)) ≤ ((3:ℕ) ^ a) := by
      calc ((9:ℕ)) = ((3:ℕ) ^ 2) := by norm_num
        _ ≤ ((3:ℕ) ^ a) := Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) ha2
    exact_mod_cast h9a
  have hC7 : ((7:ℤ)) ≤ ↑((7:ℕ) ^ c) := by
    have h7c : ((7:ℕ)) ≤ ((7:ℕ) ^ c) := by
      calc ((7:ℕ)) = ((7:ℕ) ^ 1) := (Nat.pow_one 7).symm
        _ ≤ ((7:ℕ) ^ c) := Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) hc1
    exact_mod_cast h7c
  have nA : ((0:ℤ)) ≤ ↑((3:ℕ) ^ a) - 9 := by linarith [hA9]
  have nC : ((0:ℤ)) ≤ ↑((7:ℕ) ^ c) - 7 := by linarith [hC7]
  have hPR : ((0:ℤ)) ≤ (↑((3:ℕ) ^ a) - 9) * (↑((7:ℕ) ^ c) - 7) := mul_nonneg nA nC
  have hPS : ((0:ℤ)) ≤ ((7:ℤ)) * ((3 ^ a * 7 ^ c : ℕ) : ℤ)
      - ((3:ℤ)) * ↑((3:ℕ) ^ a) - ((37:ℤ)) * ↑((7:ℕ) ^ c) + ((289:ℤ)) := by
    rw [hC37]
    have hID : ((7:ℤ)) * (↑((3:ℕ) ^ a) * ↑((7:ℕ) ^ c)) - ((3:ℤ)) * ↑((3:ℕ) ^ a)
        - ((37:ℤ)) * ↑((7:ℕ) ^ c) + ((289:ℤ))
        = ((7:ℤ)) * ((↑((3:ℕ) ^ a) - 9) * (↑((7:ℕ) ^ c) - 7))
          + ((46:ℤ)) * ↑((3:ℕ) ^ a) + ((26:ℤ)) * ↑((7:ℕ) ^ c) - ((152:ℤ)) := by
      ring
    linarith [hID, hPR, hA9]
  calc ((2:ℤ)) * ↑(((3:ℕ) ^ a) * ((7:ℕ) ^ c)) - 24
      ≤ ((sigma (((3:ℕ) ^ a) * ((7:ℕ) ^ c)) : ℕ) + (s5c.sum id : ℕ) : ℤ) := by
        linarith [e1, eS, hPS]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ a * 7 ^ c + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

/-- **`{3,7}` support, the `a = 1` cells of (ii)/(iii).**  For `D = 3·7^z` (`z ≥ 1`,
    `z ≤ c`, `b ≥ 1`) inside `M = 3·5^b·7^c`, the two five-lift families
    `{5·7^j : j < z}` and `{15·7^j : j < z}` plus σ(D) certify the star inequality:
    `3σD = 14C − 2`, `6F₁ = 5(C−1)`, `6F₂ = 15(C−1)` with `C = 7^z`, hence
    `6(σ+F₁+F₂) − 6(2D−24) = 12C + 120 > 0` unconditionally. -/
lemma star_357_class37_a1 (z b c : ℕ) (hz1 : 1 ≤ z) (hz : z ≤ c) (hb1 : 1 ≤ b) :
    (2 * (3 * 7 ^ z) : ℤ) - 24 ≤
      ((Psi (3 * 5 ^ b * 7 ^ c) (3 * 7 ^ z + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 * 5 ^ b * 7 ^ c := by positivity
  have hpow5 : ((5:ℕ) ^ b) = ((5:ℕ)) * ((5:ℕ) ^ (b - 1)) := by
    have hshift : ((5:ℕ) ^ b) = ((5:ℕ) ^ (1 + (b - 1))) := by
      rw [show (1:ℕ) + (b - 1) = b from by omega]
    calc ((5:ℕ) ^ b) = ((5:ℕ) ^ 1) * ((5:ℕ) ^ (b - 1)) := by rw [hshift, Nat.pow_add]
      _ = ((5:ℕ)) * ((5:ℕ) ^ (b - 1)) := by rw [Nat.pow_one]
  have hDM : ((3:ℕ)) * ((7:ℕ) ^ z) ∣ 3 * 5 ^ b * 7 ^ c := by
    have h7c : (7:ℕ) ^ c = ((7:ℕ) ^ z) * ((7:ℕ) ^ (c - z)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hz]
    exact ⟨((5:ℕ) ^ b) * ((7:ℕ) ^ (c - z)), by rw [h7c]; ring⟩
  have hnot5 : ¬ ((5:ℕ)) ∣ ((3:ℕ)) * ((7:ℕ) ^ z) := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime ((5:ℕ)))).mp h with h53 | h57
    · exact absurd h53 (by
        intro hh
        have hle := Nat.le_of_dvd (by norm_num : (0:ℕ) < (3:ℕ)) hh
        omega)
    · exact cop_not_dvd_pow (by decide : Nat.Coprime ((5:ℕ)) ((7:ℕ)))
        (by norm_num : 1 < (5:ℕ)) h57
  have hmem5 : ∀ j < z, ((5:ℕ)) * ((7:ℕ) ^ j) ∣ 3 * 5 ^ b * 7 ^ c ∧
      ((5:ℕ)) * ((7:ℕ) ^ j) ≤ ((3:ℕ)) * ((7:ℕ) ^ z) ∧
      ¬ (((5:ℕ)) * ((7:ℕ) ^ j) ∣ ((3:ℕ)) * ((7:ℕ) ^ z)) := by
    intro j hj
    have hjc : j ≤ c := by omega
    refine ⟨⟨((3:ℕ)) * ((5:ℕ) ^ (b - 1)) * ((7:ℕ) ^ (c - j)), ?_⟩, ?_, ?_⟩
    · have h7cj : (7:ℕ) ^ c = ((7:ℕ) ^ j) * ((7:ℕ) ^ (c - j)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hjc]
      rw [h7cj, hpow5]
      ring
    · have h57 : ((5:ℕ)) * ((7:ℕ) ^ j) ≤ ((5:ℕ)) * ((7:ℕ) ^ (z - 1)) :=
        Nat.mul_le_mul_left (5:ℕ)
          (Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) (by omega : j ≤ z - 1))
      have h7z : ((5:ℕ)) * ((7:ℕ) ^ (z - 1)) ≤ ((3:ℕ)) * ((7:ℕ) ^ z) := by
        have hpp7 : ((7:ℕ) ^ z) = ((7:ℕ)) * ((7:ℕ) ^ (z - 1)) := by
          have hshift : ((7:ℕ) ^ z) = ((7:ℕ) ^ (1 + (z - 1))) := by
            rw [show (1:ℕ) + (z - 1) = z from by omega]
          calc ((7:ℕ) ^ z) = ((7:ℕ) ^ 1) * ((7:ℕ) ^ (z - 1)) := by rw [hshift, Nat.pow_add]
            _ = ((7:ℕ)) * ((7:ℕ) ^ (z - 1)) := by rw [Nat.pow_one]
        have h21 : ((21:ℕ)) = (3:ℕ) * (7:ℕ) := by norm_num
        calc ((5:ℕ)) * ((7:ℕ) ^ (z - 1)) ≤ ((21:ℕ)) * ((7:ℕ) ^ (z - 1)) :=
            Nat.mul_le_mul_right ((7:ℕ) ^ (z - 1)) (by norm_num : (5:ℕ) ≤ (21:ℕ))
          _ = ((3:ℕ)) * ((7:ℕ) ^ z) := by rw [h21, Nat.mul_assoc, ← hpp7]
      calc ((5:ℕ)) * ((7:ℕ) ^ j) ≤ ((5:ℕ)) * ((7:ℕ) ^ (z - 1)) := h57
        _ ≤ ((3:ℕ)) * ((7:ℕ) ^ z) := h7z
    · intro hcon
      exact hnot5 (Nat.dvd_trans ⟨((7:ℕ) ^ j), rfl⟩ hcon)
  have hmem15 : ∀ j < z, ((15:ℕ)) * ((7:ℕ) ^ j) ∣ 3 * 5 ^ b * 7 ^ c ∧
      ((15:ℕ)) * ((7:ℕ) ^ j) ≤ ((3:ℕ)) * ((7:ℕ) ^ z) ∧
      ¬ (((15:ℕ)) * ((7:ℕ) ^ j) ∣ ((3:ℕ)) * ((7:ℕ) ^ z)) := by
    intro j hj
    have hjc : j ≤ c := by omega
    refine ⟨⟨((5:ℕ) ^ (b - 1)) * ((7:ℕ) ^ (c - j)), ?_⟩, ?_, ?_⟩
    · have h7cj : (7:ℕ) ^ c = ((7:ℕ) ^ j) * ((7:ℕ) ^ (c - j)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hjc]
      have h15 : ((15:ℕ)) = (3:ℕ) * (5:ℕ) := by norm_num
      rw [h7cj, hpow5, h15]
      ring
    · have h : ((5:ℕ)) * ((7:ℕ) ^ j) ≤ ((7:ℕ) ^ z) := by
        have hpp7 : ((7:ℕ) ^ z) = ((7:ℕ)) * ((7:ℕ) ^ (z - 1)) := by
          have hshift : ((7:ℕ) ^ z) = ((7:ℕ) ^ (1 + (z - 1))) := by
            rw [show (1:ℕ) + (z - 1) = z from by omega]
          calc ((7:ℕ) ^ z) = ((7:ℕ) ^ 1) * ((7:ℕ) ^ (z - 1)) := by rw [hshift, Nat.pow_add]
            _ = ((7:ℕ)) * ((7:ℕ) ^ (z - 1)) := by rw [Nat.pow_one]
        calc ((5:ℕ)) * ((7:ℕ) ^ j) ≤ ((5:ℕ)) * ((7:ℕ) ^ (z - 1)) :=
            Nat.mul_le_mul_left (5:ℕ)
              (Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) (by omega : j ≤ z - 1))
          _ ≤ ((7:ℕ)) * ((7:ℕ) ^ (z - 1)) :=
            Nat.mul_le_mul_right ((7:ℕ) ^ (z - 1)) (by norm_num : (5:ℕ) ≤ (7:ℕ))
          _ = ((7:ℕ) ^ z) := by rw [hpp7]
      calc ((15:ℕ)) * ((7:ℕ) ^ j) = ((3:ℕ)) * (((5:ℕ)) * ((7:ℕ) ^ j)) := by ring
        _ ≤ ((3:ℕ)) * ((7:ℕ) ^ z) := Nat.mul_le_mul_left (3:ℕ) h
    · intro hcon
      exact hnot5 (Nat.dvd_trans ⟨((3:ℕ) * (7:ℕ) ^ j), by ring⟩ hcon)
  set t5 : Finset ℕ :=
    Finset.image (fun j : ℕ => ((5:ℕ)) * ((7:ℕ) ^ j)) (Finset.range z) with hfn5
  set t15 : Finset ℕ :=
    Finset.image (fun j : ℕ => ((15:ℕ)) * ((7:ℕ) ^ j)) (Finset.range z) with hfn15
  have ht5 : ∀ e ∈ t5, e ∣ 3 * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ)) * ((7:ℕ) ^ z) ∧
      ¬ (e ∣ ((3:ℕ)) * ((7:ℕ) ^ z)) := by
    intro e he
    rw [hfn5, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem5 j (Finset.mem_range.mp hj)
  have ht15 : ∀ e ∈ t15, e ∣ 3 * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ)) * ((7:ℕ) ^ z) ∧
      ¬ (e ∣ ((3:ℕ)) * ((7:ℕ) ^ z)) := by
    intro e he
    rw [hfn15, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem15 j (Finset.mem_range.mp hj)
  have hInj5 : Set.InjOn (fun j : ℕ => ((5:ℕ)) * ((7:ℕ) ^ j)) (↑(Finset.range z)) := by
    intro j hj k hk h3
    have h7eq : ((7:ℕ) ^ j) = ((7:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (show ((5:ℕ)) ≠ 0 by positivity)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (7:ℕ)) h7eq
  have hInj15 : Set.InjOn (fun j : ℕ => ((15:ℕ)) * ((7:ℕ) ^ j)) (↑(Finset.range z)) := by
    intro j hj k hk h3
    have h7eq : ((7:ℕ) ^ j) = ((7:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (show ((15:ℕ)) ≠ 0 by positivity)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (7:ℕ)) h7eq
  have hdisj : Disjoint t5 t15 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [hfn5, Finset.mem_image] at hx1
    rw [hfn15, Finset.mem_image] at hx2
    rcases hx1 with ⟨j, _, hxj⟩
    rcases hx2 with ⟨k, _, hxk⟩
    have hmul : ((15:ℕ)) * ((7:ℕ) ^ k) = ((5:ℕ)) * (((3:ℕ)) * ((7:ℕ) ^ k)) := by ring
    have heq : ((5:ℕ)) * ((7:ℕ) ^ j) = ((5:ℕ)) * (((3:ℕ)) * ((7:ℕ) ^ k)) :=
      hxj.trans (hxk.symm.trans hmul)
    have h7eq : ((7:ℕ) ^ j) = ((3:ℕ)) * ((7:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : (0:ℕ) < (5:ℕ)) heq
    exact cop_not_dvd_pow (by decide : Nat.Coprime ((3:ℕ)) ((7:ℕ)))
      (by norm_num : 1 < (3:ℕ)) ⟨(7:ℕ) ^ k, h7eq⟩
  have hsumfam : (t5 ∪ t15).sum id = t5.sum id + t15.sum id :=
    Finset.sum_union hdisj
  have hsplit : sigma (((3:ℕ)) * ((7:ℕ) ^ z)) + (t5 ∪ t15).sum id ≤
      Psi (3 * 5 ^ b * 7 ^ c) (((3:ℕ)) * ((7:ℕ) ^ z) + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    rw [Finset.mem_union] at he
    rcases he with h | h
    · exact ht5 e h
    · exact ht15 e h
  have hsplit2 : sigma (((3:ℕ)) * ((7:ℕ) ^ z)) + t5.sum id + t15.sum id ≤
      Psi (3 * 5 ^ b * 7 ^ c) (((3:ℕ)) * ((7:ℕ) ^ z) + 1) := by
    rw [Nat.add_assoc, ← hsumfam]
    exact hsplit
  -- σ side: 3σD = 14C − 2
  have hSDcop : ((3:ℕ)).Coprime ((7:ℕ) ^ z) := by
    have h0 : Nat.Coprime ((3:ℕ)) (7:ℕ) := by decide
    exact Nat.Coprime.pow_right z h0
  have hSDc : ↑((sigma (((3:ℕ)) * ((7:ℕ) ^ z)) : ℕ))
      = ↑((sigma ((3:ℕ)) : ℕ)) * ↑((sigma ((7:ℕ) ^ z)) : ℕ) := by
    exact_mod_cast sigma_mul_of_coprime hSDcop
  have hCs : ((sigma ((3:ℕ)) * sigma ((7:ℕ) ^ z) : ℕ) : ℤ)
      = ↑(sigma ((3:ℕ))) * ↑(sigma ((7:ℕ) ^ z)) :=
    Nat.cast_mul (sigma ((3:ℕ))) (sigma ((7:ℕ) ^ z))
  have hS3N : sigma ((3:ℕ)) = 4 := by
    have h := sigma_three_pow 1
    norm_num at h ⊢
    omega
  have hS3z : ↑(sigma ((3:ℕ))) = ((4:ℤ)) := by exact_mod_cast hS3N
  have hS7 : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) + 1 = ↑((7:ℕ) ^ (z + 1)) := by
    exact_mod_cast sigma_seven_pow z
  have hP7z : ↑((7:ℕ) ^ (z + 1)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) := by
    exact_mod_cast (by rw [Nat.pow_succ, mul_comm] : (7:ℕ) ^ (z + 1) = 7 * (7:ℕ) ^ z)
  have h6s : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) - 1 := by
    linarith [hS7, hP7z]
  have e1 : ((3:ℤ)) * ↑((sigma (((3:ℕ)) * ((7:ℕ) ^ z)) : ℕ))
      = ((14:ℤ)) * ↑((7:ℕ) ^ z) - 2 := by
    rw [hSDc, hCs, hS3z]
    have h34 : ((3:ℤ)) * (((4:ℤ)) * ↑(sigma ((7:ℕ) ^ z)))
        = ((2:ℤ)) * (((6:ℤ)) * ↑(sigma ((7:ℕ) ^ z))) := by ring
    rw [h34, h6s]
    ring
  -- family sums: 6F₁ = 5(C−1), 6F₂ = 15(C−1)
  have hGN : ((6:ℕ)) * ∑ j ∈ Finset.range z, ((7:ℕ) ^ j) + 1 = (7:ℕ) ^ z := by
    rw [show (z:ℕ) = z - 1 + 1 from by omega]
    exact geom_sum_prime (p := (7:ℕ)) (by norm_num) (z - 1)
  have hGNz : ((6:ℤ)) * (↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j))) + 1 = ↑((7:ℕ) ^ z) := by
    exact_mod_cast hGN
  have hG6z : ((6:ℤ)) * (↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j))) = ↑((7:ℕ) ^ z) - 1 := by
    linarith [hGNz]
  have hS5c : ↑(t5.sum id) = ((5:ℤ)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j)) := by
    rw [hfn5, Finset.sum_image hInj5]
    simp only [id_eq]
    rw [← Finset.mul_sum, Nat.cast_mul]
    norm_cast
  have hS15c : ↑(t15.sum id) = ((15:ℤ)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j)) := by
    rw [hfn15, Finset.sum_image hInj15]
    simp only [id_eq]
    rw [← Finset.mul_sum, Nat.cast_mul]
    norm_cast
  have eS5 : ((6:ℤ)) * ↑(t5.sum id) = ((5:ℤ)) * (↑((7:ℕ) ^ z) - 1) := by
    rw [hS5c]
    have hrec : ((6:ℤ)) * (((5:ℤ)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j)))
        = ((5:ℤ)) * (((6:ℤ)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j))) := by ring
    rw [hrec, hG6z]
  have eS15 : ((6:ℤ)) * ↑(t15.sum id) = ((15:ℤ)) * (↑((7:ℕ) ^ z) - 1) := by
    rw [hS15c]
    have hrec : ((6:ℤ)) * (((15:ℤ)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j)))
        = ((15:ℤ)) * (((6:ℤ)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j))) := by ring
    rw [hrec, hG6z]
  have hX : ((3 * 7 ^ z : ℕ) : ℤ) = ((3:ℤ)) * ↑((7:ℕ) ^ z) :=
    Nat.cast_mul (3:ℕ) ((7:ℕ) ^ z)
  have nC : ((0:ℤ)) ≤ ↑((7:ℕ) ^ z) := Nat.cast_nonneg _
  calc ((2:ℤ)) * ↑(((3:ℕ)) * ((7:ℕ) ^ z)) - 24
      ≤ ((sigma (((3:ℕ)) * ((7:ℕ) ^ z)) : ℕ) + (t5.sum id : ℕ) + (t15.sum id : ℕ) : ℤ) := by
        linarith [e1, eS5, eS15, hX, nC]
    _ ≤ ((Psi (3 * 5 ^ b * 7 ^ c) (3 * 7 ^ z + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit2

/-- **`{5,7}` support: one row family closes ALL cells.**  For `D = 5^y·7^z`
    (`y, z ≥ 1`, `y ≤ b`, `z ≤ c`) inside the carrier `M = 3^a·5^b·7^c` (`a ≥ 1`),
    the three-row family `{3·5^i·7^z : i < y}` plus σ(D) certifies the star
    inequality: `24σD = 35X − 5B − 7C + 1`, `24F = 18X − 18C`, hence
    `24(σ+F) − 24(2D−24) = 5X − 5B − 25C + 577 = 5(B−5)(C−7) + 30B + 402 ≥ 0`
    (`B ≥ 5`, `C ≥ 7`).  The multiplier `3 ≤ 5` makes `3·5^{y−1} ≤ 5^y` hold
    without an exponent gap, so this single family works whether `y < b` or
    `y = b`, `z < c` or `z = c` — cells (i), (ii) and (iii) at once. -/
lemma star_357_class57_row3 (y z a b c : ℕ) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hyb : y ≤ b) (hzc : z ≤ c) (ha1 : 1 ≤ a) :
    (2 * (5 ^ y * 7 ^ z) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (5 ^ y * 7 ^ z + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hpow3 : ((3:ℕ) ^ a) = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by
    have hshift : ((3:ℕ) ^ a) = ((3:ℕ) ^ (1 + (a - 1))) := by
      rw [show (1:ℕ) + (a - 1) = a from by omega]
    calc ((3:ℕ) ^ a) = ((3:ℕ) ^ 1) * ((3:ℕ) ^ (a - 1)) := by rw [hshift, Nat.pow_add]
      _ = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by rw [Nat.pow_one]
  have hDM : ((5:ℕ) ^ y) * ((7:ℕ) ^ z) ∣ 3 ^ a * 5 ^ b * 7 ^ c := by
    have h5b : (5:ℕ) ^ b = ((5:ℕ) ^ y) * ((5:ℕ) ^ (b - y)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hyb]
    have h7c : (7:ℕ) ^ c = ((7:ℕ) ^ z) * ((7:ℕ) ^ (c - z)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hzc]
    exact ⟨((3:ℕ) ^ a) * ((5:ℕ) ^ (b - y)) * ((7:ℕ) ^ (c - z)), by rw [h5b, h7c]; ring⟩
  have hnot3 : ¬ ((3:ℕ)) ∣ ((5:ℕ) ^ y) * ((7:ℕ) ^ z) := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime ((3:ℕ)))).mp h with h35 | h37
    · exact cop_not_dvd_pow (by decide : Nat.Coprime ((3:ℕ)) ((5:ℕ)))
        (by norm_num : 1 < (3:ℕ)) h35
    · exact cop_not_dvd_pow (by decide : Nat.Coprime ((3:ℕ)) ((7:ℕ)))
        (by norm_num : 1 < (3:ℕ)) h37
  have hmem : ∀ i < y,
      ((3:ℕ)) * ((7:ℕ) ^ z) * ((5:ℕ) ^ i) ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      ((3:ℕ)) * ((7:ℕ) ^ z) * ((5:ℕ) ^ i) ≤ ((5:ℕ) ^ y) * ((7:ℕ) ^ z) ∧
      ¬ (((3:ℕ)) * ((7:ℕ) ^ z) * ((5:ℕ) ^ i) ∣ ((5:ℕ) ^ y) * ((7:ℕ) ^ z)) := by
    intro i hi
    have hib : i ≤ b := by omega
    have hzc' : z ≤ c := hzc
    refine ⟨⟨((3:ℕ) ^ (a - 1)) * ((5:ℕ) ^ (b - i)) * ((7:ℕ) ^ (c - z)), ?_⟩, ?_, ?_⟩
    · have h5bi : (5:ℕ) ^ b = ((5:ℕ) ^ i) * ((5:ℕ) ^ (b - i)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hib]
      have h7cz : (7:ℕ) ^ c = ((7:ℕ) ^ z) * ((7:ℕ) ^ (c - z)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hzc']
      rw [hpow3, h5bi, h7cz]
      ring
    · have hpp5 : ((5:ℕ) ^ y) = ((5:ℕ)) * ((5:ℕ) ^ (y - 1)) := by
        have hshift : ((5:ℕ) ^ y) = ((5:ℕ) ^ (1 + (y - 1))) := by
          rw [show (1:ℕ) + (y - 1) = y from by omega]
        calc ((5:ℕ) ^ y) = ((5:ℕ) ^ 1) * ((5:ℕ) ^ (y - 1)) := by rw [hshift, Nat.pow_add]
          _ = ((5:ℕ)) * ((5:ℕ) ^ (y - 1)) := by rw [Nat.pow_one]
      have h35i : ((3:ℕ)) * ((5:ℕ) ^ i) ≤ ((5:ℕ) ^ y) := by
        calc ((3:ℕ)) * ((5:ℕ) ^ i) ≤ ((3:ℕ)) * ((5:ℕ) ^ (y - 1)) :=
            Nat.mul_le_mul_left (3:ℕ)
              (Nat.pow_le_pow_right (by norm_num : 0 < (5:ℕ)) (by omega : i ≤ y - 1))
          _ ≤ ((5:ℕ)) * ((5:ℕ) ^ (y - 1)) :=
            Nat.mul_le_mul_right ((5:ℕ) ^ (y - 1)) (by norm_num : (3:ℕ) ≤ (5:ℕ))
          _ = ((5:ℕ) ^ y) := by rw [← hpp5]
      calc ((3:ℕ)) * ((7:ℕ) ^ z) * ((5:ℕ) ^ i)
          = ((7:ℕ) ^ z) * (((3:ℕ)) * ((5:ℕ) ^ i)) := by ring
        _ ≤ ((7:ℕ) ^ z) * ((5:ℕ) ^ y) := Nat.mul_le_mul_left ((7:ℕ) ^ z) h35i
        _ = ((5:ℕ) ^ y) * ((7:ℕ) ^ z) := by ring
    · intro hcon
      exact hnot3 (Nat.dvd_trans ⟨((7:ℕ) ^ z) * ((5:ℕ) ^ i), by ring⟩ hcon)
  set s3r : Finset ℕ :=
    Finset.image (fun i : ℕ => ((3:ℕ)) * ((7:ℕ) ^ z) * ((5:ℕ) ^ i)) (Finset.range y)
      with hfn3r
  have hs3r : ∀ e ∈ s3r, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      e ≤ ((5:ℕ) ^ y) * ((7:ℕ) ^ z) ∧
      ¬ (e ∣ ((5:ℕ) ^ y) * ((7:ℕ) ^ z)) := by
    intro e he
    rw [hfn3r, Finset.mem_image] at he
    rcases he with ⟨i, hi, rfl⟩
    exact hmem i (Finset.mem_range.mp hi)
  have hInj : Set.InjOn (fun i : ℕ => ((3:ℕ)) * ((7:ℕ) ^ z) * ((5:ℕ) ^ i))
      (↑(Finset.range y)) := by
    intro i hi k hk h3
    have h5eq : ((5:ℕ) ^ i) = ((5:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (show ((3:ℕ)) * ((7:ℕ) ^ z) ≠ 0 by positivity)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (5:ℕ)) h5eq
  have hsplit : sigma (((5:ℕ) ^ y) * ((7:ℕ) ^ z)) + s3r.sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (((5:ℕ) ^ y) * ((7:ℕ) ^ z) + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    exact hs3r e he
  -- σ side: 24σD = 35X − 5B − 7C + 1
  have hSDcop : ((5:ℕ) ^ y).Coprime ((7:ℕ) ^ z) := Nat.Coprime.pow y z (by decide)
  have hSDc : ↑((sigma (((5:ℕ) ^ y) * ((7:ℕ) ^ z)) : ℕ))
      = ↑((sigma ((5:ℕ) ^ y)) : ℕ) * ↑((sigma ((7:ℕ) ^ z)) : ℕ) := by
    exact_mod_cast sigma_mul_of_coprime hSDcop
  have hCs : ((sigma ((5:ℕ) ^ y) * sigma ((7:ℕ) ^ z) : ℕ) : ℤ)
      = ↑(sigma ((5:ℕ) ^ y)) * ↑(sigma ((7:ℕ) ^ z)) :=
    Nat.cast_mul (sigma ((5:ℕ) ^ y)) (sigma ((7:ℕ) ^ z))
  have hpp5 : ((5:ℕ) ^ (y + 1)) = ((5:ℕ)) * ((5:ℕ) ^ y) := by rw [Nat.pow_succ, mul_comm]
  have hpp7 : ((7:ℕ) ^ (z + 1)) = ((7:ℕ)) * ((7:ℕ) ^ z) := by rw [Nat.pow_succ, mul_comm]
  have hS5 : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) + 1 = ↑((5:ℕ) ^ (y + 1)) := by
    exact_mod_cast sigma_five_pow y
  have hS7 : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) + 1 = ↑((7:ℕ) ^ (z + 1)) := by
    exact_mod_cast sigma_seven_pow z
  have hP5z : ↑((5:ℕ) ^ (y + 1)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) := by exact_mod_cast hpp5
  have hP7z : ↑((7:ℕ) ^ (z + 1)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) := by exact_mod_cast hpp7
  have h4s : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) - 1 := by
    linarith [hS5, hP5z]
  have h6s : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) - 1 := by
    linarith [hS7, hP7z]
  have hC57 : ((5 ^ y * 7 ^ z : ℕ) : ℤ) = ↑((5:ℕ) ^ y) * ↑((7:ℕ) ^ z) :=
    Nat.cast_mul ((5:ℕ) ^ y) ((7:ℕ) ^ z)
  have e1 : ((24:ℤ)) * ↑((sigma (((5:ℕ) ^ y) * ((7:ℕ) ^ z)) : ℕ))
      = ((35:ℤ)) * ((5 ^ y * 7 ^ z : ℕ) : ℤ)
        - ((5:ℤ)) * ↑((5:ℕ) ^ y) - ((7:ℤ)) * ↑((7:ℕ) ^ z) + 1 := by
    have hp : (((4:ℤ)) * ↑((sigma ((5:ℕ) ^ y)) : ℕ)) * (((6:ℤ)) * ↑((sigma ((7:ℕ) ^ z)) : ℕ))
        = ((24:ℤ)) * (↑((sigma ((5:ℕ) ^ y)) : ℕ) * ↑((sigma ((7:ℕ) ^ z)) : ℕ)) := by
      ring
    rw [hSDc, hCs, ← hp, h4s, h6s, hC57]
    ring
  -- family side: 4F = (3C)(B−1), i.e. 24F = 18X − 18C
  have hGN : ((4:ℕ)) * ∑ i ∈ Finset.range y, ((5:ℕ) ^ i) + 1 = (5:ℕ) ^ y := by
    rw [show (y:ℕ) = y - 1 + 1 from by omega]
    exact geom_sum_prime (p := (5:ℕ)) (by norm_num) (y - 1)
  have hGNz : ((4:ℤ)) * (↑(∑ i ∈ Finset.range y, ((5:ℕ) ^ i))) + 1 = ↑((5:ℕ) ^ y) := by
    exact_mod_cast hGN
  have hG4z : ((4:ℤ)) * (↑(∑ i ∈ Finset.range y, ((5:ℕ) ^ i))) = ↑((5:ℕ) ^ y) - 1 := by
    linarith [hGNz]
  have hSz2 : ↑(s3r.sum id)
      = (((3:ℤ)) * ↑((7:ℕ) ^ z)) * ↑(∑ i ∈ Finset.range y, ((5:ℕ) ^ i)) := by
    rw [hfn3r, Finset.sum_image hInj]
    simp only [id_eq]
    rw [← Finset.mul_sum, Nat.cast_mul, Nat.cast_mul]
    norm_cast
  have h4F : ((4:ℤ)) * ↑(s3r.sum id)
      = (((3:ℤ)) * ↑((7:ℕ) ^ z)) * (↑((5:ℕ) ^ y) - 1) := by
    rw [hSz2]
    have hf : ((4:ℤ)) * ((((3:ℤ)) * ↑((7:ℕ) ^ z)) * ↑(∑ i ∈ Finset.range y, ((5:ℕ) ^ i)))
        = (((3:ℤ)) * ↑((7:ℕ) ^ z)) *
          ((4:ℤ) * ↑(∑ i ∈ Finset.range y, ((5:ℕ) ^ i))) := by ring
    rw [hf, hG4z]
  have eS : ((24:ℤ)) * ↑(s3r.sum id)
      = ((18:ℤ)) * ((5 ^ y * 7 ^ z : ℕ) : ℤ) - ((18:ℤ)) * ↑((7:ℕ) ^ z) := by
    have h24 : ((24:ℤ)) * ↑(s3r.sum id) = ((6:ℤ)) * (((4:ℤ)) * ↑(s3r.sum id)) := by ring
    rw [h24, h4F, hC57]
    ring
  -- bands B ≥ 5, C ≥ 7 and the product slack 5(B−5)(C−7)
  have hB5 : ((5:ℤ)) ≤ ↑((5:ℕ) ^ y) := by
    have h5y : ((5:ℕ)) ≤ ((5:ℕ) ^ y) := by
      calc ((5:ℕ)) = ((5:ℕ) ^ 1) := (Nat.pow_one 5).symm
        _ ≤ ((5:ℕ) ^ y) := Nat.pow_le_pow_right (by norm_num : 0 < (5:ℕ)) hy1
    exact_mod_cast h5y
  have hC7 : ((7:ℤ)) ≤ ↑((7:ℕ) ^ z) := by
    have h7z : ((7:ℕ)) ≤ ((7:ℕ) ^ z) := by
      calc ((7:ℕ)) = ((7:ℕ) ^ 1) := (Nat.pow_one 7).symm
        _ ≤ ((7:ℕ) ^ z) := Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) hz1
    exact_mod_cast h7z
  have nB : ((0:ℤ)) ≤ ↑((5:ℕ) ^ y) - 5 := by linarith [hB5]
  have nC : ((0:ℤ)) ≤ ↑((7:ℕ) ^ z) - 7 := by linarith [hC7]
  have hPR : ((0:ℤ)) ≤ (↑((5:ℕ) ^ y) - 5) * (↑((7:ℕ) ^ z) - 7) := mul_nonneg nB nC
  have hPS : ((0:ℤ)) ≤ ((5:ℤ)) * ((5 ^ y * 7 ^ z : ℕ) : ℤ)
      - ((5:ℤ)) * ↑((5:ℕ) ^ y) - ((25:ℤ)) * ↑((7:ℕ) ^ z) + ((577:ℤ)) := by
    rw [hC57]
    have hID : ((5:ℤ)) * (↑((5:ℕ) ^ y) * ↑((7:ℕ) ^ z)) - ((5:ℤ)) * ↑((5:ℕ) ^ y)
        - ((25:ℤ)) * ↑((7:ℕ) ^ z) + ((577:ℤ))
        = ((5:ℤ)) * ((↑((5:ℕ) ^ y) - 5) * (↑((7:ℕ) ^ z) - 7))
          + ((30:ℤ)) * ↑((5:ℕ) ^ y) + ((402:ℤ)) := by
      ring
    linarith [hID, hPR, hB5]
  calc ((2:ℤ)) * ↑(((5:ℕ) ^ y) * ((7:ℕ) ^ z)) - 24
      ≤ ((sigma (((5:ℕ) ^ y) * ((7:ℕ) ^ z)) : ℕ) + (s3r.sum id : ℕ) : ℤ) := by
        linarith [e1, eS, hPS]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (5 ^ y * 7 ^ z + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

end Erdos470
