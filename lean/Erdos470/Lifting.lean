import Erdos470.Fringe
import Erdos470.Regime1Base

/-!
# The lifting inequality (L′⁺) — formalized

`research/PROOF_NOTES/03_lifting_Lprime.md`.  Core inequality
`G_i · Ψ'_A(d) ≤ Ψ'_{A·p^i}(d·p^i)`, `G_i = Σ_{j≤i} p^j`, for `p` prime, `p ∤ A`, `d | A`.
-/
namespace Erdos470

/-- `Ψ'_·(d)` is monotone in the divisor set. -/
theorem Psi_mono_of_subset {A B d : ℕ} (h : A.divisors ⊆ B.divisors) :
    Psi A (d + 1) ≤ Psi B (d + 1) := by
  unfold Psi
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun e _ _ => by split <;> omega)

/-- `Ψ'` monotone under divisibility of the modulus. -/
theorem Psi_mono_of_dvd {A B d : ℕ} (h : A ∣ B) (hB : B ≠ 0) : Psi A (d + 1) ≤ Psi B (d + 1) := by
  apply Psi_mono_of_subset
  intro e he
  rw [Nat.mem_divisors] at he ⊢
  exact ⟨dvd_trans he.1 h, hB⟩

/-- `Ψ'_A(d+1) = Σ_{e | A, e ≤ d} e`. -/
theorem Psi_eq_sum_filter (A d : ℕ) :
    Psi A (d + 1) = (A.divisors.filter (fun e => e ≤ d)).sum id := by
  unfold Psi
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ≤ d <;> simp [h]

/-- Injectivity of `(e,j) ↦ e·p^j` for `e | A`, `p ∤ A`. -/
theorem mul_pow_inj {A p e1 e2 j1 j2 : ℕ} (hp : Nat.Prime p) (hpA : ¬ p ∣ A)
    (he1 : e1 ∈ A.divisors) (he2 : e2 ∈ A.divisors)
    (h : e1 * p ^ j1 = e2 * p ^ j2) : e1 = e2 ∧ j1 = j2 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hA0 : A ≠ 0 := (Nat.mem_divisors.mp he1).2
  have he1A : e1 ∣ A := (Nat.mem_divisors.mp he1).1
  have he2A : e2 ∣ A := (Nat.mem_divisors.mp he2).1
  have hpe1 : ¬ p ∣ e1 := fun hd => hpA (dvd_trans hd he1A)
  have hpe2 : ¬ p ∣ e2 := fun hd => hpA (dvd_trans hd he2A)
  rcases le_total j1 j2 with hle | hle
  · have hkey : e1 = e2 * p ^ (j2 - j1) := by
      have h' : e1 * p ^ j1 = (e2 * p ^ (j2 - j1)) * p ^ j1 := by
        rw [h, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      exact Nat.mul_right_cancel (pow_pos hp.pos j1) h'
    rcases Nat.eq_zero_or_pos (j2 - j1) with h0 | hpos
    · have : j2 = j1 := by omega
      subst this
      simp only [Nat.sub_self, pow_zero, mul_one] at hkey
      exact ⟨hkey, rfl⟩
    · exfalso
      have hpdvd : p ∣ p ^ (j2 - j1) := dvd_pow_self p (by omega)
      exact hpe1 (hkey ▸ dvd_mul_of_dvd_right hpdvd e2)
  · have hkey : e2 = e1 * p ^ (j1 - j2) := by
      have h' : e2 * p ^ j2 = (e1 * p ^ (j1 - j2)) * p ^ j2 := by
        rw [h.symm, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      exact Nat.mul_right_cancel (pow_pos hp.pos j2) h'
    rcases Nat.eq_zero_or_pos (j1 - j2) with h0 | hpos
    · have : j1 = j2 := by omega
      subst this
      simp only [Nat.sub_self, pow_zero, mul_one] at hkey
      exact ⟨hkey.symm, rfl⟩
    · exfalso
      have hpdvd : p ∣ p ^ (j1 - j2) := dvd_pow_self p (by omega)
      exact hpe2 (hkey ▸ dvd_mul_of_dvd_right hpdvd e1)

/-- **`(L′⁺)` core:** `G_i·Ψ'_A(d) ≤ Ψ'_{A·p^i}(d·p^i)`. -/
theorem psi_lift_core (A p d i : ℕ) (hA : A ≠ 0) (hp : Nat.Prime p) (hpA : ¬ p ∣ A) :
    Psi A (d + 1) * (∑ j ∈ Finset.range (i + 1), p ^ j)
      ≤ Psi (A * p ^ i) (d * p ^ i + 1) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 * p ^ q.2)
      ↑((A.divisors.filter (fun e => e ≤ d)) ×ˢ Finset.range (i + 1)) := by
    rintro ⟨e1, j1⟩ h1 ⟨e2, j2⟩ h2 hφ
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at h1 h2
    obtain ⟨he1, hj1⟩ := h1; obtain ⟨he2, hj2⟩ := h2
    have hφ' : e1 * p ^ j1 = e2 * p ^ j2 := hφ
    have h2' := mul_pow_inj hp hpA he1.1 he2.1 hφ'
    exact Prod.ext h2'.1 h2'.2
  have hsubset : ((A.divisors.filter (fun e => e ≤ d)) ×ˢ Finset.range (i + 1)).image
        (fun q : ℕ × ℕ => q.1 * p ^ q.2)
      ⊆ (A * p ^ i).divisors.filter (fun n => n ≤ d * p ^ i) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨⟨e, j⟩, hq, rfl⟩ := hn
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨⟨heA, hed⟩, hji⟩ := hq
    have hji' : j ≤ i := by omega
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp heA).1 (pow_dvd_pow p hji'),
             mul_ne_zero hA (pow_ne_zero i hp0)⟩,
           Nat.mul_le_mul hed (Nat.pow_le_pow_right hp.pos hji')⟩
  have hsum_image : (((A.divisors.filter (fun e => e ≤ d)) ×ˢ Finset.range (i + 1)).image
        (fun q : ℕ × ℕ => q.1 * p ^ q.2)).sum id
      = ((A.divisors.filter (fun e => e ≤ d)).sum id) * (∑ j ∈ Finset.range (i + 1), p ^ j) := by
    calc (((A.divisors.filter (fun e => e ≤ d)) ×ˢ Finset.range (i + 1)).image
            (fun q : ℕ × ℕ => q.1 * p ^ q.2)).sum id
        = ((A.divisors.filter (fun e => e ≤ d)) ×ˢ Finset.range (i + 1)).sum
            (fun q : ℕ × ℕ => q.1 * p ^ q.2) := Finset.sum_image hinj
      _ = (A.divisors.filter (fun e => e ≤ d)).sum
            (fun e => ∑ j ∈ Finset.range (i + 1), e * p ^ j) := Finset.sum_product _ _ _
      _ = (A.divisors.filter (fun e => e ≤ d)).sum
            (fun e => e * ∑ j ∈ Finset.range (i + 1), p ^ j) := by
            apply Finset.sum_congr rfl; intro e _
            rw [Finset.mul_sum]
      _ = ((A.divisors.filter (fun e => e ≤ d)).sum id) * (∑ j ∈ Finset.range (i + 1), p ^ j) := by
            rw [← Finset.sum_mul]
            rfl
  rw [Psi_eq_sum_filter A d, Psi_eq_sum_filter (A * p ^ i) (d * p ^ i), ← hsum_image]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun n _ _ => Nat.zero_le _)

/-- **`(L′⁺)`:** `G_i·Ψ'_A(d) ≤ Ψ'_{A·p^a}(d·p^i)` for `i ≤ a`. -/
theorem psi_lift (A p a d i : ℕ) (hA : A ≠ 0) (hp : Nat.Prime p) (hpA : ¬ p ∣ A) (hi : i ≤ a) :
    Psi A (d + 1) * (∑ j ∈ Finset.range (i + 1), p ^ j)
      ≤ Psi (A * p ^ a) (d * p ^ i + 1) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  refine le_trans (psi_lift_core A p d i hA hp hpA) ?_
  apply Psi_mono_of_dvd (mul_dvd_mul_left A (pow_dvd_pow p hi))
  exact mul_ne_zero hA (pow_ne_zero a hp0)

/-- **`(L′)` at `i = 0`** (`G_0 = 1`): `Ψ'_{A·p^a}(d) ≥ Ψ'_A(d)`. -/
theorem psi_lift_zero (A p a d : ℕ) (hA : A ≠ 0) (hp : p ≠ 0) (_hdA : d ∣ A) :
    Psi A (d + 1) ≤ Psi (A * p ^ a) (d + 1) := by
  apply Psi_mono_of_dvd (dvd_mul_right A (p ^ a))
  exact mul_ne_zero hA (pow_ne_zero a hp)

/-- **`(L′)` `τ` form at `i = 0`:** `τ_M(d) ≥ τ_A(d) + 24`. -/
theorem tau_lift_zero (A p a d : ℕ) (hA : A ≠ 0) (hp : p ≠ 0) (hdA : d ∣ A) :
    (Psi A (d + 1) : ℤ) - 2 * d ≤ (Psi (A * p ^ a) (d + 1) : ℤ) - 2 * d + 24 := by
  have h := psi_lift_zero A p a d hA hp hdA
  have : (Psi A (d + 1) : ℤ) ≤ (Psi (A * p ^ a) (d + 1) : ℤ) := by exact_mod_cast h
  linarith


/-- **`Ψ'_M(D) ≥ 2D − 24` for `D ≤ 25` (any `M ≠ 0`).**  Trivial: `1` and `D` are
    divisors of `M` ≤ `D`, so `Ψ'_M(D) ≥ 1 + D ≥ 2D − 24` for `D ≤ 25`. -/
theorem star_le_25 {M D : ℕ} (hM : M ≠ 0) (hDdvd : D ∣ M) (hD1 : 1 ≤ D) (hD25 : D ≤ 25) :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  by_cases hD12 : D ≤ 12
  · have h1 : (1 : ℕ) ∈ M.divisors := by rw [Nat.mem_divisors]; exact ⟨one_dvd M, hM⟩
    have : (1 : ℤ) ≤ (Psi M (D + 1) : ℤ) := by
      unfold Psi
      have hle := Finset.single_le_sum (f := fun d => if d < D + 1 then d else 0)
        (fun _ _ => Nat.zero_le _) h1
      have hterm : (if (1 : ℕ) < D + 1 then (1 : ℕ) else 0) = 1 := if_pos (by omega)
      rw [hterm] at hle
      exact_mod_cast hle
    omega
  · push Not at hD12
    have hsub : ({1, D} : Finset ℕ) ⊆ M.divisors := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Nat.mem_divisors]
      rcases he with rfl | rfl
      · exact ⟨one_dvd M, hM⟩
      · exact ⟨hDdvd, hM⟩
    have hlt : ∀ e ∈ ({1, D} : Finset ℕ), e < D + 1 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> omega
    have hsum : ({1, D} : Finset ℕ).sum id = 1 + D := by
      have hne : 1 ≠ D := by omega
      simp [Finset.sum_insert, Finset.sum_singleton, hne]
    have := Psi_ge_sum hsub hlt
    rw [hsum] at this
    have : ((1 + D : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
    omega

end Erdos470
