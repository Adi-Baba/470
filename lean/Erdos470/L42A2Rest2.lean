import Erdos470.L42Next
import Mathlib.Tactic.LinearCombination

/-!
Wave-9 W9-G scratch: `(7,4)` cell, `f>=3` closure + `f=2` reduction lemmas.
Notation: `p=7`, `m=4`, `U=7^e`, `V=l^f`, `T=3^a`, `L=l`,
`A=7U-1`, `D=7U-L`, `K=3T-L` (so `K+L=3^{a+1}`), `S=K*D-L*(L-1)`, `rho=r`.
From `L42Next.omega_two_general_t_eq` at `(7,l,4)`: `T*B=R` with
`B=12*(V*D-A)`, `R=4*A*(L*V-1)+12*rho*(L-1)`.
All proved, no sorry/admit/native_decide/custom axiom.
-/
namespace Erdos470

/-- Key equation (E), pure algebra: from `t*B=R` get
`(3t-L)*(V*D-A) = (L-1)*(L*V+A+3*rho)`. -/
theorem w905_key_E {T U V L ρ : ℤ}
    (h : T * (12 * (V * (7 * U - L) - (7 * U - 1)))
      = 4 * (7 * U - 1) * (L * V - 1) + 12 * ρ * (L - 1)) :
    (3 * T - L) * (V * (7 * U - L) - (7 * U - 1))
      = (L - 1) * (L * V + (7 * U - 1) + 3 * ρ) := by
  have h4 : 4 * ((3 * T - L) * (V * (7 * U - L) - (7 * U - 1)))
      = 4 * ((L - 1) * (L * V + (7 * U - 1) + 3 * ρ)) := by
    linear_combination h
  linarith

/-- Equation (E2), pure algebra: `V*S = A*(K+L-1)+3*rho*(L-1)` where
`S=K*D-L*(L-1)`, `K=3T-L`, `A=7U-1`, `D=7U-L`. -/
theorem w905_key_E2 {T U V L ρ : ℤ}
    (hE : (3 * T - L) * (V * (7 * U - L) - (7 * U - 1))
      = (L - 1) * (L * V + (7 * U - 1) + 3 * ρ)) :
    V * ((3 * T - L) * (7 * U - L) - L * (L - 1))
      = (7 * U - 1) * ((3 * T - L) + L - 1) + 3 * ρ * (L - 1) := by
  linear_combination hE

/-- Equation (G), pure algebra: `(V-1)*S = (L-1)*(K+D+2L-1+3*rho)`. -/
theorem w905_key_G {T U V L ρ : ℤ}
    (hE2 : V * ((3 * T - L) * (7 * U - L) - L * (L - 1))
      = (7 * U - 1) * ((3 * T - L) + L - 1) + 3 * ρ * (L - 1)) :
    (V - 1) * ((3 * T - L) * (7 * U - L) - L * (L - 1))
      = (L - 1) * ((3 * T - L) + (7 * U - L) + 2 * L - 1 + 3 * ρ) := by
  linear_combination hE2

/-- `f=2` key equation, pure algebra: if `V=L^2` then
`(L+1)*S = D+K+2L-1+3*rho`. -/
theorem w905_f2_key {T U L ρ : ℤ} (hL : (1 : ℤ) < L)
    (hG : ((L ^ 2 : ℤ) - 1) * ((3 * T - L) * (7 * U - L) - L * (L - 1))
      = (L - 1) * ((3 * T - L) + (7 * U - L) + 2 * L - 1 + 3 * ρ)) :
    (L + 1) * ((3 * T - L) * (7 * U - L) - L * (L - 1))
      = (3 * T - L) + (7 * U - L) + 2 * L - 1 + 3 * ρ := by
  have hcancel : (L - 1) * ((L + 1) * ((3 * T - L) * (7 * U - L) - L * (L - 1)))
      = (L - 1) * ((3 * T - L) + (7 * U - L) + 2 * L - 1 + 3 * ρ) := by
    linear_combination hG
  exact (mul_left_cancel₀ (by omega : (L - 1 : ℤ) ≠ 0) hcancel)

/-- `f=2` product identity: `(D-1)*(K-1) = L*(L+1-S)+3*rho`. -/
theorem w905_f2_XY {D K L S ρ : ℤ} (hS : S = K * D - L * (L - 1))
    (heq : (L + 1) * S = D + K + 2 * L - 1 + 3 * ρ) :
    (D - 1) * (K - 1) = L * (L + 1 - S) + 3 * ρ := by
  have hexp : (D - 1) * (K - 1) = D * K - (D + K) + 1 := by ring
  have hDK : D * K = S + L * (L - 1) := by rw [hS]; ring
  have hsum : D + K = (L + 1) * S - 2 * L + 1 - 3 * ρ := by linarith
  rw [hexp, hDK, hsum]; ring

/-- `f=2` bound from `(D-2)*(K-2)>=0`: `(2L+1)*S <= L^2+3L+2+6*rho`. -/
theorem w905_f2_s_bound {D K L S ρ : ℤ} (hD : 2 ≤ D) (hK : 2 ≤ K)
    (hS : S = K * D - L * (L - 1))
    (heq : (L + 1) * S = D + K + 2 * L - 1 + 3 * ρ) :
    (2 * L + 1) * S ≤ L ^ 2 + 3 * L + 2 + 6 * ρ := by
  have hprod : (0 : ℤ) ≤ (D - 2) * (K - 2) :=
    mul_nonneg (by omega) (by omega)
  have hexp : (D - 2) * (K - 2) = D * K - 2 * (D + K) + 4 := by ring
  have hDK : D * K = S + L * (L - 1) := by rw [hS]; ring
  have hsum : D + K = (L + 1) * S - 2 * L + 1 - 3 * ρ := by linarith
  rw [hexp, hDK, hsum] at hprod
  nlinarith [hprod]

/-- `f=2` equality-case identity: `(2L+1)*(4S-(2L+5)) = 3+24*rho`
when `(2L+1)*S = L^2+3L+2+6*rho` (the case `min(D,K)=2`). -/
theorem w905_f2_min1_identity {L S ρ : ℤ}
    (heq : (2 * L + 1) * S = L ^ 2 + 3 * L + 2 + 6 * ρ) :
    (2 * L + 1) * (4 * S - (2 * L + 5)) = 3 + 24 * ρ := by
  linear_combination 4 * heq

theorem w905_f2_min1_bound {L S ρ : ℤ} (hL : 11 ≤ L) (hρ1 : 1 ≤ ρ)
    (hρ11 : ρ ≤ 11) (hS : 4 ≤ S)
    (heq : (2 * L + 1) * S = L ^ 2 + 3 * L + 2 + 6 * ρ) :
    L ≤ 133 := by
  have hid := w905_f2_min1_identity heq
  have hpos1 : (0 : ℤ) < 2 * L + 1 := by omega
  have hpos2 : (0 : ℤ) < 4 * S - (2 * L + 5) := by
    have h3 : (0 : ℤ) < (2 * L + 1) * (4 * S - (2 * L + 5)) := by
      rw [hid]; omega
    exact (mul_pos_iff_of_pos_left hpos1).mp h3
  have hge1 : (1 : ℤ) ≤ 4 * S - (2 * L + 5) := hpos2
  have hle : 2 * L + 1 ≤ 3 + 24 * ρ := by
    have hmul := mul_le_mul_of_nonneg_left hge1 hpos1.le
    rw [hid] at hmul
    simpa using hmul
  omega

/-- Pure-ℤ auxiliary for the `(7,4)` `f>=3` closure. Hypotheses are exactly
the `t*B=R`, `B>0`, coeff-positivity, `tau`-equation/bounds and `7U>=7^5`
data obtained from the integrated lemmas at `(7,l,4)` with `e>=4`, `f>=3`
(see `w905_74_fge3_false` below). -/
theorem w905_fge3_aux {T U V L ρ τ : ℤ}
    (hL11 : 11 ≤ L) (hρ1 : 1 ≤ ρ) (hρ11 : ρ ≤ 11)
    (hUpos : 0 < U) (hVpos : 0 < V) (hTpos : 0 < T)
    (hteq : T * (12 * (V * (7 * U - L) - (7 * U - 1)))
      = 4 * (7 * U - 1) * (L * V - 1) + 12 * ρ * (L - 1))
    (hBpos : 0 < V * (7 * U - L) - (7 * U - 1))
    (hDpos : 0 < 7 * U - L)
    (hτeq : (L - 1) * τ = V - 1)
    (hτcase : τ = 1 + L + L ^ 2 ∨ 1 + L + L ^ 2 + L ^ 3 ≤ τ)
    (h7U : 16807 ≤ 7 * U) : False := by
  have hLpos : (0 : ℤ) < L := by omega
  have hUge : (1 : ℤ) ≤ U := hUpos
  set A : ℤ := 7 * U - 1 with hAdef
  set D : ℤ := 7 * U - L with hDdef
  set K : ℤ := 3 * T - L with hKdef
  set S : ℤ := K * D - L * (L - 1) with hSdef
  have hApos : (0 : ℤ) < A := by rw [hAdef]; omega
  have hDpos' : (0 : ℤ) < D := hDpos
  have hE : K * (V * D - A) = (L - 1) * (L * V + A + 3 * ρ) := w905_key_E hteq
  have hE2 : V * S = A * (K + L - 1) + 3 * ρ * (L - 1) := w905_key_E2 hE
  have hG : (V - 1) * S = (L - 1) * (K + D + 2 * L - 1 + 3 * ρ) := w905_key_G hE2
  have hKpos : (0 : ℤ) < K := by
    have hrhs : (0 : ℤ) < (L - 1) * (L * V + A + 3 * ρ) := by
      apply mul_pos (by omega)
      have hLV : (0 : ℤ) < L * V := mul_pos hLpos hVpos
      omega
    rw [← hE] at hrhs
    by_contra hKle
    push_neg at hKle
    have hnonpos : K * (V * D - A) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hKle hBpos.le
    omega
  have hSpos : (0 : ℤ) < S := by
    have hrhs : (0 : ℤ) < A * (K + L - 1) + 3 * ρ * (L - 1) := by
      have h1 : (0 : ℤ) < K + L - 1 := by omega
      have h2 : (0 : ℤ) ≤ 3 * ρ * (L - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega)
      calc (0 : ℤ) < A * (K + L - 1) := mul_pos hApos h1
        _ ≤ A * (K + L - 1) + 3 * ρ * (L - 1) := by omega
    rw [← hE2] at hrhs
    exact (mul_pos_iff_of_pos_left hVpos).mp hrhs
  have hτS : τ * S = D + K + 2 * L - 1 + 3 * ρ := by
    have hcancel : (L - 1) * (τ * S) = (L - 1) * (D + K + 2 * L - 1 + 3 * ρ) := by
      calc (L - 1) * (τ * S) = ((L - 1) * τ) * S := by ring
        _ = (V - 1) * S := by rw [hτeq]
        _ = (L - 1) * (K + D + 2 * L - 1 + 3 * ρ) := hG
        _ = (L - 1) * (D + K + 2 * L - 1 + 3 * ρ) := by ring
    exact mul_left_cancel₀ (by omega : (L - 1 : ℤ) ≠ 0) hcancel
  have hτge3 : 1 + L + L ^ 2 ≤ τ := by
    rcases hτcase with h1 | h2
    · omega
    · nlinarith [sq_nonneg L, hL11]
  have hbound : (τ - 1) * S ≤ L ^ 2 + L + 3 * ρ := by
    have hDKle : D + K ≤ D * K + 1 := by
      have hprod : (0 : ℤ) ≤ (D - 1) * (K - 1) :=
        mul_nonneg (by omega) (by omega)
      have hexp : (D - 1) * (K - 1) = D * K - (D + K) + 1 := by ring
      omega
    have hSexpand : S = K * D - L * (L - 1) := rfl
    nlinarith [hτS, hDKle, hSexpand]
  have hS1 : S = 1 := by
    by_contra hne
    have hS2 : (2 : ℤ) ≤ S := by omega
    have hge : (L + L ^ 2) * S ≤ (τ - 1) * S := by
      apply mul_le_mul_of_nonneg_right _ hSpos.le
      omega
    have hge2 : 2 * (L + L ^ 2) ≤ (L + L ^ 2) * S := by
      have hnn : (0 : ℤ) ≤ L + L ^ 2 := by positivity
      calc 2 * (L + L ^ 2) = (L + L ^ 2) * 2 := by ring
        _ ≤ (L + L ^ 2) * S := mul_le_mul_of_nonneg_left hS2 hnn
    nlinarith [hbound, hge, hge2, hρ11, hL11]
  rcases hτcase with hτ3 | hτge4
  · -- f = 3 case: tau = 1+L+L^2, S = 1
    rw [hS1, hτ3] at hτS
    have hsum : D + K = L ^ 2 - L + 2 - 3 * ρ := by linarith
    have hDK : K * D = L * (L - 1) + 1 := by
      have hSexpand : S = K * D - L * (L - 1) := rfl
      rw [hS1] at hSexpand
      linarith
    have hprod3 : (D - 1) * (K - 1) = 3 * ρ := by
      have hexp : (D - 1) * (K - 1) = K * D - (D + K) + 1 := by ring
      rw [hexp, hDK, hsum]; ring
    have hD1 : (1 : ℤ) ≤ D - 1 := by
      by_contra hc
      push_neg at hc
      have hDz : D - 1 = 0 := by omega
      rw [hDz] at hprod3
      simp at hprod3
      omega
    have hK1 : (1 : ℤ) ≤ K - 1 := by
      by_contra hc
      push_neg at hc
      have hKz : K - 1 = 0 := by omega
      rw [hKz] at hprod3
      simp at hprod3
      omega
    have hDle : D ≤ 34 := by
      have hmul : (D - 1) * 1 ≤ (D - 1) * (K - 1) :=
        mul_le_mul_of_nonneg_left hK1 (by omega)
      rw [hprod3] at hmul
      omega
    have hKle : K ≤ 34 := by
      have hmul : (K - 1) * 1 ≤ (K - 1) * (D - 1) :=
        mul_le_mul_of_nonneg_left hD1 (by omega)
      have hcomm : (K - 1) * (D - 1) = 3 * ρ := by rw [mul_comm]; exact hprod3
      rw [hcomm] at hmul
      omega
    have hDKle : K * D ≤ 34 * 34 :=
      mul_le_mul hKle hDle (by omega) (by omega)
    have hLle : L ≤ 34 := by
      by_contra hc
      push_neg at hc
      have h35 : (35 : ℤ) ≤ L := by omega
      have hge : (35 : ℤ) * 34 ≤ L * (L - 1) := by
        apply mul_le_mul h35 (by omega : (34 : ℤ) ≤ L - 1) (by norm_num) (by omega)
      nlinarith [hDK, hDKle, hge]
    have hDL : D + L = 7 * U := by rw [hDdef]; ring
    omega
  · -- f >= 4 case: tau >= 1+L+L^2+L^3, S = 1
    rw [hS1] at hbound
    nlinarith [hbound, hτge4, hρ11, hL11]

/-- **`(7,4)` cell, `f>=3` closure.** For prime `l>=11`, `l!=7,3`, `e>=4`,
`f>=3`, `r in {1,5,7,11}`, a quasi-miss `M=3^a*(7^e*l^f)` at `m=4` is
impossible. Instantiation of `w905_fge3_aux` from the integrated
`omega_two_general_*` lemmas at `(7,l,4)`. -/
theorem w905_74_fge3_false {a l e f r : ℕ} (hl : l.Prime) (hl7 : l ≠ 7)
    (hl3 : l ≠ 3) (hl11 : 11 ≤ l) (he : 4 ≤ e) (hf : 3 ≤ f)
    (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11)
    (h : QuasiMiss (3 ^ a * (7 ^ e * l ^ f)) r 4) : False := by
  have hp7 : Nat.Prime 7 := by decide
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have hr11 : r ≤ 11 := by rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have hteq := omega_two_general_t_eq hp7 hl (by norm_num) hl3
    (Ne.symm hl7) (by norm_num : (0 : ℕ) < 4) h
  have hBpos_nat := omega_two_general_B_pos hp7 hl (by norm_num) hl3
    (Ne.symm hl7) (by omega : 0 < e) (by omega : 0 < f)
    (by norm_num : (0 : ℕ) < 4) h
  have hcoeff := omega_two_general_coeff_u_pos hp7 hl (by norm_num) hl3
    (Ne.symm hl7) (by omega : 0 < e) (by omega : 0 < f)
    (by norm_num : (0 : ℕ) < 4) h
  push_cast at hteq hBpos_nat hcoeff
  -- tau bounds
  set τ : ℤ := ∑ i ∈ Finset.range f, (l : ℤ) ^ i with hτdef
  have hτeq : (((l : ℤ)) - 1) * τ = (l : ℤ) ^ f - 1 := by
    rw [hτdef, mul_comm]
    exact geom_sum_mul (l : ℤ) f
  have hnn : ∀ i : ℕ, (0 : ℤ) ≤ (l : ℤ) ^ i := fun i =>
    pow_nonneg (by exact_mod_cast Nat.zero_le l) i
  have hτcase : τ = 1 + (l : ℤ) + (l : ℤ) ^ 2
      ∨ 1 + (l : ℤ) + (l : ℤ) ^ 2 + (l : ℤ) ^ 3 ≤ τ := by
    by_cases hf3 : f = 3
    · left
      rw [hτdef, hf3]
      simp [Finset.sum_range_succ]
    · right
      have hf4 : 4 ≤ f := by omega
      rw [hτdef]
      have hsub : Finset.range 4 ⊆ Finset.range f := by
        intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (s := Finset.range 4) (t := Finset.range f) (fun i _ _ => hnn i)
      simp [Finset.sum_range_succ] at hle ⊢
      linarith [hle]
  have h7U : (16807 : ℤ) ≤ 7 * (7 : ℤ) ^ e := by
    have h5 : (5 : ℕ) ≤ e + 1 := by omega
    have hge := pow_le_pow_right₀ (show (1 : ℤ) ≤ 7 by norm_num) h5
    have heq7 : (7 : ℤ) ^ (e + 1) = 7 * (7 : ℤ) ^ e := by
      rw [pow_succ]; ring
    norm_num at hge ⊢
    omega
  refine w905_fge3_aux (T := (3 : ℤ) ^ a) (U := (7 : ℤ) ^ e)
    (V := (l : ℤ) ^ f) (L := (l : ℤ)) (ρ := (r : ℤ)) (τ := τ)
    (by exact_mod_cast hl11) (by exact_mod_cast hr1)
    (by exact_mod_cast hr11) (by positivity) (by positivity)
    (by positivity) ?_ ?_ ?_ hτeq hτcase h7U
  · -- t*B=R in B=12*(V*D-A) form
    linear_combination hteq
  · -- B > 0 in 12*(...) form: B_expr = 12*(...)
    have hBeq : ((7 : ℤ) ^ e * (l : ℤ) ^ f)
          * (-14 * (l : ℤ) + 14 * (7 + (l : ℤ) - 1))
          - 12 * (7 * (7 : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1)
        = 12 * ((l : ℤ) ^ f * (7 * (7 : ℤ) ^ e - (l : ℤ)) - (7 * (7 : ℤ) ^ e - 1)) := by
      ring
    rw [hBeq] at hBpos_nat
    omega
  · -- coeff positivity: U*A1-12L = 12*D
    have hceq : ((7 : ℤ) ^ e) * (-14 * (l : ℤ) + 14 * (7 + (l : ℤ) - 1)) - 12 * (l : ℤ)
        = 12 * (7 * (7 : ℤ) ^ e - (l : ℤ)) := by ring
    rw [hceq] at hcoeff
    omega

end Erdos470
