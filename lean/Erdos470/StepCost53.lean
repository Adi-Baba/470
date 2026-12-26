
import Erdos470.FitExcAlt
import Erdos470.Fringe
import Erdos470.Lifting
import Erdos470.Trichotomy
import Mathlib.Tactic

/-!
# Wave-15 W15-A: excess discharge for `w12StepCost53` (clauses 3/4) + slack lift/residual split

Excess: for βa (var primes 7,11,13,17 over fixed 3^1) and βb (3,11,17,19,23),
`E(Mq) = (q+1)σ(M) − 2qM > 0` and `I(M) = I∞·Π` with `Π = ∏ (1 − p^{-(v_p+1)})`.
`E ≤ 26` plus the face-gap bound `Π_{-p} ≥ (1−δ_q) + γ^+_{-p}` (γ^+ computed by the
exact subset recursion in `wave15_01_gamma.py`, formalised here as `w15gap*` lemmas
via the generic step lemma `w15_gap_step`) gives explicit caps `v_p ≤ cap_p(q)`
(`w15_cap`), and the remaining finite grid is kernel-checked (`w15_grid*`).
This covers all `q` uniformly (including βa q=5, βb q∈{5,7,13}, where cap < LB
already gives a contradiction, subsuming the wave14 Σa exclusion).

Slack `D>276`: the lift case is discharged via `w12_slack77/75_of_lift_base`;
the residual case (no prime cofactor base) is the single named prop
`w15SlackResidual`. Hence `w15_w12StepCost53_of_residual : w15SlackResidual → w12StepCost53`.
No `sorry`, no `native_decide`.
-/

namespace Erdos470

open Finset

/-- Deficit product over a finset of primes for an exponent function. -/
def w15Pi (S : Finset ℕ) (e : ℕ → ℕ) : ℚ := ∏ p ∈ S, (1 - 1 / (p : ℚ) ^ (e p + 1))

/-- Geometric σ(p^e) as a finset sum (kernel-friendly, equals `sigma (p^e)`). -/
def w15sigp (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p ^ i

/-- βa variable primes and full support. -/
def w15VA : Finset ℕ := {7, 11, 13, 17}
def w15AA : Finset ℕ := {3, 7, 11, 13, 17}
/-- βb variable (= full support) primes. -/
def w15VB : Finset ℕ := {3, 11, 17, 19, 23}

/-- Pattern minimum exponents: βa all 1 (incl. 3, where v₃=1); βb v₃≥3, others ≥1. -/
def w15vminA : ℕ → ℕ := fun _ => 1
def w15vminB : ℕ → ℕ := fun p => if p = 3 then 3 else 1

theorem w15_a_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < (1 : ℚ) / (p : ℚ) ^ (e + 1) := by
  apply one_div_pos.mpr
  exact pow_pos (by exact_mod_cast (show 0 < p by omega)) _

theorem w15_a_le_one {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : (1 : ℚ) / (p : ℚ) ^ (e + 1) ≤ 1 := by
  have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (e + 1) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ p by omega))
  have h2 := one_div_le_one_div_of_le (show (0 : ℚ) < 1 by norm_num) h1
  simpa using h2

theorem w15Pi_nonneg {S : Finset ℕ} {e : ℕ → ℕ} (h : ∀ p ∈ S, 2 ≤ p) : 0 ≤ w15Pi S e := by
  apply Finset.prod_nonneg
  intro p hp
  have := w15_a_le_one (h p hp) (e p)
  linarith

theorem w15Pi_le_one {S : Finset ℕ} {e : ℕ → ℕ} (h : ∀ p ∈ S, 2 ≤ p) : w15Pi S e ≤ 1 := by
  apply Finset.prod_le_one
  · intro p hp
    have := w15_a_le_one (h p hp) (e p)
    linarith
  · intro p hp
    have : (0 : ℚ) ≤ 1 / (p : ℚ) ^ (e p + 1) := by positivity
    linarith

theorem w15Pi_erase {S : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hp : p ∈ S) :
    w15Pi S e = (1 - 1 / (p : ℚ) ^ (e p + 1)) * w15Pi (S.erase p) e := by
  unfold w15Pi
  exact (Finset.mul_prod_erase S _ hp).symm

/-- Singleton face gap: `(1 − a_v)` is either ≤ `1−δ` or ≥ `1−δ + (δ − a_LB)`. -/
theorem w15_gap_singleton {p vmin LB : ℕ} {δ : ℚ} (hp : 2 ≤ p)
    (hLB : ∀ v : ℕ, vmin ≤ v → v < LB → δ ≤ 1 / (p : ℚ) ^ (v + 1))
    {v : ℕ} (hv : vmin ≤ v) :
    (1 - 1 / (p : ℚ) ^ (v + 1)) ≤ 1 - δ ∨
      1 - δ + (δ - 1 / (p : ℚ) ^ (LB + 1)) ≤ (1 - 1 / (p : ℚ) ^ (v + 1)) := by
  by_cases h : δ ≤ 1 / (p : ℚ) ^ (v + 1)
  · exact Or.inl (by linarith)
  · right
    push_neg at h
    have hvLB : LB ≤ v := by
      by_contra hc
      push_neg at hc
      have := hLB v hv hc
      linarith
    have ha : (1 : ℚ) / (p : ℚ) ^ (v + 1) ≤ 1 / (p : ℚ) ^ (LB + 1) := by
      apply one_div_le_one_div_of_le
        (pow_pos (by exact_mod_cast (show 0 < p by omega)) _)
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)
    linarith

/-- Face-gap step: from gaps for all `S∖p`, per-prime LB data, region inequalities
`γnew ≤ γsub_p − α_p(γsub_p + (1−δ))` with `α_p = p^{-(B_p+2)}`, and the finite box
check, conclude the gap for `S`. -/
theorem w15_gap_step {S : Finset ℕ} {δ γnew : ℚ} {LB B vmin : ℕ → ℕ} {γsub : ℕ → ℚ}
    (hδ1 : δ ≤ 1) (h2le : ∀ p ∈ S, 2 ≤ p) (hγsubpos : ∀ p ∈ S, 0 < γsub p)
    (hsub : ∀ p ∈ S, ∀ e : ℕ → ℕ, (∀ i ∈ S.erase p, vmin i ≤ e i) →
      w15Pi (S.erase p) e ≤ 1 - δ ∨ 1 - δ + γsub p ≤ w15Pi (S.erase p) e)
    (hLB : ∀ p ∈ S, ∀ v : ℕ, vmin p ≤ v → v < LB p → δ ≤ 1 / (p : ℚ) ^ (v + 1))
    (hregion : ∀ p ∈ S, γnew ≤ γsub p - (1 / (p : ℚ) ^ (B p + 2)) * (γsub p + (1 - δ)))
    (hbox : ∀ e : ℕ → ℕ, (∀ p ∈ S, LB p ≤ e p ∧ e p ≤ B p) →
      w15Pi S e ≤ 1 - δ ∨ 1 - δ + γnew ≤ w15Pi S e)
    {e : ℕ → ℕ} (he : ∀ p ∈ S, vmin p ≤ e p) :
    w15Pi S e ≤ 1 - δ ∨ 1 - δ + γnew ≤ w15Pi S e := by
  by_cases hle : w15Pi S e ≤ 1 - δ
  · exact Or.inl hle
  · right
    push_neg at hle
    have hfact : ∀ p ∈ S, LB p ≤ e p ∧ (1 : ℚ) / (p : ℚ) ^ (e p + 1) < δ ∧
        w15Pi (S.erase p) e ≤ 1 ∧ 0 ≤ w15Pi (S.erase p) e ∧
        (1 - δ < w15Pi (S.erase p) e) := by
      intro p hp
      have hp2 := h2le p hp
      have hsplit := w15Pi_erase (S := S) (e := e) hp
      have herase2 : ∀ i ∈ S.erase p, 2 ≤ i :=
        fun i hi => h2le i (Finset.mem_of_mem_erase hi)
      have hle1 := w15Pi_le_one (e := e) herase2
      have hge0 := w15Pi_nonneg (e := e) herase2
      have ha_le1 := w15_a_le_one hp2 (e p)
      have hPierase_gt : 1 - δ < w15Pi (S.erase p) e := by
        have hmul : (1 - 1 / (p : ℚ) ^ (e p + 1)) * w15Pi (S.erase p) e ≤
            w15Pi (S.erase p) e := by
          have hnn : (0 : ℚ) ≤ 1 / (p : ℚ) ^ (e p + 1) := by positivity
          have h := mul_le_mul_of_nonneg_right
            (show (1 : ℚ) - 1 / (p : ℚ) ^ (e p + 1) ≤ 1 by linarith) hge0
          simpa using h
        linarith [hsplit ▸ hle]
      have haδ : (1 : ℚ) / (p : ℚ) ^ (e p + 1) < δ := by
        have h1a : w15Pi S e ≤ 1 - 1 / (p : ℚ) ^ (e p + 1) := by
          rw [hsplit]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (p : ℚ) ^ (e p + 1) := by linarith
          have h := mul_le_mul_of_nonneg_left hle1 hnn
          simpa using h
        linarith
      have hLBp : LB p ≤ e p := by
        by_contra hc
        push_neg at hc
        have := hLB p hp (e p) (he p hp) hc
        linarith
      exact ⟨hLBp, haδ, hle1, hge0, hPierase_gt⟩
    by_cases hbig : ∃ p ∈ S, B p < e p
    · obtain ⟨p, hp, hBp⟩ := hbig
      obtain ⟨hLBp, haδ, hPier1, hPier0, hPiergt⟩ := hfact p hp
      have hsubp := hsub p hp e (fun i hi => he i (Finset.mem_of_mem_erase hi))
      have hPierge : 1 - δ + γsub p ≤ w15Pi (S.erase p) e := by
        rcases hsubp with h | h
        · linarith
        · exact h
      have hp2 := h2le p hp
      have haα : (1 : ℚ) / (p : ℚ) ^ (e p + 1) ≤ 1 / (p : ℚ) ^ (B p + 2) := by
        apply one_div_le_one_div_of_le
          (pow_pos (by exact_mod_cast (show 0 < p by omega)) _)
        exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)
      have hreg := hregion p hp
      have hsplit := w15Pi_erase (S := S) (e := e) hp
      have hγ0 := hγsubpos p hp
      have ha_le1 := w15_a_le_one hp2 (e p)
      have step1 : (1 - 1 / (p : ℚ) ^ (e p + 1)) * (γsub p) ≤
          (1 - 1 / (p : ℚ) ^ (e p + 1)) * (w15Pi (S.erase p) e - (1 - δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hid : (1 - 1 / (p : ℚ) ^ (e p + 1)) * w15Pi (S.erase p) e - (1 - δ) =
          (1 - 1 / (p : ℚ) ^ (e p + 1)) * (w15Pi (S.erase p) e - (1 - δ)) -
            (1 / (p : ℚ) ^ (e p + 1)) * (1 - δ) := by ring
      have step3 : (1 / (p : ℚ) ^ (e p + 1)) * (γsub p + (1 - δ)) ≤
          (1 / (p : ℚ) ^ (B p + 2)) * (γsub p + (1 - δ)) :=
        mul_le_mul_of_nonneg_right haα (by linarith)
      have hkey : (1 - δ) + γnew ≤
          (1 - 1 / (p : ℚ) ^ (e p + 1)) * w15Pi (S.erase p) e := by
        have hexp : (1 - 1 / (p : ℚ) ^ (e p + 1)) * (γsub p) -
            (1 / (p : ℚ) ^ (e p + 1)) * (1 - δ) =
            γsub p - (1 / (p : ℚ) ^ (e p + 1)) * (γsub p + (1 - δ)) := by ring
        linarith [step1, hid, step3, hreg, hexp]
      rw [hsplit]
      exact hkey
    · push_neg at hbig
      have hboxp := hbox e (fun p hp => ⟨(hfact p hp).1, hbig p hp⟩)
      rcases hboxp with h | h
      · linarith
      · exact h

/-- Prime-power factor: `σ(p^e)/p^e = (p/(p−1))(1 − p^{-(e+1)})` in ℚ. -/
theorem w15_sigma_pow_div {p e : ℕ} (hp : p.Prime) :
    (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) =
      ((p : ℚ) / ((p : ℚ) - 1)) * (1 - 1 / (p : ℚ) ^ (e + 1)) := by
  have hp1 : (p : ℚ) ≠ 1 := by
    have h2 := hp.two_le
    have h : p ≠ 1 := by omega
    exact_mod_cast h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [sigma_prime_pow_sum hp]
  have hcast : ((∑ i ∈ Finset.range (e + 1), p ^ i : ℕ) : ℚ) =
      ∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i := by push_cast; rfl
  rw [hcast, geom_sum_eq hp1 (e + 1)]
  have hpowne : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ hp0
  have hpowne1 : (p : ℚ) ^ (e + 1) ≠ 0 := pow_ne_zero _ hp0
  field_simp
  ring

/-- `σ(M)` as the product over prime factors (Nat form of the `w508_I_eq_prod` step). -/
theorem w15_sigma_eq_prod {M : ℕ} (hM : M ≠ 0) :
    sigma M = ∏ p ∈ M.primeFactors, sigma (p ^ M.factorization p) := by
  rw [sigma_eq_arith,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hM]
  apply Finset.prod_congr rfl
  intro p hp
  rw [sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)]
  simp [pow_one, mul_one]

/-- From `I(M) > 2q/(q+1)` and `I(M) = I∞·Π`: `Π > 1−δ`. -/
theorem w15_Pi_all_gt {M q : ℕ} {Svar : Finset ℕ} {Iinf δ : ℚ}
    (hq : q.Prime) (hI : I M = Iinf * w15Pi Svar M.factorization) (hIinf : 0 < Iinf)
    (hδ : δ = 1 - (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf))
    (hEpos : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I M) :
    1 - δ < w15Pi Svar M.factorization := by
  have hq1 : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hthr : 1 - δ = (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf) := by rw [hδ]; ring
  rw [hthr, div_lt_iff₀ (mul_pos hq1 hIinf)]
  rw [hI] at hEpos
  have h2 := (div_lt_iff₀ hq1).mp hEpos
  calc (2 : ℚ) * (q : ℚ) < (Iinf * w15Pi Svar M.factorization) * ((q : ℚ) + 1) := h2
    _ = w15Pi Svar M.factorization * (((q : ℚ) + 1) * Iinf) := by ring

/-- Face cap: on the locus `0 < E ≤ 26`, `p^{v_p}` is bounded by the explicit ratio
involving the face gap `γ` for `Π_{-p}`. -/
theorem w15_cap {M q p : ℕ} {Sall Svar : Finset ℕ} {Iinf δ γ : ℚ} {vmin : ℕ → ℕ}
    (hq : q.Prime) (hqn : ¬ (q ∣ M)) (hMne : M ≠ 0)
    (hI : I M = Iinf * w15Pi Svar M.factorization)
    (hMprod : (M : ℚ) = ∏ i ∈ Sall, (i : ℚ) ^ (M.factorization i))
    (hsub : Svar ⊆ Sall) (hpVar : p ∈ Svar) (hpAll : p ∈ Sall)
    (hIinf : 0 < Iinf)
    (hδ : δ = 1 - (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf))
    (hvmin : ∀ i ∈ Sall, vmin i ≤ M.factorization i)
    (h2le : ∀ i ∈ Sall, 2 ≤ i)
    (hgap : ∀ e : ℕ → ℕ, (∀ i ∈ Svar.erase p, vmin i ≤ e i) →
      w15Pi (Svar.erase p) e ≤ 1 - δ ∨ 1 - δ + γ ≤ w15Pi (Svar.erase p) e)
    (hγ : 0 < γ)
    (hEpos : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I M)
    (hE26 : ((q : ℚ) + 1) * (sigma M : ℚ) - 2 * (q : ℚ) * (M : ℚ) ≤ 26) :
    (p : ℚ) ^ (M.factorization p) ≤
      (26 / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) + ((q : ℚ) + 1) * Iinf / (p : ℚ)) /
        (((q : ℚ) + 1) * Iinf * γ) := by
  have hq1 : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hp2 : 2 ≤ p := h2le p hpAll
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hPiAllGt := w15_Pi_all_gt hq hI hIinf hδ hEpos
  have hsplit := w15Pi_erase (S := Svar) (e := M.factorization) hpVar
  have herase2 : ∀ i ∈ Svar.erase p, 2 ≤ i :=
    fun i hi => h2le i (hsub (Finset.mem_of_mem_erase hi))
  have hPiE_le1 := w15Pi_le_one (e := M.factorization) herase2
  have hPiE_nonneg := w15Pi_nonneg (e := M.factorization) herase2
  have ha_pos : (0 : ℚ) < 1 / (p : ℚ) ^ (M.factorization p + 1) := w15_a_pos hp2 _
  have ha_le1 : (1 : ℚ) / (p : ℚ) ^ (M.factorization p + 1) ≤ 1 := w15_a_le_one hp2 _
  have hPiE_gt : 1 - δ < w15Pi (Svar.erase p) M.factorization := by
    have hmul : (1 - 1 / (p : ℚ) ^ (M.factorization p + 1)) *
        w15Pi (Svar.erase p) M.factorization ≤
        w15Pi (Svar.erase p) M.factorization := by
      have h := mul_le_mul_of_nonneg_right
        (show (1 : ℚ) - 1 / (p : ℚ) ^ (M.factorization p + 1) ≤ 1 by linarith) hPiE_nonneg
      simpa using h
    linarith [hsplit ▸ hPiAllGt]
  have hgapE := hgap M.factorization (fun i hi => hvmin i (hsub (Finset.mem_of_mem_erase hi)))
  have hPiE_ge : 1 - δ + γ ≤ w15Pi (Svar.erase p) M.factorization := by
    rcases hgapE with h | h
    · linarith
    · exact h
  have hKpos : (0 : ℚ) < ((q : ℚ) + 1) * Iinf := mul_pos hq1 hIinf
  have hKne : ((q : ℚ) + 1) * Iinf ≠ 0 := ne_of_gt hKpos
  have hthr_eq : ((q : ℚ) + 1) * Iinf * (1 - δ) = 2 * (q : ℚ) := by
    rw [hδ]
    have h1 : (1 : ℚ) - (1 - (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf)) =
        (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf) := by ring
    rw [h1, mul_comm (((q : ℚ) + 1) * Iinf) _, div_mul_cancel₀ _ hKne]
  have hC0ge : ((q : ℚ) + 1) * Iinf * γ ≤
      ((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ) := by
    have h := mul_le_mul_of_nonneg_left
      (show γ ≤ w15Pi (Svar.erase p) M.factorization - (1 - δ) by linarith) (le_of_lt hKpos)
    have heq : ((q : ℚ) + 1) * Iinf * (w15Pi (Svar.erase p) M.factorization - (1 - δ)) =
        ((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ) := by
      rw [mul_sub, hthr_eq]
    linarith [h, heq]
  have hσ : (sigma M : ℚ) = (M : ℚ) * I M := by
    have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hMne
    unfold I
    field_simp
  have hEeq : ((q : ℚ) + 1) * (sigma M : ℚ) - 2 * (q : ℚ) * (M : ℚ) =
      (M : ℚ) * (((q : ℚ) + 1) * Iinf * w15Pi Svar M.factorization - 2 * (q : ℚ)) := by
    rw [hσ, hI]; ring
  have hbracket : (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization -
        2 * (q : ℚ)) - (1 / (p : ℚ) ^ (M.factorization p + 1)) * (((q : ℚ) + 1) * Iinf) ≤
      ((q : ℚ) + 1) * Iinf * w15Pi Svar M.factorization - 2 * (q : ℚ) := by
    rw [hsplit]
    have hnonneg : (0 : ℚ) ≤ (1 / (p : ℚ) ^ (M.factorization p + 1)) *
        (((q : ℚ) + 1) * Iinf) := mul_nonneg ha_pos.le hKpos.le
    have hle : ((1 / (p : ℚ) ^ (M.factorization p + 1)) * (((q : ℚ) + 1) * Iinf)) *
        w15Pi (Svar.erase p) M.factorization ≤
        (1 / (p : ℚ) ^ (M.factorization p + 1)) * (((q : ℚ) + 1) * Iinf) := by
      have h := mul_le_mul_of_nonneg_left hPiE_le1 hnonneg
      simpa using h
    linarith [hle]
  have hMsplit : (M : ℚ) = (p : ℚ) ^ (M.factorization p) *
      (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) := by
    rw [hMprod, ← Finset.mul_prod_erase Sall _ hpAll]
  have hMrest_ge : (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) ≤
      ∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i) := by
    apply Finset.prod_le_prod
    · intro i hi; positivity
    · intro i hi
      apply pow_le_pow_right₀
      · exact_mod_cast (show 1 ≤ i by have := h2le i (Finset.mem_of_mem_erase hi); omega)
      · exact hvmin i (Finset.mem_of_mem_erase hi)
  have hMrest_pos : (0 : ℚ) < ∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i) :=
    Finset.prod_pos (fun i hi => pow_pos
      (by exact_mod_cast (show 0 < i by have := h2le i (Finset.mem_of_mem_erase hi); omega)) _)
  have hMrestMin_pos : (0 : ℚ) < ∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i) :=
    Finset.prod_pos (fun i hi => pow_pos
      (by exact_mod_cast (show 0 < i by have := h2le i (Finset.mem_of_mem_erase hi); omega)) _)
  have hC0pos : (0 : ℚ) < ((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization -
      2 * (q : ℚ) := lt_of_lt_of_le (mul_pos hKpos hγ) hC0ge
  have hMa2 : ((p : ℚ) ^ (M.factorization p) *
        (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
      (1 / (p : ℚ) ^ (M.factorization p + 1)) =
      (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) / (p : ℚ) := by
    have h1 : (p : ℚ) ^ (M.factorization p) ≠ 0 := pow_ne_zero _ hp0.ne'
    rw [pow_succ]
    field_simp
  have hstep : (M : ℚ) * ((((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization -
        2 * (q : ℚ)) - (1 / (p : ℚ) ^ (M.factorization p + 1)) *
        (((q : ℚ) + 1) * Iinf)) ≤ 26 := by
    have hmul := mul_le_mul_of_nonneg_left hbracket (show (0 : ℚ) ≤ (M : ℚ) by positivity)
    rw [← hEeq] at hmul
    linarith [hmul, hE26]
  have hkey : ((p : ℚ) ^ (M.factorization p) *
        (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
      (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) ≤
      26 + ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) / (p : ℚ)) *
        (((q : ℚ) + 1) * Iinf) := by
    rw [hMsplit] at hstep
    have hexpand : ((p : ℚ) ^ (M.factorization p) *
          (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
        ((((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) -
          (1 / (p : ℚ) ^ (M.factorization p + 1)) * (((q : ℚ) + 1) * Iinf)) =
        ((p : ℚ) ^ (M.factorization p) *
          (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
          (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) -
          ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) / (p : ℚ)) *
            (((q : ℚ) + 1) * Iinf) := by
      linear_combination (-(((q : ℚ) + 1) * Iinf)) * hMa2
    linarith [hstep, hexpand]
  have hnum_nonneg : (0 : ℚ) ≤ 26 / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) +
      ((q : ℚ) + 1) * Iinf / (p : ℚ) :=
    add_nonneg (div_nonneg (by norm_num) hMrestMin_pos.le) (div_nonneg hKpos.le hp0.le)
  calc (p : ℚ) ^ (M.factorization p) =
        (((p : ℚ) ^ (M.factorization p) *
          (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
          (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ))) /
          ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) *
            (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ))) := by
        rw [eq_div_iff (mul_ne_zero hMrest_pos.ne' hC0pos.ne')]
        ring
    _ ≤ (26 + ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) / (p : ℚ)) *
          (((q : ℚ) + 1) * Iinf)) /
          ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) *
            (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ))) :=
        div_le_div_of_nonneg_right hkey (mul_pos hMrest_pos hC0pos).le
    _ = (26 / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) +
          ((q : ℚ) + 1) * Iinf / (p : ℚ)) /
          (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) := by
        field_simp [hMrest_pos.ne', hC0pos.ne', hp0.ne']
    _ ≤ (26 / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) +
          ((q : ℚ) + 1) * Iinf / (p : ℚ)) /
          (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) := by
        apply div_le_div_of_nonneg_right _ hC0pos.le
        have h26 := div_le_div_of_nonneg_left (show (0 : ℚ) ≤ 26 by norm_num) hMrestMin_pos hMrest_ge
        linarith [h26]
    _ ≤ (26 / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) +
          ((q : ℚ) + 1) * Iinf / (p : ℚ)) / (((q : ℚ) + 1) * Iinf * γ) :=
        div_le_div_of_nonneg_left hnum_nonneg (mul_pos hKpos hγ) hC0ge



/-- βa: `I(M) = (17017/8640)·Π` over the variable primes. -/
theorem w15_I_betaA {M : ℕ} (hM : M ≠ 0) (hodd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) : I M = (17017 / 8640 : ℚ) * w15Pi w15VA M.factorization := by
  obtain ⟨hv3, -, -, -, -, -, -, -⟩ := w12_betaA_exps hβ
  rw [w508_I_eq_prod hM, w12_primeFactors_betaA hM hodd hpmax hβ]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [hv3]
  have hσ3 : sigma (3 ^ 1) = 4 := by decide
  rw [hσ3, w15_sigma_pow_div (show Nat.Prime 7 by norm_num),
    w15_sigma_pow_div (show Nat.Prime 11 by norm_num),
    w15_sigma_pow_div (show Nat.Prime 13 by norm_num),
    w15_sigma_pow_div (show Nat.Prime 17 by norm_num)]
  unfold w15Pi w15VA
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have h7ne : ((7 : ℚ) ^ (M.factorization 7 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h11ne : ((11 : ℚ) ^ (M.factorization 11 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h13ne : ((13 : ℚ) ^ (M.factorization 13 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h17ne : ((17 : ℚ) ^ (M.factorization 17 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

/-- βa: `(M:ℚ)` as the explicit prime-power product. -/
theorem w15_Mprod_betaA {M : ℕ} (hM : M ≠ 0) (hodd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) : (M : ℚ) = ∏ i ∈ w15AA, (i : ℚ) ^ (M.factorization i) := by
  have h := Nat.prod_primeFactors_pow_factorization hM
  rw [w12_primeFactors_betaA hM hodd hpmax hβ] at h
  have h2 : (M : ℚ) = ((∏ i ∈ ({3, 7, 11, 13, 17} : Finset ℕ),
      i ^ M.factorization i : ℕ) : ℚ) := by exact_mod_cast h
  rw [h2]
  push_cast
  rfl

/-- βa minimum exponents hold at every support prime. -/
theorem w15_vmin_betaA {M : ℕ} (hβ : w8BetaA M) :
    ∀ i ∈ w15AA, w15vminA i ≤ M.factorization i := by
  obtain ⟨h3, -, h7, h11, h13, h17, -, -⟩ := w12_betaA_exps hβ
  intro i hi
  have hi' : i ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hi
  fin_cases hi' <;> simp only [w15vminA] <;> omega

theorem w15_two_le_betaA : ∀ i ∈ w15AA, 2 ≤ i := by
  intro i hi
  have hi' : i ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hi
  fin_cases hi' <;> norm_num

theorem w15VA_sub_AA : w15VA ⊆ w15AA := by
  intro i hi
  have hi' : i ∈ ({7, 11, 13, 17} : Finset ℕ) := hi
  fin_cases hi' <;> decide

/-- βa grid `M`-component. -/
def w15MA (a b c d : ℕ) : ℕ := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d
/-- βa grid `σ`-component. -/
def w15SA (a b c d : ℕ) : ℕ :=
  w15sigp 3 1 * w15sigp 7 a * w15sigp 11 b * w15sigp 13 c * w15sigp 17 d

theorem w15_MA_eq {M : ℕ} (hM : M ≠ 0) (hodd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) :
    w15MA (M.factorization 7) (M.factorization 11) (M.factorization 13)
      (M.factorization 17) = M := by
  have h := Nat.prod_primeFactors_pow_factorization hM
  rw [w12_primeFactors_betaA hM hodd hpmax hβ] at h
  obtain ⟨h3, -, -, -, -, -, -, -⟩ := w12_betaA_exps hβ
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at h
  rw [h3] at h
  unfold w15MA
  ring_nf
  ring_nf at h
  exact h.symm

theorem w15_SA_eq {M : ℕ} (hM : M ≠ 0) (hodd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) :
    w15SA (M.factorization 7) (M.factorization 11) (M.factorization 13)
      (M.factorization 17) = sigma M := by
  have h := w15_sigma_eq_prod hM
  rw [w12_primeFactors_betaA hM hodd hpmax hβ] at h
  obtain ⟨h3, -, -, -, -, -, -, -⟩ := w12_betaA_exps hβ
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at h
  rw [h3] at h
  unfold w15SA w15sigp
  rw [h, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 7 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 11 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 13 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 17 by norm_num)]
  ring



/-- βb: `I(M) = (7429/3840)·Π` over all support primes. -/
theorem w15_I_betaB {M : ℕ} (hM : M ≠ 0) (hodd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) : I M = (7429 / 3840 : ℚ) * w15Pi w15VB M.factorization := by
  rw [w508_I_eq_prod hM, w12_primeFactors_betaB hM hodd hpmax hβ]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [w15_sigma_pow_div (show Nat.Prime 3 by norm_num),
    w15_sigma_pow_div (show Nat.Prime 11 by norm_num),
    w15_sigma_pow_div (show Nat.Prime 17 by norm_num),
    w15_sigma_pow_div (show Nat.Prime 19 by norm_num),
    w15_sigma_pow_div (show Nat.Prime 23 by norm_num)]
  unfold w15Pi w15VB
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have h3ne : ((3 : ℚ) ^ (M.factorization 3 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h11ne : ((11 : ℚ) ^ (M.factorization 11 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h17ne : ((17 : ℚ) ^ (M.factorization 17 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h19ne : ((19 : ℚ) ^ (M.factorization 19 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h23ne : ((23 : ℚ) ^ (M.factorization 23 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

theorem w15_Mprod_betaB {M : ℕ} (hM : M ≠ 0) (hodd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) : (M : ℚ) = ∏ i ∈ w15VB, (i : ℚ) ^ (M.factorization i) := by
  have h := Nat.prod_primeFactors_pow_factorization hM
  rw [w12_primeFactors_betaB hM hodd hpmax hβ] at h
  have h2 : (M : ℚ) = ((∏ i ∈ ({3, 11, 17, 19, 23} : Finset ℕ),
      i ^ M.factorization i : ℕ) : ℚ) := by exact_mod_cast h
  rw [h2]
  push_cast
  rfl

theorem w15_vmin_betaB {M : ℕ} (hβ : w8BetaB M) :
    ∀ i ∈ w15VB, w15vminB i ≤ M.factorization i := by
  obtain ⟨h3, -, -, h11, -, h17, h19, h23⟩ := w12_betaB_exps hβ
  intro i hi
  have hi' : i ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hi
  fin_cases hi' <;> unfold w15vminB <;> norm_num <;> omega

theorem w15_two_le_betaB : ∀ i ∈ w15VB, 2 ≤ i := by
  intro i hi
  have hi' : i ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hi
  fin_cases hi' <;> norm_num

theorem w15VB_sub_VB : w15VB ⊆ w15VB := Finset.Subset.refl _

/-- βb grid `M`-component. -/
def w15MB (a b c d e : ℕ) : ℕ := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e
/-- βb grid `σ`-component. -/
def w15SB (a b c d e : ℕ) : ℕ :=
  w15sigp 3 a * w15sigp 11 b * w15sigp 17 c * w15sigp 19 d * w15sigp 23 e

theorem w15_MB_eq {M : ℕ} (hM : M ≠ 0) (hodd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) :
    w15MB (M.factorization 3) (M.factorization 11) (M.factorization 17)
      (M.factorization 19) (M.factorization 23) = M := by
  have h := Nat.prod_primeFactors_pow_factorization hM
  rw [w12_primeFactors_betaB hM hodd hpmax hβ] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at h
  unfold w15MB
  ring_nf
  ring_nf at h
  exact h.symm

theorem w15_SB_eq {M : ℕ} (hM : M ≠ 0) (hodd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) :
    w15SB (M.factorization 3) (M.factorization 11) (M.factorization 17)
      (M.factorization 19) (M.factorization 23) = sigma M := by
  have h := w15_sigma_eq_prod hM
  rw [w12_primeFactors_betaB hM hodd hpmax hβ] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at h
  unfold w15SB w15sigp
  rw [h, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 11 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 17 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 19 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 23 by norm_num)]
  ring


def w15deltaA5 : ℚ := (2617/17017 : ℚ)
def w15deltaA19 : ℚ := (601/17017 : ℚ)
def w15deltaA23 : ℚ := (457/17017 : ℚ)
def w15deltaA29 : ℚ := (313/17017 : ℚ)
def w15deltaA31 : ℚ := (277/17017 : ℚ)
def w15deltaA37 : ℚ := (3643/323323 : ℚ)
def w15deltaA41 : ℚ := (1039/119119 : ℚ)
def w15deltaA43 : ℚ := (1427/187187 : ℚ)
def w15deltaA47 : ℚ := (97/17017 : ℚ)
def w15deltaA53 : ℚ := (57/17017 : ℚ)
def w15deltaA59 : ℚ := (25/17017 : ℚ)
def w15deltaA61 : ℚ := (487/527527 : ℚ)
def w15deltaB5 : ℚ := (1029/7429 : ℚ)
def w15deltaB7 : ℚ := (709/7429 : ℚ)
def w15deltaB13 : ℚ := (2083/52003 : ℚ)
def w15deltaB29 : ℚ := (5/7429 : ℚ)

theorem w15LB_A5_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 1) :
    w15deltaA5 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A5_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 1) :
    w15deltaA5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A5_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 1) :
    w15deltaA5 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A5_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 1) :
    w15deltaA5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A19_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 1) :
    w15deltaA19 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A19_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 1) :
    w15deltaA19 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A19_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 1) :
    w15deltaA19 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A19_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 1) :
    w15deltaA19 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A23_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 1) :
    w15deltaA23 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A23_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 1) :
    w15deltaA23 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A23_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 1) :
    w15deltaA23 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A23_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 1) :
    w15deltaA23 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A29_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 2) :
    w15deltaA29 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA29]
theorem w15LB_A29_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 1) :
    w15deltaA29 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A29_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 1) :
    w15deltaA29 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A29_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 1) :
    w15deltaA29 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A31_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 2) :
    w15deltaA31 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA31]
theorem w15LB_A31_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 1) :
    w15deltaA31 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A31_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 1) :
    w15deltaA31 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A31_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 1) :
    w15deltaA31 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A37_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 2) :
    w15deltaA37 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA37]
theorem w15LB_A37_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 1) :
    w15deltaA37 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A37_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 1) :
    w15deltaA37 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A37_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 1) :
    w15deltaA37 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A41_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 2) :
    w15deltaA41 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA41]
theorem w15LB_A41_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 1) :
    w15deltaA41 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A41_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 1) :
    w15deltaA41 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A41_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 1) :
    w15deltaA41 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A43_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 2) :
    w15deltaA43 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA43]
theorem w15LB_A43_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 2) :
    w15deltaA43 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA43]
theorem w15LB_A43_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 1) :
    w15deltaA43 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A43_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 1) :
    w15deltaA43 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A47_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 2) :
    w15deltaA47 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA47]
theorem w15LB_A47_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 2) :
    w15deltaA47 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA47]
theorem w15LB_A47_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 2) :
    w15deltaA47 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA47]
theorem w15LB_A47_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 1) :
    w15deltaA47 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_A53_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 2) :
    w15deltaA53 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA53]
theorem w15LB_A53_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 2) :
    w15deltaA53 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA53]
theorem w15LB_A53_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 2) :
    w15deltaA53 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA53]
theorem w15LB_A53_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 2) :
    w15deltaA53 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA53]
theorem w15LB_A59_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 3) :
    w15deltaA59 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w15deltaA59]
theorem w15LB_A59_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 2) :
    w15deltaA59 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA59]
theorem w15LB_A59_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 2) :
    w15deltaA59 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA59]
theorem w15LB_A59_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 2) :
    w15deltaA59 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA59]
theorem w15LB_A61_7 {v : ℕ} (hv1 : w15vminA 7 ≤ v) (hv2 : v < 3) :
    w15deltaA61 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w15deltaA61]
theorem w15LB_A61_11 {v : ℕ} (hv1 : w15vminA 11 ≤ v) (hv2 : v < 2) :
    w15deltaA61 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA61]
theorem w15LB_A61_13 {v : ℕ} (hv1 : w15vminA 13 ≤ v) (hv2 : v < 2) :
    w15deltaA61 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA61]
theorem w15LB_A61_17 {v : ℕ} (hv1 : w15vminA 17 ≤ v) (hv2 : v < 2) :
    w15deltaA61 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaA61]

theorem w15LB_B5_3 {v : ℕ} (hv1 : w15vminB 3 ≤ v) (hv2 : v < 3) :
    w15deltaB5 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 3 ≤ v := hv1
  omega
theorem w15LB_B5_11 {v : ℕ} (hv1 : w15vminB 11 ≤ v) (hv2 : v < 1) :
    w15deltaB5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B5_17 {v : ℕ} (hv1 : w15vminB 17 ≤ v) (hv2 : v < 1) :
    w15deltaB5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B5_19 {v : ℕ} (hv1 : w15vminB 19 ≤ v) (hv2 : v < 1) :
    w15deltaB5 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B5_23 {v : ℕ} (hv1 : w15vminB 23 ≤ v) (hv2 : v < 1) :
    w15deltaB5 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B7_3 {v : ℕ} (hv1 : w15vminB 3 ≤ v) (hv2 : v < 3) :
    w15deltaB7 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 3 ≤ v := hv1
  omega
theorem w15LB_B7_11 {v : ℕ} (hv1 : w15vminB 11 ≤ v) (hv2 : v < 1) :
    w15deltaB7 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B7_17 {v : ℕ} (hv1 : w15vminB 17 ≤ v) (hv2 : v < 1) :
    w15deltaB7 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B7_19 {v : ℕ} (hv1 : w15vminB 19 ≤ v) (hv2 : v < 1) :
    w15deltaB7 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B7_23 {v : ℕ} (hv1 : w15vminB 23 ≤ v) (hv2 : v < 1) :
    w15deltaB7 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B13_3 {v : ℕ} (hv1 : w15vminB 3 ≤ v) (hv2 : v < 3) :
    w15deltaB13 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 3 ≤ v := hv1
  omega
theorem w15LB_B13_11 {v : ℕ} (hv1 : w15vminB 11 ≤ v) (hv2 : v < 1) :
    w15deltaB13 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B13_17 {v : ℕ} (hv1 : w15vminB 17 ≤ v) (hv2 : v < 1) :
    w15deltaB13 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B13_19 {v : ℕ} (hv1 : w15vminB 19 ≤ v) (hv2 : v < 1) :
    w15deltaB13 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B13_23 {v : ℕ} (hv1 : w15vminB 23 ≤ v) (hv2 : v < 1) :
    w15deltaB13 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega
theorem w15LB_B29_3 {v : ℕ} (hv1 : w15vminB 3 ≤ v) (hv2 : v < 6) :
    w15deltaB29 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 3 ≤ v := hv1
  have hvcases : v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases hvcases with hv|hv|hv <;> rw [hv] <;> norm_num [w15deltaB29]
theorem w15LB_B29_11 {v : ℕ} (hv1 : w15vminB 11 ≤ v) (hv2 : v < 3) :
    w15deltaB29 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w15deltaB29]
theorem w15LB_B29_17 {v : ℕ} (hv1 : w15vminB 17 ≤ v) (hv2 : v < 2) :
    w15deltaB29 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaB29]
theorem w15LB_B29_19 {v : ℕ} (hv1 : w15vminB 19 ≤ v) (hv2 : v < 2) :
    w15deltaB29 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaB29]
theorem w15LB_B29_23 {v : ℕ} (hv1 : w15vminB 23 ≤ v) (hv2 : v < 2) :
    w15deltaB29 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w15deltaB29]

theorem w15gapA5_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (15888/119119 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w15deltaA5) (by norm_num) (fun v hv1 hv2 => w15LB_A5_7 hv1 hv2) hv
  have hγ : (15888/119119 : ℚ) = w15deltaA5 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (27240/187187 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaA5) (by norm_num) (fun v hv1 hv2 => w15LB_A5_11 hv1 hv2) hv
  have hγ : (27240/187187 : ℚ) = w15deltaA5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA5_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (32712/221221 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w15deltaA5) (by norm_num) (fun v hv1 hv2 => w15LB_A5_13 hv1 hv2) hv
  have hγ : (32712/221221 : ℚ) = w15deltaA5 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (43488/289289 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaA5) (by norm_num) (fun v hv1 hv2 => w15LB_A5_17 hv1 hv2) hv
  have hγ : (43488/289289 : ℚ) = w15deltaA5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA5_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (164160/1310309 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA5) (γnew := (164160/1310309 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (27240/187187 : ℚ) else (15888/119119 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (27240/187187 : ℚ); norm_num
    · show (0 : ℚ) < (15888/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (27240/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA5_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (15888/119119 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A5_7 hv1 hv2
    · exact w15LB_A5_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (164160/1310309 : ℚ) ≤ (27240/187187 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((27240/187187 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (164160/1310309 : ℚ) ≤ (15888/119119 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((15888/119119 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he
theorem w15gapA5_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (4032/31603 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA5) (γnew := (4032/31603 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (32712/221221 : ℚ) else (15888/119119 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (32712/221221 : ℚ); norm_num
    · show (0 : ℚ) < (15888/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (32712/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA5_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (15888/119119 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A5_7 hv1 hv2
    · exact w15LB_A5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4032/31603 : ℚ) ≤ (32712/221221 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((32712/221221 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (4032/31603 : ℚ) ≤ (15888/119119 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((15888/119119 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA5_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (263232/2025023 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA5) (γnew := (263232/2025023 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (43488/289289 : ℚ) else (15888/119119 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (43488/289289 : ℚ); norm_num
    · show (0 : ℚ) < (15888/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (43488/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA5_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (15888/119119 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A5_7 hv1 hv2
    · exact w15LB_A5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (263232/2025023 : ℚ) ≤ (43488/289289 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((43488/289289 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (263232/2025023 : ℚ) ≤ (15888/119119 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((15888/119119 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA5_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (339840/2433431 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA5) (γnew := (339840/2433431 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (32712/221221 : ℚ) else (27240/187187 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (32712/221221 : ℚ); norm_num
    · show (0 : ℚ) < (27240/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (32712/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA5_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (27240/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A5_11 hv1 hv2
    · exact w15LB_A5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (339840/2433431 : ℚ) ≤ (32712/221221 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((32712/221221 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (339840/2433431 : ℚ) ≤ (27240/187187 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((27240/187187 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA5_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (452160/3182179 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA5) (γnew := (452160/3182179 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (43488/289289 : ℚ) else (27240/187187 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (43488/289289 : ℚ); norm_num
    · show (0 : ℚ) < (27240/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (43488/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA5_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (27240/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A5_11 hv1 hv2
    · exact w15LB_A5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (452160/3182179 : ℚ) ≤ (43488/289289 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((43488/289289 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (452160/3182179 : ℚ) ≤ (27240/187187 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((27240/187187 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA5_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (543168/3760757 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA5) (γnew := (543168/3760757 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (43488/289289 : ℚ) else (32712/221221 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (43488/289289 : ℚ); norm_num
    · show (0 : ℚ) < (32712/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (43488/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA5_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (32712/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA5_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A5_13 hv1 hv2
    · exact w15LB_A5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (543168/3760757 : ℚ) ≤ (43488/289289 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((43488/289289 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (543168/3760757 : ℚ) ≤ (32712/221221 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((32712/221221 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA5_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (290880/2433431 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA5) (γnew := (290880/2433431 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (339840/2433431 : ℚ) else if p = 11 then (4032/31603 : ℚ) else (164160/1310309 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (339840/2433431 : ℚ); norm_num
    · show (0 : ℚ) < (4032/31603 : ℚ); norm_num
    · show (0 : ℚ) < (164160/1310309 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (339840/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA5_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (4032/31603 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA5_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (164160/1310309 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA5_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A5_7 hv1 hv2
    · exact w15LB_A5_11 hv1 hv2
    · exact w15LB_A5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (290880/2433431 : ℚ) ≤ (339840/2433431 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((339840/2433431 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (290880/2433431 : ℚ) ≤ (4032/31603 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4032/31603 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (290880/2433431 : ℚ) ≤ (164160/1310309 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((164160/1310309 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA5_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (2715840/22275253 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA5) (γnew := (2715840/22275253 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (452160/3182179 : ℚ) else if p = 11 then (263232/2025023 : ℚ) else (164160/1310309 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (452160/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (263232/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (164160/1310309 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (452160/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA5_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (263232/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA5_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (164160/1310309 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA5_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A5_7 hv1 hv2
    · exact w15LB_A5_11 hv1 hv2
    · exact w15LB_A5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2715840/22275253 : ℚ) ≤ (452160/3182179 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((452160/3182179 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (2715840/22275253 : ℚ) ≤ (263232/2025023 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((263232/2025023 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (2715840/22275253 : ℚ) ≤ (164160/1310309 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((164160/1310309 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA5_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (467136/3760757 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA5) (γnew := (467136/3760757 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (543168/3760757 : ℚ) else if p = 13 then (263232/2025023 : ℚ) else (4032/31603 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (543168/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (263232/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (4032/31603 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (543168/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA5_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (263232/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA5_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (4032/31603 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA5_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A5_7 hv1 hv2
    · exact w15LB_A5_13 hv1 hv2
    · exact w15LB_A5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (467136/3760757 : ℚ) ≤ (543168/3760757 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((543168/3760757 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (467136/3760757 : ℚ) ≤ (263232/2025023 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((263232/2025023 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (467136/3760757 : ℚ) ≤ (4032/31603 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4032/31603 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA5_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (5636160/41368327 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA5) (γnew := (5636160/41368327 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (543168/3760757 : ℚ) else if p = 13 then (452160/3182179 : ℚ) else (339840/2433431 : ℚ)))
  · norm_num [w15deltaA5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (543168/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (452160/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (339840/2433431 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (543168/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA5_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (452160/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA5_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (339840/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA5_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A5_11 hv1 hv2
    · exact w15LB_A5_13 hv1 hv2
    · exact w15LB_A5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5636160/41368327 : ℚ) ≤ (543168/3760757 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((543168/3760757 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (5636160/41368327 : ℚ) ≤ (452160/3182179 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((452160/3182179 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
    · show (5636160/41368327 : ℚ) ≤ (339840/2433431 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((339840/2433431 : ℚ) + (1 - w15deltaA5)); norm_num [w15deltaA5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w15gapA19_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (1776/119119 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w15deltaA19) (by norm_num) (fun v hv1 hv2 => w15LB_A19_7 hv1 hv2) hv
  have hγ : (1776/119119 : ℚ) = w15deltaA19 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA19_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (5064/187187 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaA19) (by norm_num) (fun v hv1 hv2 => w15LB_A19_11 hv1 hv2) hv
  have hγ : (5064/187187 : ℚ) = w15deltaA19 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA19_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (6504/221221 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w15deltaA19) (by norm_num) (fun v hv1 hv2 => w15LB_A19_13 hv1 hv2) hv
  have hγ : (6504/221221 : ℚ) = w15deltaA19 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA19_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (9216/289289 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaA19) (by norm_num) (fun v hv1 hv2 => w15LB_A19_17 hv1 hv2) hv
  have hγ : (9216/289289 : ℚ) = w15deltaA19 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA19_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (8928/1310309 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA19) (γnew := (8928/1310309 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (5064/187187 : ℚ) else (1776/119119 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5064/187187 : ℚ); norm_num
    · show (0 : ℚ) < (1776/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (5064/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA19_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (1776/119119 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A19_7 hv1 hv2
    · exact w15LB_A19_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (8928/1310309 : ℚ) ≤ (5064/187187 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((5064/187187 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (8928/1310309 : ℚ) ≤ (1776/119119 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((1776/119119 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h7v,h11v] <;> norm_num [w15deltaA19]
  · exact he
theorem w15gapA19_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (288/31603 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA19) (γnew := (288/31603 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (6504/221221 : ℚ) else (1776/119119 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6504/221221 : ℚ); norm_num
    · show (0 : ℚ) < (1776/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (6504/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA19_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (1776/119119 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A19_7 hv1 hv2
    · exact w15LB_A19_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (288/31603 : ℚ) ≤ (6504/221221 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((6504/221221 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (288/31603 : ℚ) ≤ (1776/119119 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1776/119119 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA19_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (23328/2025023 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA19) (γnew := (23328/2025023 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (9216/289289 : ℚ) else (1776/119119 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (9216/289289 : ℚ); norm_num
    · show (0 : ℚ) < (1776/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (9216/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA19_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (1776/119119 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A19_7 hv1 hv2
    · exact w15LB_A19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (23328/2025023 : ℚ) ≤ (9216/289289 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((9216/289289 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (23328/2025023 : ℚ) ≤ (1776/119119 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1776/119119 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA19_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (51552/2433431 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA19) (γnew := (51552/2433431 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (6504/221221 : ℚ) else (5064/187187 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6504/221221 : ℚ); norm_num
    · show (0 : ℚ) < (5064/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (6504/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA19_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (5064/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA19_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A19_11 hv1 hv2
    · exact w15LB_A19_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (51552/2433431 : ℚ) ≤ (6504/221221 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((6504/221221 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (51552/2433431 : ℚ) ≤ (5064/187187 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((5064/187187 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA19_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (75168/3182179 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA19) (γnew := (75168/3182179 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (9216/289289 : ℚ) else (5064/187187 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (9216/289289 : ℚ); norm_num
    · show (0 : ℚ) < (5064/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (9216/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA19_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (5064/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA19_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A19_11 hv1 hv2
    · exact w15LB_A19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (75168/3182179 : ℚ) ≤ (9216/289289 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((9216/289289 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (75168/3182179 : ℚ) ≤ (5064/187187 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((5064/187187 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA19_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (97632/3760757 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA19) (γnew := (97632/3760757 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (9216/289289 : ℚ) else (6504/221221 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (9216/289289 : ℚ); norm_num
    · show (0 : ℚ) < (6504/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (9216/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA19_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (6504/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA19_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A19_13 hv1 hv2
    · exact w15LB_A19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (97632/3760757 : ℚ) ≤ (9216/289289 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((9216/289289 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (97632/3760757 : ℚ) ≤ (6504/221221 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((6504/221221 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA19_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (2592/2433431 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA19) (γnew := (2592/2433431 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (51552/2433431 : ℚ) else if p = 11 then (288/31603 : ℚ) else (8928/1310309 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (51552/2433431 : ℚ); norm_num
    · show (0 : ℚ) < (288/31603 : ℚ); norm_num
    · show (0 : ℚ) < (8928/1310309 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (51552/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA19_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (288/31603 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA19_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (8928/1310309 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA19_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A19_7 hv1 hv2
    · exact w15LB_A19_11 hv1 hv2
    · exact w15LB_A19_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2592/2433431 : ℚ) ≤ (51552/2433431 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((51552/2433431 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (2592/2433431 : ℚ) ≤ (288/31603 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((288/31603 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (2592/2433431 : ℚ) ≤ (8928/1310309 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((8928/1310309 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h11v : e' 11 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h11v,h13v] <;> norm_num [w15deltaA19]
  · exact he
theorem w15gapA19_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (76896/22275253 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA19) (γnew := (76896/22275253 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (75168/3182179 : ℚ) else if p = 11 then (23328/2025023 : ℚ) else (8928/1310309 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (75168/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (23328/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (8928/1310309 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (75168/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA19_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (23328/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA19_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (8928/1310309 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA19_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A19_7 hv1 hv2
    · exact w15LB_A19_11 hv1 hv2
    · exact w15LB_A19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (76896/22275253 : ℚ) ≤ (75168/3182179 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((75168/3182179 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (76896/22275253 : ℚ) ≤ (23328/2025023 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((23328/2025023 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (76896/22275253 : ℚ) ≤ (8928/1310309 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((8928/1310309 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA19_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (21600/3760757 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA19) (γnew := (21600/3760757 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (97632/3760757 : ℚ) else if p = 13 then (23328/2025023 : ℚ) else (288/31603 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (97632/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (23328/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (288/31603 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (97632/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA19_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (23328/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA19_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (288/31603 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA19_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A19_7 hv1 hv2
    · exact w15LB_A19_13 hv1 hv2
    · exact w15LB_A19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (21600/3760757 : ℚ) ≤ (97632/3760757 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((97632/3760757 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (21600/3760757 : ℚ) ≤ (23328/2025023 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((23328/2025023 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (21600/3760757 : ℚ) ≤ (288/31603 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((288/31603 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA19_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (735264/41368327 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA19) (γnew := (735264/41368327 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (97632/3760757 : ℚ) else if p = 13 then (75168/3182179 : ℚ) else (51552/2433431 : ℚ)))
  · norm_num [w15deltaA19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (97632/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (75168/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (51552/2433431 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (97632/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA19_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (75168/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA19_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (51552/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA19_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A19_11 hv1 hv2
    · exact w15LB_A19_13 hv1 hv2
    · exact w15LB_A19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (735264/41368327 : ℚ) ≤ (97632/3760757 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((97632/3760757 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (735264/41368327 : ℚ) ≤ (75168/3182179 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((75168/3182179 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
    · show (735264/41368327 : ℚ) ≤ (51552/2433431 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((51552/2433431 : ℚ) + (1 - w15deltaA19)); norm_num [w15deltaA19]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w15gapA23_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (768/119119 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w15deltaA23) (by norm_num) (fun v hv1 hv2 => w15LB_A23_7 hv1 hv2) hv
  have hγ : (768/119119 : ℚ) = w15deltaA23 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA23_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (3480/187187 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaA23) (by norm_num) (fun v hv1 hv2 => w15LB_A23_11 hv1 hv2) hv
  have hγ : (3480/187187 : ℚ) = w15deltaA23 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA23_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (4632/221221 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w15deltaA23) (by norm_num) (fun v hv1 hv2 => w15LB_A23_13 hv1 hv2) hv
  have hγ : (4632/221221 : ℚ) = w15deltaA23 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA23_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (6768/289289 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaA23) (by norm_num) (fun v hv1 hv2 => w15LB_A23_17 hv1 hv2) hv
  have hγ : (6768/289289 : ℚ) = w15deltaA23 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA23_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (1680/294151 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA23) (γnew := (1680/294151 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (3480/187187 : ℚ) else (768/119119 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3480/187187 : ℚ); norm_num
    · show (0 : ℚ) < (768/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (3480/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA23_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (768/119119 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A23_7 hv1 hv2
    · exact w15LB_A23_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1680/294151 : ℚ) ≤ (3480/187187 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((3480/187187 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (1680/294151 : ℚ) ≤ (768/119119 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((768/119119 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h7v,h11v] <;> norm_num [w15deltaA23]
  · exact he
theorem w15gapA23_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (144/221221 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA23) (γnew := (144/221221 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (4632/221221 : ℚ) else (768/119119 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4632/221221 : ℚ); norm_num
    · show (0 : ℚ) < (768/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (4632/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA23_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (768/119119 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A23_7 hv1 hv2
    · exact w15LB_A23_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (144/221221 : ℚ) ≤ (4632/221221 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((4632/221221 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (144/221221 : ℚ) ≤ (768/119119 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((768/119119 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w15deltaA23]
  · exact he
theorem w15gapA23_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (6192/2025023 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA23) (γnew := (6192/2025023 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (6768/289289 : ℚ) else (768/119119 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6768/289289 : ℚ); norm_num
    · show (0 : ℚ) < (768/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (6768/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA23_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (768/119119 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A23_7 hv1 hv2
    · exact w15LB_A23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (6192/2025023 : ℚ) ≤ (6768/289289 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((6768/289289 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (6192/2025023 : ℚ) ≤ (768/119119 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((768/119119 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h17v] <;> norm_num [w15deltaA23]
  · exact he
theorem w15gapA23_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (30960/2433431 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA23) (γnew := (30960/2433431 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (4632/221221 : ℚ) else (3480/187187 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4632/221221 : ℚ); norm_num
    · show (0 : ℚ) < (3480/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (4632/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA23_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (3480/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA23_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A23_11 hv1 hv2
    · exact w15LB_A23_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (30960/2433431 : ℚ) ≤ (4632/221221 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4632/221221 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (30960/2433431 : ℚ) ≤ (3480/187187 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((3480/187187 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA23_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (48240/3182179 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA23) (γnew := (48240/3182179 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (6768/289289 : ℚ) else (3480/187187 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6768/289289 : ℚ); norm_num
    · show (0 : ℚ) < (3480/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (6768/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA23_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (3480/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA23_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A23_11 hv1 hv2
    · exact w15LB_A23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (48240/3182179 : ℚ) ≤ (6768/289289 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((6768/289289 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (48240/3182179 : ℚ) ≤ (3480/187187 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3480/187187 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA23_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (65808/3760757 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA23) (γnew := (65808/3760757 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (6768/289289 : ℚ) else (4632/221221 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6768/289289 : ℚ); norm_num
    · show (0 : ℚ) < (4632/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (6768/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA23_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (4632/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA23_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A23_13 hv1 hv2
    · exact w15LB_A23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (65808/3760757 : ℚ) ≤ (6768/289289 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((6768/289289 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (65808/3760757 : ℚ) ≤ (4632/221221 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4632/221221 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA23_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (172080/294445151 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA23) (γnew := (172080/294445151 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (30960/2433431 : ℚ) else if p = 11 then (144/221221 : ℚ) else (1680/294151 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (30960/2433431 : ℚ); norm_num
    · show (0 : ℚ) < (144/221221 : ℚ); norm_num
    · show (0 : ℚ) < (1680/294151 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (30960/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA23_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (144/221221 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA23_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (1680/294151 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA23_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A23_7 hv1 hv2
    · exact w15LB_A23_11 hv1 hv2
    · exact w15LB_A23_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (172080/294445151 : ℚ) ≤ (30960/2433431 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((30960/2433431 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (172080/294445151 : ℚ) ≤ (144/221221 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((144/221221 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (172080/294445151 : ℚ) ≤ (1680/294151 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((1680/294151 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    rcases hc11 with h11v|h11v <;> rw [h7v,h11v,h13v] <;> norm_num [w15deltaA23]
  · exact he
theorem w15gapA23_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (81360/35003969 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA23) (γnew := (81360/35003969 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (48240/3182179 : ℚ) else if p = 11 then (6192/2025023 : ℚ) else (1680/294151 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (48240/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (6192/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (1680/294151 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (48240/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA23_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (6192/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA23_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (1680/294151 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA23_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A23_7 hv1 hv2
    · exact w15LB_A23_11 hv1 hv2
    · exact w15LB_A23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (81360/35003969 : ℚ) ≤ (48240/3182179 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((48240/3182179 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (81360/35003969 : ℚ) ≤ (6192/2025023 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((6192/2025023 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (81360/35003969 : ℚ) ≤ (1680/294151 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((1680/294151 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h11v : e' 11 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h11v,h17v] <;> norm_num [w15deltaA23]
  · exact he
theorem w15gapA23_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (28944/63932869 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA23) (γnew := (28944/63932869 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (65808/3760757 : ℚ) else if p = 13 then (6192/2025023 : ℚ) else (144/221221 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (65808/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (6192/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (144/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (65808/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA23_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (6192/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA23_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (144/221221 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA23_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A23_7 hv1 hv2
    · exact w15LB_A23_13 hv1 hv2
    · exact w15LB_A23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (28944/63932869 : ℚ) ≤ (65808/3760757 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((65808/3760757 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (28944/63932869 : ℚ) ≤ (6192/2025023 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((6192/2025023 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (28944/63932869 : ℚ) ≤ (144/221221 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((144/221221 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h13v,h17v] <;> norm_num [w15deltaA23]
  · exact he
theorem w15gapA23_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (385200/41368327 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA23) (γnew := (385200/41368327 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (65808/3760757 : ℚ) else if p = 13 then (48240/3182179 : ℚ) else (30960/2433431 : ℚ)))
  · norm_num [w15deltaA23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (65808/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (48240/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (30960/2433431 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (65808/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA23_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (48240/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA23_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (30960/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA23_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A23_11 hv1 hv2
    · exact w15LB_A23_13 hv1 hv2
    · exact w15LB_A23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (385200/41368327 : ℚ) ≤ (65808/3760757 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((65808/3760757 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (385200/41368327 : ℚ) ≤ (48240/3182179 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((48240/3182179 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
    · show (385200/41368327 : ℚ) ≤ (30960/2433431 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((30960/2433431 : ℚ) + (1 - w15deltaA23)); norm_num [w15deltaA23]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w15gapA29_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (12906/833833 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 2) (δ := w15deltaA29) (by norm_num) (fun v hv1 hv2 => w15LB_A29_7 hv1 hv2) hv
  have hγ : (12906/833833 : ℚ) = w15deltaA29 - 1 / (7 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA29_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (1896/187187 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaA29) (by norm_num) (fun v hv1 hv2 => w15LB_A29_11 hv1 hv2) hv
  have hγ : (1896/187187 : ℚ) = w15deltaA29 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA29_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (2760/221221 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w15deltaA29) (by norm_num) (fun v hv1 hv2 => w15LB_A29_13 hv1 hv2) hv
  have hγ : (2760/221221 : ℚ) = w15deltaA29 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA29_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (4320/289289 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaA29) (by norm_num) (fun v hv1 hv2 => w15LB_A29_17 hv1 hv2) hv
  have hγ : (4320/289289 : ℚ) = w15deltaA29 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA29_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (66384/9172163 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA29) (γnew := (66384/9172163 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (1896/187187 : ℚ) else (12906/833833 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1896/187187 : ℚ); norm_num
    · show (0 : ℚ) < (12906/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (1896/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA29_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (12906/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA29_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A29_7 hv1 hv2
    · exact w15LB_A29_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (66384/9172163 : ℚ) ≤ (1896/187187 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1896/187187 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (66384/9172163 : ℚ) ≤ (12906/833833 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((12906/833833 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he
theorem w15gapA29_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (14832/1548547 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA29) (γnew := (14832/1548547 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (2760/221221 : ℚ) else (12906/833833 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2760/221221 : ℚ); norm_num
    · show (0 : ℚ) < (12906/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (2760/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA29_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (12906/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA29_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A29_7 hv1 hv2
    · exact w15LB_A29_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (14832/1548547 : ℚ) ≤ (2760/221221 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2760/221221 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (14832/1548547 : ℚ) ≤ (12906/833833 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((12906/833833 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA29_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (170496/14175161 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA29) (γnew := (170496/14175161 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (4320/289289 : ℚ) else (12906/833833 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4320/289289 : ℚ); norm_num
    · show (0 : ℚ) < (12906/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (4320/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA29_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (12906/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA29_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A29_7 hv1 hv2
    · exact w15LB_A29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (170496/14175161 : ℚ) ≤ (4320/289289 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((4320/289289 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (170496/14175161 : ℚ) ≤ (12906/833833 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((12906/833833 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA29_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (10368/2433431 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA29) (γnew := (10368/2433431 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (2760/221221 : ℚ) else (1896/187187 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2760/221221 : ℚ); norm_num
    · show (0 : ℚ) < (1896/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (2760/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA29_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (1896/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA29_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A29_11 hv1 hv2
    · exact w15LB_A29_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (10368/2433431 : ℚ) ≤ (2760/221221 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((2760/221221 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (10368/2433431 : ℚ) ≤ (1896/187187 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((1896/187187 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h11v,h13v] <;> norm_num [w15deltaA29]
  · exact he
theorem w15gapA29_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (21312/3182179 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA29) (γnew := (21312/3182179 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (4320/289289 : ℚ) else (1896/187187 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4320/289289 : ℚ); norm_num
    · show (0 : ℚ) < (1896/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (4320/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA29_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (1896/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA29_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A29_11 hv1 hv2
    · exact w15LB_A29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (21312/3182179 : ℚ) ≤ (4320/289289 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((4320/289289 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (21312/3182179 : ℚ) ≤ (1896/187187 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1896/187187 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA29_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (33984/3760757 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA29) (γnew := (33984/3760757 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (4320/289289 : ℚ) else (2760/221221 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4320/289289 : ℚ); norm_num
    · show (0 : ℚ) < (2760/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (4320/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA29_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (2760/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA29_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A29_13 hv1 hv2
    · exact w15LB_A29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (33984/3760757 : ℚ) ≤ (4320/289289 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((4320/289289 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (33984/3760757 : ℚ) ≤ (2760/221221 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2760/221221 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA29_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (23616/17034017 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA29) (γnew := (23616/17034017 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (10368/2433431 : ℚ) else if p = 11 then (14832/1548547 : ℚ) else (66384/9172163 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (10368/2433431 : ℚ); norm_num
    · show (0 : ℚ) < (14832/1548547 : ℚ); norm_num
    · show (0 : ℚ) < (66384/9172163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (10368/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA29_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (14832/1548547 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA29_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (66384/9172163 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA29_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A29_7 hv1 hv2
    · exact w15LB_A29_11 hv1 hv2
    · exact w15LB_A29_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (23616/17034017 : ℚ) ≤ (10368/2433431 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((10368/2433431 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (23616/17034017 : ℚ) ≤ (14832/1548547 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((14832/1548547 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (23616/17034017 : ℚ) ≤ (66384/9172163 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((66384/9172163 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h11v,h13v] <;> norm_num [w15deltaA29]
  · exact he
theorem w15gapA29_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (595008/155926771 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA29) (γnew := (595008/155926771 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (21312/3182179 : ℚ) else if p = 11 then (170496/14175161 : ℚ) else (66384/9172163 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (21312/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (170496/14175161 : ℚ); norm_num
    · show (0 : ℚ) < (66384/9172163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (21312/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA29_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (170496/14175161 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA29_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (66384/9172163 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA29_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A29_7 hv1 hv2
    · exact w15LB_A29_11 hv1 hv2
    · exact w15LB_A29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (595008/155926771 : ℚ) ≤ (21312/3182179 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((21312/3182179 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (595008/155926771 : ℚ) ≤ (170496/14175161 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((170496/14175161 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (595008/155926771 : ℚ) ≤ (66384/9172163 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((66384/9172163 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA29_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (161856/26325299 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA29) (γnew := (161856/26325299 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (33984/3760757 : ℚ) else if p = 13 then (170496/14175161 : ℚ) else (14832/1548547 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (33984/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (170496/14175161 : ℚ); norm_num
    · show (0 : ℚ) < (14832/1548547 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (33984/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA29_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (170496/14175161 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA29_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (14832/1548547 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA29_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A29_7 hv1 hv2
    · exact w15LB_A29_13 hv1 hv2
    · exact w15LB_A29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (161856/26325299 : ℚ) ≤ (33984/3760757 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((33984/3760757 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (161856/26325299 : ℚ) ≤ (170496/14175161 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((170496/14175161 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (161856/26325299 : ℚ) ≤ (14832/1548547 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((14832/1548547 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA29_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (35136/41368327 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA29) (γnew := (35136/41368327 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (33984/3760757 : ℚ) else if p = 13 then (21312/3182179 : ℚ) else (10368/2433431 : ℚ)))
  · norm_num [w15deltaA29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (33984/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (21312/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (10368/2433431 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (33984/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA29_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (21312/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA29_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (10368/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA29_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A29_11 hv1 hv2
    · exact w15LB_A29_13 hv1 hv2
    · exact w15LB_A29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (35136/41368327 : ℚ) ≤ (33984/3760757 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((33984/3760757 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (35136/41368327 : ℚ) ≤ (21312/3182179 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((21312/3182179 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
    · show (35136/41368327 : ℚ) ≤ (10368/2433431 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((10368/2433431 : ℚ) + (1 - w15deltaA29)); norm_num [w15deltaA29]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h11v,h13v,h17v] <;> norm_num [w15deltaA29]
  · exact he

theorem w15gapA31_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (11142/833833 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 2) (δ := w15deltaA31) (by norm_num) (fun v hv1 hv2 => w15LB_A31_7 hv1 hv2) hv
  have hγ : (11142/833833 : ℚ) = w15deltaA31 - 1 / (7 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA31_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (1500/187187 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaA31) (by norm_num) (fun v hv1 hv2 => w15LB_A31_11 hv1 hv2) hv
  have hγ : (1500/187187 : ℚ) = w15deltaA31 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA31_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (2292/221221 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w15deltaA31) (by norm_num) (fun v hv1 hv2 => w15LB_A31_13 hv1 hv2) hv
  have hγ : (2292/221221 : ℚ) = w15deltaA31 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA31_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (3708/289289 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaA31) (by norm_num) (fun v hv1 hv2 => w15LB_A31_17 hv1 hv2) hv
  have hγ : (3708/289289 : ℚ) = w15deltaA31 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA31_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (46980/9172163 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA31) (γnew := (46980/9172163 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (1500/187187 : ℚ) else (11142/833833 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1500/187187 : ℚ); norm_num
    · show (0 : ℚ) < (11142/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (1500/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA31_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (11142/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA31_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A31_7 hv1 hv2
    · exact w15LB_A31_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (46980/9172163 : ℚ) ≤ (1500/187187 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1500/187187 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (46980/9172163 : ℚ) ≤ (11142/833833 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((11142/833833 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he
theorem w15gapA31_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (11556/1548547 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA31) (γnew := (11556/1548547 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (2292/221221 : ℚ) else (11142/833833 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2292/221221 : ℚ); norm_num
    · show (0 : ℚ) < (11142/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (2292/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA31_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (11142/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA31_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A31_7 hv1 hv2
    · exact w15LB_A31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (11556/1548547 : ℚ) ≤ (2292/221221 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2292/221221 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (11556/1548547 : ℚ) ≤ (11142/833833 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((11142/833833 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA31_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (140508/14175161 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA31) (γnew := (140508/14175161 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (3708/289289 : ℚ) else (11142/833833 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3708/289289 : ℚ); norm_num
    · show (0 : ℚ) < (11142/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (3708/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA31_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (11142/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA31_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A31_7 hv1 hv2
    · exact w15LB_A31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (140508/14175161 : ℚ) ≤ (3708/289289 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((3708/289289 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (140508/14175161 : ℚ) ≤ (11142/833833 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((11142/833833 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA31_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (5220/2433431 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA31) (γnew := (5220/2433431 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (2292/221221 : ℚ) else (1500/187187 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2292/221221 : ℚ); norm_num
    · show (0 : ℚ) < (1500/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (2292/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA31_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (1500/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA31_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A31_11 hv1 hv2
    · exact w15LB_A31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (5220/2433431 : ℚ) ≤ (2292/221221 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((2292/221221 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (5220/2433431 : ℚ) ≤ (1500/187187 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((1500/187187 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h11v,h13v] <;> norm_num [w15deltaA31]
  · exact he
theorem w15gapA31_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (14580/3182179 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA31) (γnew := (14580/3182179 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (3708/289289 : ℚ) else (1500/187187 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3708/289289 : ℚ); norm_num
    · show (0 : ℚ) < (1500/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (3708/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA31_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (1500/187187 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA31_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A31_11 hv1 hv2
    · exact w15LB_A31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (14580/3182179 : ℚ) ≤ (3708/289289 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((3708/289289 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (14580/3182179 : ℚ) ≤ (1500/187187 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1500/187187 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA31_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (26028/3760757 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA31) (γnew := (26028/3760757 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (3708/289289 : ℚ) else (2292/221221 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3708/289289 : ℚ); norm_num
    · show (0 : ℚ) < (2292/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (3708/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA31_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (2292/221221 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA31_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A31_13 hv1 hv2
    · exact w15LB_A31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (26028/3760757 : ℚ) ≤ (3708/289289 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((3708/289289 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (26028/3760757 : ℚ) ≤ (2292/221221 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2292/221221 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA31_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (206820/119238119 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA31) (γnew := (206820/119238119 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (5220/2433431 : ℚ) else if p = 11 then (11556/1548547 : ℚ) else (46980/9172163 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (5220/2433431 : ℚ); norm_num
    · show (0 : ℚ) < (11556/1548547 : ℚ); norm_num
    · show (0 : ℚ) < (46980/9172163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (5220/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA31_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (11556/1548547 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA31_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (46980/9172163 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA31_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A31_7 hv1 hv2
    · exact w15LB_A31_11 hv1 hv2
    · exact w15LB_A31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (206820/119238119 : ℚ) ≤ (5220/2433431 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((5220/2433431 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (206820/119238119 : ℚ) ≤ (11556/1548547 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((11556/1548547 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (206820/119238119 : ℚ) ≤ (46980/9172163 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((46980/9172163 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h11v,h13v] <;> norm_num [w15deltaA31]
  · exact he
theorem w15gapA31_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (265140/155926771 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA31) (γnew := (265140/155926771 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (14580/3182179 : ℚ) else if p = 11 then (140508/14175161 : ℚ) else (46980/9172163 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (14580/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (140508/14175161 : ℚ); norm_num
    · show (0 : ℚ) < (46980/9172163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (14580/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA31_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (140508/14175161 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA31_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (46980/9172163 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA31_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A31_7 hv1 hv2
    · exact w15LB_A31_11 hv1 hv2
    · exact w15LB_A31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (265140/155926771 : ℚ) ≤ (14580/3182179 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((14580/3182179 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (265140/155926771 : ℚ) ≤ (140508/14175161 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((140508/14175161 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (265140/155926771 : ℚ) ≤ (46980/9172163 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((46980/9172163 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h11v,h17v] <;> norm_num [w15deltaA31]
  · exact he
theorem w15gapA31_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (106164/26325299 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA31) (γnew := (106164/26325299 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (26028/3760757 : ℚ) else if p = 13 then (140508/14175161 : ℚ) else (11556/1548547 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (26028/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (140508/14175161 : ℚ); norm_num
    · show (0 : ℚ) < (11556/1548547 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (26028/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA31_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (140508/14175161 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA31_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (11556/1548547 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA31_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A31_7 hv1 hv2
    · exact w15LB_A31_13 hv1 hv2
    · exact w15LB_A31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (106164/26325299 : ℚ) ≤ (26028/3760757 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((26028/3760757 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (106164/26325299 : ℚ) ≤ (140508/14175161 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((140508/14175161 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (106164/26325299 : ℚ) ≤ (11556/1548547 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((11556/1548547 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA31_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (1367460/703261559 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA31) (γnew := (1367460/703261559 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (26028/3760757 : ℚ) else if p = 13 then (14580/3182179 : ℚ) else (5220/2433431 : ℚ)))
  · norm_num [w15deltaA31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (26028/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (14580/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (5220/2433431 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (26028/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA31_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (14580/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA31_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (5220/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA31_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A31_11 hv1 hv2
    · exact w15LB_A31_13 hv1 hv2
    · exact w15LB_A31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1367460/703261559 : ℚ) ≤ (26028/3760757 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((26028/3760757 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (1367460/703261559 : ℚ) ≤ (14580/3182179 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((14580/3182179 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
    · show (1367460/703261559 : ℚ) ≤ (5220/2433431 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((5220/2433431 : ℚ) + (1 - w15deltaA31)); norm_num [w15deltaA31]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h11v,h13v,h17v] <;> norm_num [w15deltaA31]
  · exact he

theorem w15gapA37_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (132318/15842827 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 2) (δ := w15deltaA37) (by norm_num) (fun v hv1 hv2 => w15LB_A37_7 hv1 hv2) hv
  have hγ : (132318/15842827 : ℚ) = w15deltaA37 - 1 / (7 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA37_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (10680/3556553 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaA37) (by norm_num) (fun v hv1 hv2 => w15LB_A37_11 hv1 hv2) hv
  have hγ : (10680/3556553 : ℚ) = w15deltaA37 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA37_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (22488/4203199 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w15deltaA37) (by norm_num) (fun v hv1 hv2 => w15LB_A37_13 hv1 hv2) hv
  have hγ : (22488/4203199 : ℚ) = w15deltaA37 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA37_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (42912/5496491 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaA37) (by norm_num) (fun v hv1 hv2 => w15LB_A37_17 hv1 hv2) hv
  have hγ : (42912/5496491 : ℚ) = w15deltaA37 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA37_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (19440/174271097 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA37) (γnew := (19440/174271097 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (10680/3556553 : ℚ) else (132318/15842827 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10680/3556553 : ℚ); norm_num
    · show (0 : ℚ) < (132318/15842827 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (10680/3556553 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA37_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (132318/15842827 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA37_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A37_7 hv1 hv2
    · exact w15LB_A37_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (19440/174271097 : ℚ) ≤ (10680/3556553 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((10680/3556553 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (19440/174271097 : ℚ) ≤ (132318/15842827 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((132318/15842827 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h7v,h11v] <;> norm_num [w15deltaA37]
  · exact he
theorem w15gapA37_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (72144/29422393 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA37) (γnew := (72144/29422393 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (22488/4203199 : ℚ) else (132318/15842827 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (22488/4203199 : ℚ); norm_num
    · show (0 : ℚ) < (132318/15842827 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (22488/4203199 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA37_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (132318/15842827 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA37_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A37_7 hv1 hv2
    · exact w15LB_A37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (72144/29422393 : ℚ) ≤ (22488/4203199 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((22488/4203199 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (72144/29422393 : ℚ) ≤ (132318/15842827 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((132318/15842827 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w15deltaA37]
  · exact he
theorem w15gapA37_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (1320192/269328059 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA37) (γnew := (1320192/269328059 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (42912/5496491 : ℚ) else (132318/15842827 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (42912/5496491 : ℚ); norm_num
    · show (0 : ℚ) < (132318/15842827 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (42912/5496491 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA37_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (132318/15842827 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA37_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A37_7 hv1 hv2
    · exact w15LB_A37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1320192/269328059 : ℚ) ≤ (42912/5496491 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((42912/5496491 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (1320192/269328059 : ℚ) ≤ (132318/15842827 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((132318/15842827 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA37_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (1533600/601057457 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA37) (γnew := (1533600/601057457 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (22488/4203199 : ℚ) else (10680/3556553 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (22488/4203199 : ℚ); norm_num
    · show (0 : ℚ) < (10680/3556553 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (22488/4203199 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA37_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (10680/3556553 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA37_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A37_11 hv1 hv2
    · exact w15LB_A37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1533600/601057457 : ℚ) ≤ (22488/4203199 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((22488/4203199 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (1533600/601057457 : ℚ) ≤ (10680/3556553 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((10680/3556553 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h11v,h13v] <;> norm_num [w15deltaA37]
  · exact he
theorem w15gapA37_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (2879040/1027843817 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA37) (γnew := (2879040/1027843817 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (42912/5496491 : ℚ) else (10680/3556553 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (42912/5496491 : ℚ); norm_num
    · show (0 : ℚ) < (10680/3556553 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (42912/5496491 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA37_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (10680/3556553 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA37_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A37_11 hv1 hv2
    · exact w15LB_A37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2879040/1027843817 : ℚ) ≤ (42912/5496491 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((42912/5496491 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (2879040/1027843817 : ℚ) ≤ (10680/3556553 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((10680/3556553 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h11v,h17v] <;> norm_num [w15deltaA37]
  · exact he
theorem w15gapA37_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (136512/71454383 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA37) (γnew := (136512/71454383 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (42912/5496491 : ℚ) else (22488/4203199 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (42912/5496491 : ℚ); norm_num
    · show (0 : ℚ) < (22488/4203199 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (42912/5496491 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA37_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (22488/4203199 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA37_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A37_13 hv1 hv2
    · exact w15LB_A37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (136512/71454383 : ℚ) ≤ (42912/5496491 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((42912/5496491 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (136512/71454383 : ℚ) ≤ (22488/4203199 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((22488/4203199 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h13v,h17v] <;> norm_num [w15deltaA37]
  · exact he
theorem w15gapA37_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (4207680/54696228587 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA37) (γnew := (4207680/54696228587 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 2 else if p = 11 then 1 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (1533600/601057457 : ℚ) else if p = 11 then (72144/29422393 : ℚ) else (19440/174271097 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1533600/601057457 : ℚ); norm_num
    · show (0 : ℚ) < (72144/29422393 : ℚ); norm_num
    · show (0 : ℚ) < (19440/174271097 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (1533600/601057457 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA37_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (72144/29422393 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA37_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (19440/174271097 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA37_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A37_7 hv1 hv2
    · exact w15LB_A37_11 hv1 hv2
    · exact w15LB_A37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4207680/54696228587 : ℚ) ≤ (1533600/601057457 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((1533600/601057457 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (4207680/54696228587 : ℚ) ≤ (72144/29422393 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((72144/29422393 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (4207680/54696228587 : ℚ) ≤ (19440/174271097 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((19440/174271097 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    have hc13 : e' 13 = 1 ∨ e' 13 = 2 := by omega
    rcases hc13 with h13v|h13v <;> rw [h7v,h11v,h13v] <;> norm_num [w15deltaA37]
  · exact he
theorem w15gapA37_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (85371840/856193899561 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA37) (γnew := (85371840/856193899561 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 2 else if p = 11 then 1 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (2879040/1027843817 : ℚ) else if p = 11 then (1320192/269328059 : ℚ) else (19440/174271097 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2879040/1027843817 : ℚ); norm_num
    · show (0 : ℚ) < (1320192/269328059 : ℚ); norm_num
    · show (0 : ℚ) < (19440/174271097 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (2879040/1027843817 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA37_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (1320192/269328059 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA37_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (19440/174271097 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA37_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A37_7 hv1 hv2
    · exact w15LB_A37_11 hv1 hv2
    · exact w15LB_A37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (85371840/856193899561 : ℚ) ≤ (2879040/1027843817 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((2879040/1027843817 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (85371840/856193899561 : ℚ) ≤ (1320192/269328059 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((1320192/269328059 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (85371840/856193899561 : ℚ) ≤ (19440/174271097 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((19440/174271097 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    have hc17 : e' 17 = 1 ∨ e' 17 = 2 := by omega
    rcases hc17 with h17v|h17v <;> rw [h7v,h11v,h17v] <;> norm_num [w15deltaA37]
  · exact he
theorem w15gapA37_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (5244480/3501264767 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA37) (γnew := (5244480/3501264767 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 2 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (136512/71454383 : ℚ) else if p = 13 then (1320192/269328059 : ℚ) else (72144/29422393 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (136512/71454383 : ℚ); norm_num
    · show (0 : ℚ) < (1320192/269328059 : ℚ); norm_num
    · show (0 : ℚ) < (72144/29422393 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (136512/71454383 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA37_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (1320192/269328059 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA37_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (72144/29422393 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA37_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A37_7 hv1 hv2
    · exact w15LB_A37_13 hv1 hv2
    · exact w15LB_A37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5244480/3501264767 : ℚ) ≤ (136512/71454383 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((136512/71454383 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (5244480/3501264767 : ℚ) ≤ (1320192/269328059 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((1320192/269328059 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (5244480/3501264767 : ℚ) ≤ (72144/29422393 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((72144/29422393 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h13v,h17v] <;> norm_num [w15deltaA37]
  · exact he
theorem w15gapA37_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (10082880/8645980343 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA37) (γnew := (10082880/8645980343 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (136512/71454383 : ℚ) else if p = 13 then (2879040/1027843817 : ℚ) else (1533600/601057457 : ℚ)))
  · norm_num [w15deltaA37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (136512/71454383 : ℚ); norm_num
    · show (0 : ℚ) < (2879040/1027843817 : ℚ); norm_num
    · show (0 : ℚ) < (1533600/601057457 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (136512/71454383 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA37_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (2879040/1027843817 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA37_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (1533600/601057457 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA37_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A37_11 hv1 hv2
    · exact w15LB_A37_13 hv1 hv2
    · exact w15LB_A37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (10082880/8645980343 : ℚ) ≤ (136512/71454383 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((136512/71454383 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (10082880/8645980343 : ℚ) ≤ (2879040/1027843817 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((2879040/1027843817 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
    · show (10082880/8645980343 : ℚ) ≤ (1533600/601057457 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((1533600/601057457 : ℚ) + (1 - w15deltaA37)); norm_num [w15deltaA37]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h11v,h13v,h17v] <;> norm_num [w15deltaA37]
  · exact he

theorem w15gapA41_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4842/833833 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 2) (δ := w15deltaA41) (by norm_num) (fun v hv1 hv2 => w15LB_A41_7 hv1 hv2) hv
  have hγ : (4842/833833 : ℚ) = w15deltaA41 - 1 / (7 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA41_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (600/1310309 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaA41) (by norm_num) (fun v hv1 hv2 => w15LB_A41_11 hv1 hv2) hv
  have hγ : (600/1310309 : ℚ) = w15deltaA41 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA41_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4344/1548547 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w15deltaA41) (by norm_num) (fun v hv1 hv2 => w15LB_A41_13 hv1 hv2) hv
  have hγ : (4344/1548547 : ℚ) = w15deltaA41 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA41_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (10656/2025023 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaA41) (by norm_num) (fun v hv1 hv2 => w15LB_A41_17 hv1 hv2) hv
  have hγ : (10656/2025023 : ℚ) = w15deltaA41 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA41_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (2880/64205141 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA41) (γnew := (2880/64205141 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 3 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (600/1310309 : ℚ) else (4842/833833 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (600/1310309 : ℚ); norm_num
    · show (0 : ℚ) < (4842/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (600/1310309 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA41_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4842/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA41_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A41_7 hv1 hv2
    · exact w15LB_A41_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2880/64205141 : ℚ) ≤ (600/1310309 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((600/1310309 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (2880/64205141 : ℚ) ≤ (4842/833833 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((4842/833833 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc7 : e' 7 = 2 ∨ e' 7 = 3 := by omega
    have h11v : e' 11 = 1 := by omega
    rcases hc7 with h7v|h7v <;> rw [h7v,h11v] <;> norm_num [w15deltaA41]
  · exact he
theorem w15gapA41_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (25920/10839829 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA41) (γnew := (25920/10839829 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (4344/1548547 : ℚ) else (4842/833833 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4344/1548547 : ℚ); norm_num
    · show (0 : ℚ) < (4842/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4344/1548547 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA41_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4842/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA41_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A41_7 hv1 hv2
    · exact w15LB_A41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (25920/10839829 : ℚ) ≤ (4344/1548547 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((4344/1548547 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (25920/10839829 : ℚ) ≤ (4842/833833 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((4842/833833 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w15deltaA41]
  · exact he
theorem w15gapA41_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (33408/14175161 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA41) (γnew := (33408/14175161 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (10656/2025023 : ℚ) else (4842/833833 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10656/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (4842/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (10656/2025023 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA41_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4842/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA41_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A41_7 hv1 hv2
    · exact w15LB_A41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (33408/14175161 : ℚ) ≤ (10656/2025023 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((10656/2025023 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (33408/14175161 : ℚ) ≤ (4842/833833 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((4842/833833 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h17v] <;> norm_num [w15deltaA41]
  · exact he
theorem w15gapA41_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (1440/221442221 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA41) (γnew := (1440/221442221 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 1 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (4344/1548547 : ℚ) else (600/1310309 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4344/1548547 : ℚ); norm_num
    · show (0 : ℚ) < (600/1310309 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4344/1548547 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA41_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (600/1310309 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA41_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A41_11 hv1 hv2
    · exact w15LB_A41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1440/221442221 : ℚ) ≤ (4344/1548547 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((4344/1548547 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (1440/221442221 : ℚ) ≤ (600/1310309 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((600/1310309 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have hc13 : e' 13 = 1 ∨ e' 13 = 2 := by omega
    rcases hc13 with h13v|h13v <;> rw [h11v,h13v] <;> norm_num [w15deltaA41]
  · exact he
theorem w15gapA41_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (96960/378679301 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA41) (γnew := (96960/378679301 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (10656/2025023 : ℚ) else (600/1310309 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10656/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (600/1310309 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (10656/2025023 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA41_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (600/1310309 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA41_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A41_11 hv1 hv2
    · exact w15LB_A41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (96960/378679301 : ℚ) ≤ (10656/2025023 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((10656/2025023 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (96960/378679301 : ℚ) ≤ (600/1310309 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((600/1310309 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h11v,h17v] <;> norm_num [w15deltaA41]
  · exact he
theorem w15gapA41_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (1164864/447530083 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA41) (γnew := (1164864/447530083 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (10656/2025023 : ℚ) else (4344/1548547 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10656/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (4344/1548547 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (10656/2025023 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA41_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4344/1548547 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA41_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A41_13 hv1 hv2
    · exact w15LB_A41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1164864/447530083 : ℚ) ≤ (10656/2025023 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((10656/2025023 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (1164864/447530083 : ℚ) ≤ (4344/1548547 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((4344/1548547 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h13v,h17v] <;> norm_num [w15deltaA41]
  · exact he
theorem w15gapA41_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (19722240/3721779408347 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA41) (γnew := (19722240/3721779408347 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 5 else if p = 11 then 1 else 3)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (1440/221442221 : ℚ) else if p = 11 then (25920/10839829 : ℚ) else (2880/64205141 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1440/221442221 : ℚ); norm_num
    · show (0 : ℚ) < (25920/10839829 : ℚ); norm_num
    · show (0 : ℚ) < (2880/64205141 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (1440/221442221 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA41_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (25920/10839829 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA41_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (2880/64205141 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA41_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A41_7 hv1 hv2
    · exact w15LB_A41_11 hv1 hv2
    · exact w15LB_A41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (19722240/3721779408347 : ℚ) ≤ (1440/221442221 : ℚ) - (1 / (7 : ℚ) ^ (5 + 2)) * ((1440/221442221 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (19722240/3721779408347 : ℚ) ≤ (25920/10839829 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((25920/10839829 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (19722240/3721779408347 : ℚ) ≤ (2880/64205141 : ℚ) - (1 / (13 : ℚ) ^ (3 + 2)) * ((2880/64205141 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (5 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (3 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc7 : e' 7 = 2 ∨ e' 7 = 3 ∨ e' 7 = 4 ∨ e' 7 = 5 := by omega
    have h11v : e' 11 = 1 := by omega
    have hc13 : e' 13 = 1 ∨ e' 13 = 2 ∨ e' 13 = 3 := by omega
    rcases hc7 with h7v|h7v|h7v|h7v <;> rcases hc13 with h13v|h13v|h13v <;> rw [h7v,h11v,h13v] <;> norm_num [w15deltaA41]
  · exact he
theorem w15gapA41_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (10405440/315439857733 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA41) (γnew := (10405440/315439857733 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 3 else if p = 11 then 1 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (96960/378679301 : ℚ) else if p = 11 then (33408/14175161 : ℚ) else (2880/64205141 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (96960/378679301 : ℚ); norm_num
    · show (0 : ℚ) < (33408/14175161 : ℚ); norm_num
    · show (0 : ℚ) < (2880/64205141 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (96960/378679301 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA41_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (33408/14175161 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA41_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (2880/64205141 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA41_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A41_7 hv1 hv2
    · exact w15LB_A41_11 hv1 hv2
    · exact w15LB_A41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (10405440/315439857733 : ℚ) ≤ (96960/378679301 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((96960/378679301 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (10405440/315439857733 : ℚ) ≤ (33408/14175161 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((33408/14175161 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (10405440/315439857733 : ℚ) ≤ (2880/64205141 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((2880/64205141 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc7 : e' 7 = 2 ∨ e' 7 = 3 := by omega
    have h11v : e' 11 = 1 := by omega
    have hc17 : e' 17 = 1 ∨ e' 17 = 2 := by omega
    rcases hc7 with h7v|h7v <;> rcases hc17 with h17v|h17v <;> rw [h7v,h11v,h17v] <;> norm_num [w15deltaA41]
  · exact he
theorem w15gapA41_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4562496/2395602209 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA41) (γnew := (4562496/2395602209 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 2 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (1164864/447530083 : ℚ) else if p = 13 then (33408/14175161 : ℚ) else (25920/10839829 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1164864/447530083 : ℚ); norm_num
    · show (0 : ℚ) < (33408/14175161 : ℚ); norm_num
    · show (0 : ℚ) < (25920/10839829 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (1164864/447530083 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA41_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (33408/14175161 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA41_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (25920/10839829 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA41_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A41_7 hv1 hv2
    · exact w15LB_A41_13 hv1 hv2
    · exact w15LB_A41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4562496/2395602209 : ℚ) ≤ (1164864/447530083 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((1164864/447530083 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (4562496/2395602209 : ℚ) ≤ (33408/14175161 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((33408/14175161 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (4562496/2395602209 : ℚ) ≤ (25920/10839829 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((25920/10839829 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h13v,h17v] <;> norm_num [w15deltaA41]
  · exact he
theorem w15gapA41_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (107357760/18495075740141 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA41) (γnew := (107357760/18495075740141 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 11 then 1 else if p = 13 then 2 else 3)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (1164864/447530083 : ℚ) else if p = 13 then (96960/378679301 : ℚ) else (1440/221442221 : ℚ)))
  · norm_num [w15deltaA41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1164864/447530083 : ℚ); norm_num
    · show (0 : ℚ) < (96960/378679301 : ℚ); norm_num
    · show (0 : ℚ) < (1440/221442221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (1164864/447530083 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA41_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (96960/378679301 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA41_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (1440/221442221 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA41_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A41_11 hv1 hv2
    · exact w15LB_A41_13 hv1 hv2
    · exact w15LB_A41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (107357760/18495075740141 : ℚ) ≤ (1164864/447530083 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((1164864/447530083 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (107357760/18495075740141 : ℚ) ≤ (96960/378679301 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((96960/378679301 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
    · show (107357760/18495075740141 : ℚ) ≤ (1440/221442221 : ℚ) - (1 / (17 : ℚ) ^ (3 + 2)) * ((1440/221442221 : ℚ) + (1 - w15deltaA41)); norm_num [w15deltaA41]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (3 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 1 := by omega
    have hc13 : e' 13 = 1 ∨ e' 13 = 2 := by omega
    have hc17 : e' 17 = 1 ∨ e' 17 = 2 ∨ e' 17 = 3 := by omega
    rcases hc13 with h13v|h13v <;> rcases hc17 with h17v|h17v|h17v <;> rw [h11v,h13v,h17v] <;> norm_num [w15deltaA41]
  · exact he

theorem w15gapA43_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (43182/9172163 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 2) (δ := w15deltaA43) (by norm_num) (fun v hv1 hv2 => w15LB_A43_7 hv1 hv2) hv
  have hγ : (43182/9172163 : ℚ) = w15deltaA43 - 1 / (7 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA43_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (14150/2059057 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 2) (δ := w15deltaA43) (by norm_num) (fun v hv1 hv2 => w15LB_A43_11 hv1 hv2) hv
  have hγ : (14150/2059057 : ℚ) = w15deltaA43 - 1 / (11 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA43_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (4152/2433431 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w15deltaA43) (by norm_num) (fun v hv1 hv2 => w15LB_A43_13 hv1 hv2) hv
  have hγ : (4152/2433431 : ℚ) = w15deltaA43 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA43_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (13248/3182179 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaA43) (by norm_num) (fun v hv1 hv2 => w15LB_A43_17 hv1 hv2) hv
  have hγ : (13248/3182179 : ℚ) = w15deltaA43 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA43_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (57060/14413399 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA43) (γnew := (57060/14413399 : ℚ)) (LB := (fun p => if p = 7 then 2 else 2)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (14150/2059057 : ℚ) else (43182/9172163 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (14150/2059057 : ℚ); norm_num
    · show (0 : ℚ) < (43182/9172163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (14150/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA43_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (43182/9172163 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA43_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A43_7 hv1 hv2
    · exact w15LB_A43_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (57060/14413399 : ℚ) ≤ (14150/2059057 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((14150/2059057 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (57060/14413399 : ℚ) ≤ (43182/9172163 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((43182/9172163 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he
theorem w15gapA43_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (154080/119238119 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA43) (γnew := (154080/119238119 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (4152/2433431 : ℚ) else (43182/9172163 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4152/2433431 : ℚ); norm_num
    · show (0 : ℚ) < (43182/9172163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (4152/2433431 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA43_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (43182/9172163 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA43_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A43_7 hv1 hv2
    · exact w15LB_A43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (154080/119238119 : ℚ) ≤ (4152/2433431 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((4152/2433431 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (154080/119238119 : ℚ) ≤ (43182/9172163 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((43182/9172163 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w15deltaA43]
  · exact he
theorem w15gapA43_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (196128/155926771 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA43) (γnew := (196128/155926771 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (13248/3182179 : ℚ) else (43182/9172163 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13248/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (43182/9172163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (13248/3182179 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA43_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (43182/9172163 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA43_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A43_7 hv1 hv2
    · exact w15LB_A43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (196128/155926771 : ℚ) ≤ (13248/3182179 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((13248/3182179 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (196128/155926771 : ℚ) ≤ (43182/9172163 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((43182/9172163 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h17v] <;> norm_num [w15deltaA43]
  · exact he
theorem w15gapA43_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (25680/26767741 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA43) (γnew := (25680/26767741 : ℚ)) (LB := (fun p => if p = 11 then 2 else 1)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (4152/2433431 : ℚ) else (14150/2059057 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4152/2433431 : ℚ); norm_num
    · show (0 : ℚ) < (14150/2059057 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (4152/2433431 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA43_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (14150/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA43_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A43_11 hv1 hv2
    · exact w15LB_A43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (25680/26767741 : ℚ) ≤ (4152/2433431 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((4152/2433431 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (25680/26767741 : ℚ) ≤ (14150/2059057 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((14150/2059057 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA43_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (119520/35003969 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA43) (γnew := (119520/35003969 : ℚ)) (LB := (fun p => if p = 11 then 2 else 1)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (13248/3182179 : ℚ) else (14150/2059057 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13248/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (14150/2059057 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (13248/3182179 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA43_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (14150/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA43_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A43_11 hv1 hv2
    · exact w15LB_A43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (119520/35003969 : ℚ) ≤ (13248/3182179 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((13248/3182179 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (119520/35003969 : ℚ) ≤ (14150/2059057 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((14150/2059057 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA43_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (1057632/703261559 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA43) (γnew := (1057632/703261559 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (13248/3182179 : ℚ) else (4152/2433431 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13248/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (4152/2433431 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (13248/3182179 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA43_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (4152/2433431 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA43_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A43_13 hv1 hv2
    · exact w15LB_A43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1057632/703261559 : ℚ) ≤ (13248/3182179 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((13248/3182179 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (1057632/703261559 : ℚ) ≤ (4152/2433431 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((4152/2433431 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h13v,h17v] <;> norm_num [w15deltaA43]
  · exact he
theorem w15gapA43_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (102240/187374187 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA43) (γnew := (102240/187374187 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 2 else 1)) (B := (fun p => if p = 7 then 2 else if p = 11 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (25680/26767741 : ℚ) else if p = 11 then (154080/119238119 : ℚ) else (57060/14413399 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (25680/26767741 : ℚ); norm_num
    · show (0 : ℚ) < (154080/119238119 : ℚ); norm_num
    · show (0 : ℚ) < (57060/14413399 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (25680/26767741 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA43_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (154080/119238119 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA43_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (57060/14413399 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA43_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A43_7 hv1 hv2
    · exact w15LB_A43_11 hv1 hv2
    · exact w15LB_A43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (102240/187374187 : ℚ) ≤ (25680/26767741 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((25680/26767741 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (102240/187374187 : ℚ) ≤ (154080/119238119 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((154080/119238119 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (102240/187374187 : ℚ) ≤ (57060/14413399 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((57060/14413399 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h11v,h13v] <;> norm_num [w15deltaA43]
  · exact he
theorem w15gapA43_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (125280/245027783 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA43) (γnew := (125280/245027783 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 2 else 1)) (B := (fun p => if p = 7 then 2 else if p = 11 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (119520/35003969 : ℚ) else if p = 11 then (196128/155926771 : ℚ) else (57060/14413399 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (119520/35003969 : ℚ); norm_num
    · show (0 : ℚ) < (196128/155926771 : ℚ); norm_num
    · show (0 : ℚ) < (57060/14413399 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (119520/35003969 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA43_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (196128/155926771 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA43_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (57060/14413399 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA43_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A43_7 hv1 hv2
    · exact w15LB_A43_11 hv1 hv2
    · exact w15LB_A43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (125280/245027783 : ℚ) ≤ (119520/35003969 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((119520/35003969 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (125280/245027783 : ℚ) ≤ (196128/155926771 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((196128/155926771 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (125280/245027783 : ℚ) ≤ (57060/14413399 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((57060/14413399 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h11v,h17v] <;> norm_num [w15deltaA43]
  · exact he
theorem w15gapA43_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (21227616/26351624299 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA43) (γnew := (21227616/26351624299 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 2 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (1057632/703261559 : ℚ) else if p = 13 then (196128/155926771 : ℚ) else (154080/119238119 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1057632/703261559 : ℚ); norm_num
    · show (0 : ℚ) < (196128/155926771 : ℚ); norm_num
    · show (0 : ℚ) < (154080/119238119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (1057632/703261559 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA43_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (196128/155926771 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA43_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (154080/119238119 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA43_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A43_7 hv1 hv2
    · exact w15LB_A43_13 hv1 hv2
    · exact w15LB_A43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (21227616/26351624299 : ℚ) ≤ (1057632/703261559 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((1057632/703261559 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (21227616/26351624299 : ℚ) ≤ (196128/155926771 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((196128/155926771 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (21227616/26351624299 : ℚ) ≤ (154080/119238119 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((154080/119238119 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h13v,h17v] <;> norm_num [w15deltaA43]
  · exact he
theorem w15gapA43_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (5857440/7735877149 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA43) (γnew := (5857440/7735877149 : ℚ)) (LB := (fun p => if p = 11 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (1057632/703261559 : ℚ) else if p = 13 then (119520/35003969 : ℚ) else (25680/26767741 : ℚ)))
  · norm_num [w15deltaA43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1057632/703261559 : ℚ); norm_num
    · show (0 : ℚ) < (119520/35003969 : ℚ); norm_num
    · show (0 : ℚ) < (25680/26767741 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (1057632/703261559 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA43_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (119520/35003969 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA43_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (25680/26767741 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA43_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A43_11 hv1 hv2
    · exact w15LB_A43_13 hv1 hv2
    · exact w15LB_A43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5857440/7735877149 : ℚ) ≤ (1057632/703261559 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((1057632/703261559 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (5857440/7735877149 : ℚ) ≤ (119520/35003969 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((119520/35003969 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
    · show (5857440/7735877149 : ℚ) ≤ (25680/26767741 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((25680/26767741 : ℚ) + (1 - w15deltaA43)); norm_num [w15deltaA43]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w15gapA47_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (2322/833833 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 2) (δ := w15deltaA47) (by norm_num) (fun v hv1 hv2 => w15LB_A47_7 hv1 hv2) hv
  have hγ : (2322/833833 : ℚ) = w15deltaA47 - 1 / (7 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA47_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (10190/2059057 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 2) (δ := w15deltaA47) (by norm_num) (fun v hv1 hv2 => w15LB_A47_11 hv1 hv2) hv
  have hγ : (10190/2059057 : ℚ) = w15deltaA47 - 1 / (11 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA47_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (15084/2875873 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 2) (δ := w15deltaA47) (by norm_num) (fun v hv1 hv2 => w15LB_A47_13 hv1 hv2) hv
  have hγ : (15084/2875873 : ℚ) = w15deltaA47 - 1 / (13 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA47_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (648/289289 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaA47) (by norm_num) (fun v hv1 hv2 => w15LB_A47_17 hv1 hv2) hv
  have hγ : (648/289289 : ℚ) = w15deltaA47 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaA47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA47_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (29340/14413399 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA47) (γnew := (29340/14413399 : ℚ)) (LB := (fun p => if p = 7 then 2 else 2)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (10190/2059057 : ℚ) else (2322/833833 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10190/2059057 : ℚ); norm_num
    · show (0 : ℚ) < (2322/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (10190/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA47_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (2322/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA47_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A47_7 hv1 hv2
    · exact w15LB_A47_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (29340/14413399 : ℚ) ≤ (10190/2059057 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((10190/2059057 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (29340/14413399 : ℚ) ≤ (2322/833833 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((2322/833833 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he
theorem w15gapA47_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (328464/140917777 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA47) (γnew := (328464/140917777 : ℚ)) (LB := (fun p => if p = 7 then 2 else 2)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (15084/2875873 : ℚ) else (2322/833833 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15084/2875873 : ℚ); norm_num
    · show (0 : ℚ) < (2322/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (15084/2875873 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA47_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (2322/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA47_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A47_7 hv1 hv2
    · exact w15LB_A47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (328464/140917777 : ℚ) ≤ (15084/2875873 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((15084/2875873 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (328464/140917777 : ℚ) ≤ (2322/833833 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((2322/833833 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA47_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (181080/99226127 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA47) (γnew := (181080/99226127 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (648/289289 : ℚ) else (2322/833833 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (648/289289 : ℚ); norm_num
    · show (0 : ℚ) < (2322/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (648/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA47_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (2322/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA47_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A47_7 hv1 hv2
    · exact w15LB_A47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (181080/99226127 : ℚ) ≤ (648/289289 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((648/289289 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (181080/99226127 : ℚ) ≤ (2322/833833 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((2322/833833 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h17v] <;> norm_num [w15deltaA47]
  · exact he
theorem w15gapA47_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (1563840/347980633 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA47) (γnew := (1563840/347980633 : ℚ)) (LB := (fun p => if p = 11 then 2 else 2)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (15084/2875873 : ℚ) else (10190/2059057 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15084/2875873 : ℚ); norm_num
    · show (0 : ℚ) < (10190/2059057 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (15084/2875873 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA47_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (10190/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA47_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A47_11 hv1 hv2
    · exact w15LB_A47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1563840/347980633 : ℚ) ≤ (15084/2875873 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((15084/2875873 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (1563840/347980633 : ℚ) ≤ (10190/2059057 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((10190/2059057 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA47_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (52200/35003969 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA47) (γnew := (52200/35003969 : ℚ)) (LB := (fun p => if p = 11 then 2 else 1)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (648/289289 : ℚ) else (10190/2059057 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (648/289289 : ℚ); norm_num
    · show (0 : ℚ) < (10190/2059057 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (648/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA47_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (10190/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA47_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A47_11 hv1 hv2
    · exact w15LB_A47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (52200/35003969 : ℚ) ≤ (648/289289 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((648/289289 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (52200/35003969 : ℚ) ≤ (10190/2059057 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((10190/2059057 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA47_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (87336/48889841 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA47) (γnew := (87336/48889841 : ℚ)) (LB := (fun p => if p = 13 then 2 else 1)) (B := (fun p => if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (648/289289 : ℚ) else (15084/2875873 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (648/289289 : ℚ); norm_num
    · show (0 : ℚ) < (15084/2875873 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (648/289289 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA47_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (15084/2875873 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA47_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A47_13 hv1 hv2
    · exact w15LB_A47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (87336/48889841 : ℚ) ≤ (648/289289 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((648/289289 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (87336/48889841 : ℚ) ≤ (15084/2875873 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((15084/2875873 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA47_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (3853800/2435864431 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA47) (γnew := (3853800/2435864431 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 2 else 2)) (B := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (1563840/347980633 : ℚ) else if p = 11 then (328464/140917777 : ℚ) else (29340/14413399 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1563840/347980633 : ℚ); norm_num
    · show (0 : ℚ) < (328464/140917777 : ℚ); norm_num
    · show (0 : ℚ) < (29340/14413399 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (1563840/347980633 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA47_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (328464/140917777 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA47_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (29340/14413399 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA47_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A47_7 hv1 hv2
    · exact w15LB_A47_11 hv1 hv2
    · exact w15LB_A47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3853800/2435864431 : ℚ) ≤ (1563840/347980633 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((1563840/347980633 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (3853800/2435864431 : ℚ) ≤ (328464/140917777 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((328464/140917777 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (3853800/2435864431 : ℚ) ≤ (29340/14413399 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((29340/14413399 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA47_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (1846440/1715194481 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA47) (γnew := (1846440/1715194481 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 2 else 1)) (B := (fun p => if p = 7 then 2 else if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (52200/35003969 : ℚ) else if p = 11 then (181080/99226127 : ℚ) else (29340/14413399 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (52200/35003969 : ℚ); norm_num
    · show (0 : ℚ) < (181080/99226127 : ℚ); norm_num
    · show (0 : ℚ) < (29340/14413399 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (52200/35003969 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA47_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (181080/99226127 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA47_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (29340/14413399 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA47_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A47_7 hv1 hv2
    · exact w15LB_A47_11 hv1 hv2
    · exact w15LB_A47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1846440/1715194481 : ℚ) ≤ (52200/35003969 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((52200/35003969 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (1846440/1715194481 : ℚ) ≤ (181080/99226127 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((181080/99226127 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (1846440/1715194481 : ℚ) ≤ (29340/14413399 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((29340/14413399 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA47_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (22999320/16769215463 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA47) (γnew := (22999320/16769215463 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 13 then 2 else 1)) (B := (fun p => if p = 7 then 2 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (87336/48889841 : ℚ) else if p = 13 then (181080/99226127 : ℚ) else (328464/140917777 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (87336/48889841 : ℚ); norm_num
    · show (0 : ℚ) < (181080/99226127 : ℚ); norm_num
    · show (0 : ℚ) < (328464/140917777 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (87336/48889841 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA47_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (181080/99226127 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA47_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (328464/140917777 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA47_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A47_7 hv1 hv2
    · exact w15LB_A47_13 hv1 hv2
    · exact w15LB_A47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (22999320/16769215463 : ℚ) ≤ (87336/48889841 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((87336/48889841 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (22999320/16769215463 : ℚ) ≤ (181080/99226127 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((181080/99226127 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (22999320/16769215463 : ℚ) ≤ (328464/140917777 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((328464/140917777 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA47_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (6140520/5915670761 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA47) (γnew := (6140520/5915670761 : ℚ)) (LB := (fun p => if p = 11 then 2 else if p = 13 then 2 else 1)) (B := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (87336/48889841 : ℚ) else if p = 13 then (52200/35003969 : ℚ) else (1563840/347980633 : ℚ)))
  · norm_num [w15deltaA47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (87336/48889841 : ℚ); norm_num
    · show (0 : ℚ) < (52200/35003969 : ℚ); norm_num
    · show (0 : ℚ) < (1563840/347980633 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (87336/48889841 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA47_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (52200/35003969 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA47_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (1563840/347980633 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA47_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A47_11 hv1 hv2
    · exact w15LB_A47_13 hv1 hv2
    · exact w15LB_A47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6140520/5915670761 : ℚ) ≤ (87336/48889841 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((87336/48889841 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (6140520/5915670761 : ℚ) ≤ (52200/35003969 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((52200/35003969 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
    · show (6140520/5915670761 : ℚ) ≤ (1563840/347980633 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((1563840/347980633 : ℚ) + (1 - w15deltaA47)); norm_num [w15deltaA47]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w15gapA53_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (362/833833 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 2) (δ := w15deltaA53) (by norm_num) (fun v hv1 hv2 => w15LB_A53_7 hv1 hv2) hv
  have hγ : (362/833833 : ℚ) = w15deltaA53 - 1 / (7 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA53_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (5350/2059057 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 2) (δ := w15deltaA53) (by norm_num) (fun v hv1 hv2 => w15LB_A53_11 hv1 hv2) hv
  have hγ : (5350/2059057 : ℚ) = w15deltaA53 - 1 / (11 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA53_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (8324/2875873 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 2) (δ := w15deltaA53) (by norm_num) (fun v hv1 hv2 => w15LB_A53_13 hv1 hv2) hv
  have hγ : (8324/2875873 : ℚ) = w15deltaA53 - 1 / (13 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA53_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (15472/4917913 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 2) (δ := w15deltaA53) (by norm_num) (fun v hv1 hv2 => w15LB_A53_17 hv1 hv2) hv
  have hγ : (15472/4917913 : ℚ) = w15deltaA53 - 1 / (17 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA53_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (406240/1109831723 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA53) (γnew := (406240/1109831723 : ℚ)) (LB := (fun p => if p = 7 then 2 else 2)) (B := (fun p => if p = 7 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (5350/2059057 : ℚ) else (362/833833 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5350/2059057 : ℚ); norm_num
    · show (0 : ℚ) < (362/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (5350/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA53_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (362/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA53_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A53_7 hv1 hv2
    · exact w15LB_A53_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (406240/1109831723 : ℚ) ≤ (5350/2059057 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((5350/2059057 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (406240/1109831723 : ℚ) ≤ (362/833833 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((362/833833 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 2 := by omega
    rw [h7v,h11v] <;> norm_num [w15deltaA53]
  · exact he
theorem w15gapA53_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (104480/261704443 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA53) (γnew := (104480/261704443 : ℚ)) (LB := (fun p => if p = 7 then 2 else 2)) (B := (fun p => if p = 7 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (8324/2875873 : ℚ) else (362/833833 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (8324/2875873 : ℚ); norm_num
    · show (0 : ℚ) < (362/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (8324/2875873 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA53_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (362/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA53_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A53_7 hv1 hv2
    · exact w15LB_A53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (104480/261704443 : ℚ) ≤ (8324/2875873 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((8324/2875873 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (104480/261704443 : ℚ) ≤ (362/833833 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((362/833833 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h13v : e' 13 = 2 := by omega
    rw [h7v,h13v] <;> norm_num [w15deltaA53]
  · exact he
theorem w15gapA53_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (55712/240977737 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA53) (γnew := (55712/240977737 : ℚ)) (LB := (fun p => if p = 7 then 2 else 2)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (15472/4917913 : ℚ) else (362/833833 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15472/4917913 : ℚ); norm_num
    · show (0 : ℚ) < (362/833833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (15472/4917913 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA53_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (362/833833 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA53_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A53_7 hv1 hv2
    · exact w15LB_A53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (55712/240977737 : ℚ) ≤ (15472/4917913 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((15472/4917913 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (55712/240977737 : ℚ) ≤ (362/833833 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((362/833833 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA53_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (745880/347980633 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA53) (γnew := (745880/347980633 : ℚ)) (LB := (fun p => if p = 11 then 2 else 2)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (8324/2875873 : ℚ) else (5350/2059057 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (8324/2875873 : ℚ); norm_num
    · show (0 : ℚ) < (5350/2059057 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (8324/2875873 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA53_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (5350/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA53_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A53_11 hv1 hv2
    · exact w15LB_A53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (745880/347980633 : ℚ) ≤ (8324/2875873 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((8324/2875873 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (745880/347980633 : ℚ) ≤ (5350/2059057 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((5350/2059057 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA53_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (1425120/595067473 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA53) (γnew := (1425120/595067473 : ℚ)) (LB := (fun p => if p = 11 then 2 else 2)) (B := (fun p => if p = 11 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (15472/4917913 : ℚ) else (5350/2059057 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15472/4917913 : ℚ); norm_num
    · show (0 : ℚ) < (5350/2059057 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (15472/4917913 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA53_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (5350/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA53_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A53_11 hv1 hv2
    · exact w15LB_A53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1425120/595067473 : ℚ) ≤ (15472/4917913 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((15472/4917913 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (1425120/595067473 : ℚ) ≤ (5350/2059057 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((5350/2059057 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA53_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (2236544/831127297 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA53) (γnew := (2236544/831127297 : ℚ)) (LB := (fun p => if p = 13 then 2 else 2)) (B := (fun p => if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (15472/4917913 : ℚ) else (8324/2875873 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15472/4917913 : ℚ); norm_num
    · show (0 : ℚ) < (8324/2875873 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (15472/4917913 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA53_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (8324/2875873 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA53_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A53_13 hv1 hv2
    · exact w15LB_A53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2236544/831127297 : ℚ) ≤ (15472/4917913 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((15472/4917913 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (2236544/831127297 : ℚ) ≤ (8324/2875873 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((8324/2875873 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA53_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (115341760/348328613633 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA53) (γnew := (115341760/348328613633 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 2 else 2)) (B := (fun p => if p = 7 then 2 else if p = 11 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (745880/347980633 : ℚ) else if p = 11 then (104480/261704443 : ℚ) else (406240/1109831723 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (745880/347980633 : ℚ); norm_num
    · show (0 : ℚ) < (104480/261704443 : ℚ); norm_num
    · show (0 : ℚ) < (406240/1109831723 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (745880/347980633 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA53_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (104480/261704443 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA53_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (406240/1109831723 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA53_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A53_7 hv1 hv2
    · exact w15LB_A53_11 hv1 hv2
    · exact w15LB_A53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (115341760/348328613633 : ℚ) ≤ (745880/347980633 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((745880/347980633 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (115341760/348328613633 : ℚ) ≤ (104480/261704443 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((104480/261704443 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (115341760/348328613633 : ℚ) ≤ (406240/1109831723 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((406240/1109831723 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 2 := by omega
    have h13v : e' 13 = 2 := by omega
    rw [h7v,h11v,h13v] <;> norm_num [w15deltaA53]
  · exact he
theorem w15gapA53_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (52313920/320741367947 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA53) (γnew := (52313920/320741367947 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 11 then 2 else 2)) (B := (fun p => if p = 7 then 2 else if p = 11 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (1425120/595067473 : ℚ) else if p = 11 then (55712/240977737 : ℚ) else (406240/1109831723 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1425120/595067473 : ℚ); norm_num
    · show (0 : ℚ) < (55712/240977737 : ℚ); norm_num
    · show (0 : ℚ) < (406240/1109831723 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (1425120/595067473 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA53_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (55712/240977737 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA53_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (406240/1109831723 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA53_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A53_7 hv1 hv2
    · exact w15LB_A53_11 hv1 hv2
    · exact w15LB_A53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (52313920/320741367947 : ℚ) ≤ (1425120/595067473 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((1425120/595067473 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (52313920/320741367947 : ℚ) ≤ (55712/240977737 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((55712/240977737 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (52313920/320741367947 : ℚ) ≤ (406240/1109831723 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((406240/1109831723 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 2 := by omega
    have h17v : e' 17 = 2 := by omega
    rw [h7v,h11v,h17v] <;> norm_num [w15deltaA53]
  · exact he
theorem w15gapA53_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (873280/4448975531 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA53) (γnew := (873280/4448975531 : ℚ)) (LB := (fun p => if p = 7 then 2 else if p = 13 then 2 else 2)) (B := (fun p => if p = 7 then 2 else if p = 13 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (2236544/831127297 : ℚ) else if p = 13 then (55712/240977737 : ℚ) else (104480/261704443 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2236544/831127297 : ℚ); norm_num
    · show (0 : ℚ) < (55712/240977737 : ℚ); norm_num
    · show (0 : ℚ) < (104480/261704443 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (2236544/831127297 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA53_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (55712/240977737 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA53_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (104480/261704443 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA53_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A53_7 hv1 hv2
    · exact w15LB_A53_13 hv1 hv2
    · exact w15LB_A53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (873280/4448975531 : ℚ) ≤ (2236544/831127297 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((2236544/831127297 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (873280/4448975531 : ℚ) ≤ (55712/240977737 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((55712/240977737 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (873280/4448975531 : ℚ) ≤ (104480/261704443 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((104480/261704443 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h13v : e' 13 = 2 := by omega
    have h17v : e' 17 = 2 := by omega
    rw [h7v,h13v,h17v] <;> norm_num [w15deltaA53]
  · exact he
theorem w15gapA53_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (195114560/100566402937 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA53) (γnew := (195114560/100566402937 : ℚ)) (LB := (fun p => if p = 11 then 2 else if p = 13 then 2 else 2)) (B := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (2236544/831127297 : ℚ) else if p = 13 then (1425120/595067473 : ℚ) else (745880/347980633 : ℚ)))
  · norm_num [w15deltaA53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2236544/831127297 : ℚ); norm_num
    · show (0 : ℚ) < (1425120/595067473 : ℚ); norm_num
    · show (0 : ℚ) < (745880/347980633 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (2236544/831127297 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA53_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (1425120/595067473 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA53_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (745880/347980633 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA53_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A53_11 hv1 hv2
    · exact w15LB_A53_13 hv1 hv2
    · exact w15LB_A53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (195114560/100566402937 : ℚ) ≤ (2236544/831127297 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((2236544/831127297 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (195114560/100566402937 : ℚ) ≤ (1425120/595067473 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((1425120/595067473 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
    · show (195114560/100566402937 : ℚ) ≤ (745880/347980633 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((745880/347980633 : ℚ) + (1 - w15deltaA53)); norm_num [w15deltaA53]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w15gapA59_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6144/5836831 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 3) (δ := w15deltaA59) (by norm_num) (fun v hv1 hv2 => w15LB_A59_7 hv1 hv2) hv
  have hγ : (6144/5836831 : ℚ) = w15deltaA59 - 1 / (7 : ℚ) ^ (3 + 1) := by norm_num [w15deltaA59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA59_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (1478/2059057 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 2) (δ := w15deltaA59) (by norm_num) (fun v hv1 hv2 => w15LB_A59_11 hv1 hv2) hv
  have hγ : (1478/2059057 : ℚ) = w15deltaA59 - 1 / (11 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA59_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (2916/2875873 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 2) (δ := w15deltaA59) (by norm_num) (fun v hv1 hv2 => w15LB_A59_13 hv1 hv2) hv
  have hγ : (2916/2875873 : ℚ) = w15deltaA59 - 1 / (13 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA59_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6224/4917913 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 2) (δ := w15deltaA59) (by norm_num) (fun v hv1 hv2 => w15LB_A59_17 hv1 hv2) hv
  have hγ : (6224/4917913 : ℚ) = w15deltaA59 - 1 / (17 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA59_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (30432/100893793 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA59) (γnew := (30432/100893793 : ℚ)) (LB := (fun p => if p = 7 then 3 else 2)) (B := (fun p => if p = 7 then 3 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (1478/2059057 : ℚ) else (6144/5836831 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1478/2059057 : ℚ); norm_num
    · show (0 : ℚ) < (6144/5836831 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (1478/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA59_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6144/5836831 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA59_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A59_7 hv1 hv2
    · exact w15LB_A59_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (30432/100893793 : ℚ) ≤ (1478/2059057 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((1478/2059057 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (30432/100893793 : ℚ) ≤ (6144/5836831 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((6144/5836831 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 3 := by omega
    have h11v : e' 11 = 2 := by omega
    rw [h7v,h11v] <;> norm_num [w15deltaA59]
  · exact he
theorem w15gapA59_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (589536/986424439 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA59) (γnew := (589536/986424439 : ℚ)) (LB := (fun p => if p = 7 then 3 else 2)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (2916/2875873 : ℚ) else (6144/5836831 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2916/2875873 : ℚ); norm_num
    · show (0 : ℚ) < (6144/5836831 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (2916/2875873 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA59_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6144/5836831 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA59_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A59_7 hv1 hv2
    · exact w15LB_A59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (589536/986424439 : ℚ) ≤ (2916/2875873 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((2916/2875873 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (589536/986424439 : ℚ) ≤ (6144/5836831 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((6144/5836831 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he
theorem w15gapA59_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (1432416/1686844159 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA59) (γnew := (1432416/1686844159 : ℚ)) (LB := (fun p => if p = 7 then 3 else 2)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (6224/4917913 : ℚ) else (6144/5836831 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6224/4917913 : ℚ); norm_num
    · show (0 : ℚ) < (6144/5836831 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6224/4917913 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA59_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6144/5836831 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA59_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A59_7 hv1 hv2
    · exact w15LB_A59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1432416/1686844159 : ℚ) ≤ (6224/4917913 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((6224/4917913 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (1432416/1686844159 : ℚ) ≤ (6144/5836831 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((6144/5836831 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA59_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (91512/347980633 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA59) (γnew := (91512/347980633 : ℚ)) (LB := (fun p => if p = 11 then 2 else 2)) (B := (fun p => if p = 11 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (2916/2875873 : ℚ) else (1478/2059057 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2916/2875873 : ℚ); norm_num
    · show (0 : ℚ) < (1478/2059057 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (2916/2875873 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA59_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (1478/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA59_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A59_11 hv1 hv2
    · exact w15LB_A59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (91512/347980633 : ℚ) ≤ (2916/2875873 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((2916/2875873 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (91512/347980633 : ℚ) ≤ (1478/2059057 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((1478/2059057 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 2 := by omega
    have h13v : e' 13 = 2 := by omega
    rw [h11v,h13v] <;> norm_num [w15deltaA59]
  · exact he
theorem w15gapA59_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (306112/595067473 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA59) (γnew := (306112/595067473 : ℚ)) (LB := (fun p => if p = 11 then 2 else 2)) (B := (fun p => if p = 11 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (6224/4917913 : ℚ) else (1478/2059057 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6224/4917913 : ℚ); norm_num
    · show (0 : ℚ) < (1478/2059057 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6224/4917913 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA59_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (1478/2059057 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA59_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A59_11 hv1 hv2
    · exact w15LB_A59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (306112/595067473 : ℚ) ≤ (6224/4917913 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((6224/4917913 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (306112/595067473 : ℚ) ≤ (1478/2059057 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((1478/2059057 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA59_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (673632/831127297 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA59) (γnew := (673632/831127297 : ℚ)) (LB := (fun p => if p = 13 then 2 else 2)) (B := (fun p => if p = 13 then 1 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (6224/4917913 : ℚ) else (2916/2875873 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6224/4917913 : ℚ); norm_num
    · show (0 : ℚ) < (2916/2875873 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6224/4917913 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA59_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (2916/2875873 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA59_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A59_13 hv1 hv2
    · exact w15LB_A59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (673632/831127297 : ℚ) ≤ (6224/4917913 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((6224/4917913 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (673632/831127297 : ℚ) ≤ (2916/2875873 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((2916/2875873 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA59_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (24295536/119357357119 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA59) (γnew := (24295536/119357357119 : ℚ)) (LB := (fun p => if p = 7 then 3 else if p = 11 then 2 else 2)) (B := (fun p => if p = 7 then 3 else if p = 11 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (91512/347980633 : ℚ) else if p = 11 then (589536/986424439 : ℚ) else (30432/100893793 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (91512/347980633 : ℚ); norm_num
    · show (0 : ℚ) < (589536/986424439 : ℚ); norm_num
    · show (0 : ℚ) < (30432/100893793 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (91512/347980633 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA59_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (589536/986424439 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA59_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (30432/100893793 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA59_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A59_7 hv1 hv2
    · exact w15LB_A59_11 hv1 hv2
    · exact w15LB_A59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (24295536/119357357119 : ℚ) ≤ (91512/347980633 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((91512/347980633 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (24295536/119357357119 : ℚ) ≤ (589536/986424439 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((589536/986424439 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (24295536/119357357119 : ℚ) ≤ (30432/100893793 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((30432/100893793 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 3 := by omega
    have h11v : e' 11 = 2 := by omega
    have h13v : e' 13 = 2 := by omega
    rw [h7v,h11v,h13v] <;> norm_num [w15deltaA59]
  · exact he
theorem w15gapA59_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (2866848/29158306177 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA59) (γnew := (2866848/29158306177 : ℚ)) (LB := (fun p => if p = 7 then 3 else if p = 11 then 2 else 2)) (B := (fun p => if p = 7 then 3 else if p = 11 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (306112/595067473 : ℚ) else if p = 11 then (1432416/1686844159 : ℚ) else (30432/100893793 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (306112/595067473 : ℚ); norm_num
    · show (0 : ℚ) < (1432416/1686844159 : ℚ); norm_num
    · show (0 : ℚ) < (30432/100893793 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (306112/595067473 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA59_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (1432416/1686844159 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA59_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (30432/100893793 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA59_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A59_7 hv1 hv2
    · exact w15LB_A59_11 hv1 hv2
    · exact w15LB_A59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2866848/29158306177 : ℚ) ≤ (306112/595067473 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((306112/595067473 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (2866848/29158306177 : ℚ) ≤ (1432416/1686844159 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((1432416/1686844159 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (2866848/29158306177 : ℚ) ≤ (30432/100893793 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((30432/100893793 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 3 := by omega
    have h11v : e' 11 = 2 := by omega
    have h17v : e' 17 = 2 := by omega
    rw [h7v,h11v,h17v] <;> norm_num [w15deltaA59]
  · exact he
theorem w15gapA59_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (112401504/285076662871 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA59) (γnew := (112401504/285076662871 : ℚ)) (LB := (fun p => if p = 7 then 3 else if p = 13 then 2 else 2)) (B := (fun p => if p = 7 then 3 else if p = 13 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (673632/831127297 : ℚ) else if p = 13 then (1432416/1686844159 : ℚ) else (589536/986424439 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (673632/831127297 : ℚ); norm_num
    · show (0 : ℚ) < (1432416/1686844159 : ℚ); norm_num
    · show (0 : ℚ) < (589536/986424439 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (673632/831127297 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA59_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (1432416/1686844159 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA59_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (589536/986424439 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA59_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A59_7 hv1 hv2
    · exact w15LB_A59_13 hv1 hv2
    · exact w15LB_A59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (112401504/285076662871 : ℚ) ≤ (673632/831127297 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((673632/831127297 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (112401504/285076662871 : ℚ) ≤ (1432416/1686844159 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((1432416/1686844159 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (112401504/285076662871 : ℚ) ≤ (589536/986424439 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((589536/986424439 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA59_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6002208/100566402937 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA59) (γnew := (6002208/100566402937 : ℚ)) (LB := (fun p => if p = 11 then 2 else if p = 13 then 2 else 2)) (B := (fun p => if p = 11 then 2 else if p = 13 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (673632/831127297 : ℚ) else if p = 13 then (306112/595067473 : ℚ) else (91512/347980633 : ℚ)))
  · norm_num [w15deltaA59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (673632/831127297 : ℚ); norm_num
    · show (0 : ℚ) < (306112/595067473 : ℚ); norm_num
    · show (0 : ℚ) < (91512/347980633 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (673632/831127297 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA59_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (306112/595067473 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA59_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (91512/347980633 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA59_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A59_11 hv1 hv2
    · exact w15LB_A59_13 hv1 hv2
    · exact w15LB_A59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6002208/100566402937 : ℚ) ≤ (673632/831127297 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((673632/831127297 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (6002208/100566402937 : ℚ) ≤ (306112/595067473 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((306112/595067473 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
    · show (6002208/100566402937 : ℚ) ≤ (91512/347980633 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((91512/347980633 : ℚ) + (1 - w15deltaA59)); norm_num [w15deltaA59]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 2 := by omega
    have h13v : e' 13 = 2 := by omega
    have h17v : e' 17 = 2 := by omega
    rw [h11v,h13v,h17v] <;> norm_num [w15deltaA59]
  · exact he

theorem w15gapA61_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (91680/180941761 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 3) (δ := w15deltaA61) (by norm_num) (fun v hv1 hv2 => w15LB_A61_7 hv1 hv2) hv
  have hγ : (91680/180941761 : ℚ) = w15deltaA61 - 1 / (7 : ℚ) ^ (3 + 1) := by norm_num [w15deltaA61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA61_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (10970/63830767 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 2) (δ := w15deltaA61) (by norm_num) (fun v hv1 hv2 => w15LB_A61_11 hv1 hv2) hv
  have hγ : (10970/63830767 : ℚ) = w15deltaA61 - 1 / (11 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA61_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (41724/89152063 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 2) (δ := w15deltaA61) (by norm_num) (fun v hv1 hv2 => w15LB_A61_13 hv1 hv2) hv
  have hγ : (41724/89152063 : ℚ) = w15deltaA61 - 1 / (13 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA61_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (109712/152455303 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 2) (δ := w15deltaA61) (by norm_num) (fun v hv1 hv2 => w15LB_A61_17 hv1 hv2) hv
  have hγ : (109712/152455303 : ℚ) = w15deltaA61 - 1 / (17 : ℚ) ^ (2 + 1) := by norm_num [w15deltaA61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapA61_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (2461020/21893953081 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w15deltaA61) (γnew := (2461020/21893953081 : ℚ)) (LB := (fun p => if p = 7 then 3 else 2)) (B := (fun p => if p = 7 then 3 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (10970/63830767 : ℚ) else (91680/180941761 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10970/63830767 : ℚ); norm_num
    · show (0 : ℚ) < (91680/180941761 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (10970/63830767 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA61_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (91680/180941761 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA61_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A61_7 hv1 hv2
    · exact w15LB_A61_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2461020/21893953081 : ℚ) ≤ (10970/63830767 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((10970/63830767 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (2461020/21893953081 : ℚ) ≤ (91680/180941761 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((91680/180941761 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 3 := by omega
    have h11v : e' 11 = 2 := by omega
    rw [h7v,h11v] <;> norm_num [w15deltaA61]
  · exact he
theorem w15gapA61_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (1581120/30579157609 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w15deltaA61) (γnew := (1581120/30579157609 : ℚ)) (LB := (fun p => if p = 7 then 3 else 2)) (B := (fun p => if p = 7 then 3 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (41724/89152063 : ℚ) else (91680/180941761 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (41724/89152063 : ℚ); norm_num
    · show (0 : ℚ) < (91680/180941761 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (41724/89152063 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA61_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (91680/180941761 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA61_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A61_7 hv1 hv2
    · exact w15LB_A61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1581120/30579157609 : ℚ) ≤ (41724/89152063 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((41724/89152063 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (1581120/30579157609 : ℚ) ≤ (91680/180941761 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((91680/180941761 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 3 := by omega
    have h13v : e' 13 = 2 := by omega
    rw [h7v,h13v] <;> norm_num [w15deltaA61]
  · exact he
theorem w15gapA61_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (15856320/52292168929 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w15deltaA61) (γnew := (15856320/52292168929 : ℚ)) (LB := (fun p => if p = 7 then 3 else 2)) (B := (fun p => if p = 7 then 3 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (109712/152455303 : ℚ) else (91680/180941761 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (109712/152455303 : ℚ); norm_num
    · show (0 : ℚ) < (91680/180941761 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (109712/152455303 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA61_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (91680/180941761 : ℚ) ≤ w15Pi {7} e'
      exact w15gapA61_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A61_7 hv1 hv2
    · exact w15LB_A61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (15856320/52292168929 : ℚ) ≤ (109712/152455303 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((109712/152455303 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (15856320/52292168929 : ℚ) ≤ (91680/180941761 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((91680/180941761 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA61_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (19194720/140236195099 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w15deltaA61) (γnew := (19194720/140236195099 : ℚ)) (LB := (fun p => if p = 11 then 2 else 2)) (B := (fun p => if p = 11 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (41724/89152063 : ℚ) else (10970/63830767 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (41724/89152063 : ℚ); norm_num
    · show (0 : ℚ) < (10970/63830767 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (41724/89152063 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA61_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (10970/63830767 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA61_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A61_11 hv1 hv2
    · exact w15LB_A61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (19194720/140236195099 : ℚ) ≤ (41724/89152063 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((41724/89152063 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (19194720/140236195099 : ℚ) ≤ (10970/63830767 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((10970/63830767 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 2 := by omega
    have h13v : e' 13 = 2 := by omega
    rw [h11v,h13v] <;> norm_num [w15deltaA61]
  · exact he
theorem w15gapA61_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (50143680/313600558271 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaA61) (γnew := (50143680/313600558271 : ℚ)) (LB := (fun p => if p = 11 then 2 else 2)) (B := (fun p => if p = 11 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (109712/152455303 : ℚ) else (10970/63830767 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (109712/152455303 : ℚ); norm_num
    · show (0 : ℚ) < (10970/63830767 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (109712/152455303 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA61_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (10970/63830767 : ℚ) ≤ w15Pi {11} e'
      exact w15gapA61_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A61_11 hv1 hv2
    · exact w15LB_A61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (50143680/313600558271 : ℚ) ≤ (109712/152455303 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((109712/152455303 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (50143680/313600558271 : ℚ) ≤ (10970/63830767 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((10970/63830767 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 2 := by omega
    have h17v : e' 17 = 2 := by omega
    rw [h11v,h17v] <;> norm_num [w15deltaA61]
  · exact he
theorem w15gapA61_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (6816384/25764946207 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w15deltaA61) (γnew := (6816384/25764946207 : ℚ)) (LB := (fun p => if p = 13 then 2 else 2)) (B := (fun p => if p = 13 then 2 else 1)) (vmin := w15vminA) (γsub := (fun p => if p = 13 then (109712/152455303 : ℚ) else (41724/89152063 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (109712/152455303 : ℚ); norm_num
    · show (0 : ℚ) < (41724/89152063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (109712/152455303 : ℚ) ≤ w15Pi {17} e'
      exact w15gapA61_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (41724/89152063 : ℚ) ≤ w15Pi {13} e'
      exact w15gapA61_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_A61_13 hv1 hv2
    · exact w15LB_A61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (6816384/25764946207 : ℚ) ≤ (109712/152455303 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((109712/152455303 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (6816384/25764946207 : ℚ) ≤ (41724/89152063 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((41724/89152063 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapA61_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (20371677120/447709446553369 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w15deltaA61) (γnew := (20371677120/447709446553369 : ℚ)) (LB := (fun p => if p = 7 then 3 else if p = 11 then 2 else 2)) (B := (fun p => if p = 7 then 3 else if p = 11 then 3 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (19194720/140236195099 : ℚ) else if p = 11 then (1581120/30579157609 : ℚ) else (2461020/21893953081 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (19194720/140236195099 : ℚ); norm_num
    · show (0 : ℚ) < (1581120/30579157609 : ℚ); norm_num
    · show (0 : ℚ) < (2461020/21893953081 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (19194720/140236195099 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA61_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (1581120/30579157609 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA61_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (2461020/21893953081 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA61_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A61_7 hv1 hv2
    · exact w15LB_A61_11 hv1 hv2
    · exact w15LB_A61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (20371677120/447709446553369 : ℚ) ≤ (19194720/140236195099 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((19194720/140236195099 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (20371677120/447709446553369 : ℚ) ≤ (1581120/30579157609 : ℚ) - (1 / (11 : ℚ) ^ (3 + 2)) * ((1581120/30579157609 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (20371677120/447709446553369 : ℚ) ≤ (2461020/21893953081 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((2461020/21893953081 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (3 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 3 := by omega
    have hc11 : e' 11 = 2 ∨ e' 11 = 3 := by omega
    have h13v : e' 13 = 2 := by omega
    rcases hc11 with h11v|h11v <;> rw [h7v,h11v,h13v] <;> norm_num [w15deltaA61]
  · exact he
theorem w15gapA61_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (10804155840/107564991486953 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w15deltaA61) (γnew := (10804155840/107564991486953 : ℚ)) (LB := (fun p => if p = 7 then 3 else if p = 11 then 2 else 2)) (B := (fun p => if p = 7 then 3 else if p = 11 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (50143680/313600558271 : ℚ) else if p = 11 then (15856320/52292168929 : ℚ) else (2461020/21893953081 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (50143680/313600558271 : ℚ); norm_num
    · show (0 : ℚ) < (15856320/52292168929 : ℚ); norm_num
    · show (0 : ℚ) < (2461020/21893953081 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (50143680/313600558271 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA61_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (15856320/52292168929 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA61_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (2461020/21893953081 : ℚ) ≤ w15Pi {7,11} e'
      exact w15gapA61_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A61_7 hv1 hv2
    · exact w15LB_A61_11 hv1 hv2
    · exact w15LB_A61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (10804155840/107564991486953 : ℚ) ≤ (50143680/313600558271 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((50143680/313600558271 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (10804155840/107564991486953 : ℚ) ≤ (15856320/52292168929 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((15856320/52292168929 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (10804155840/107564991486953 : ℚ) ≤ (2461020/21893953081 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((2461020/21893953081 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 3 := by omega
    have h11v : e' 11 = 2 := by omega
    have h17v : e' 17 = 2 := by omega
    rw [h7v,h11v,h17v] <;> norm_num [w15deltaA61]
  · exact he
theorem w15gapA61_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (5970836160/150235401333017 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w15deltaA61) (γnew := (5970836160/150235401333017 : ℚ)) (LB := (fun p => if p = 7 then 3 else if p = 13 then 2 else 2)) (B := (fun p => if p = 7 then 3 else if p = 13 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 7 then (6816384/25764946207 : ℚ) else if p = 13 then (15856320/52292168929 : ℚ) else (1581120/30579157609 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6816384/25764946207 : ℚ); norm_num
    · show (0 : ℚ) < (15856320/52292168929 : ℚ); norm_num
    · show (0 : ℚ) < (1581120/30579157609 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (6816384/25764946207 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA61_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (15856320/52292168929 : ℚ) ≤ w15Pi {7,17} e'
      exact w15gapA61_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (1581120/30579157609 : ℚ) ≤ w15Pi {7,13} e'
      exact w15gapA61_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A61_7 hv1 hv2
    · exact w15LB_A61_13 hv1 hv2
    · exact w15LB_A61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5970836160/150235401333017 : ℚ) ≤ (6816384/25764946207 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((6816384/25764946207 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (5970836160/150235401333017 : ℚ) ≤ (15856320/52292168929 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((15856320/52292168929 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (5970836160/150235401333017 : ℚ) ≤ (1581120/30579157609 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((1581120/30579157609 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h7L : (3 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 3 := by omega
    have h13v : e' 13 = 2 := by omega
    have h17v : e' 17 = 2 := by omega
    rw [h7v,h13v,h17v] <;> norm_num [w15deltaA61]
  · exact he
theorem w15gapA61_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), w15vminA p ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (5062409280/40528260383611 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w15deltaA61) (γnew := (5062409280/40528260383611 : ℚ)) (LB := (fun p => if p = 11 then 2 else if p = 13 then 2 else 2)) (B := (fun p => if p = 11 then 2 else if p = 13 then 2 else 2)) (vmin := w15vminA) (γsub := (fun p => if p = 11 then (6816384/25764946207 : ℚ) else if p = 13 then (50143680/313600558271 : ℚ) else (19194720/140236195099 : ℚ)))
  · norm_num [w15deltaA61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6816384/25764946207 : ℚ); norm_num
    · show (0 : ℚ) < (50143680/313600558271 : ℚ); norm_num
    · show (0 : ℚ) < (19194720/140236195099 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (6816384/25764946207 : ℚ) ≤ w15Pi {13,17} e'
      exact w15gapA61_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (50143680/313600558271 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapA61_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (19194720/140236195099 : ℚ) ≤ w15Pi {11,13} e'
      exact w15gapA61_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_A61_11 hv1 hv2
    · exact w15LB_A61_13 hv1 hv2
    · exact w15LB_A61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5062409280/40528260383611 : ℚ) ≤ (6816384/25764946207 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((6816384/25764946207 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (5062409280/40528260383611 : ℚ) ≤ (50143680/313600558271 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((50143680/313600558271 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
    · show (5062409280/40528260383611 : ℚ) ≤ (19194720/140236195099 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((19194720/140236195099 : ℚ) + (1 - w15deltaA61)); norm_num [w15deltaA61]
  · intro e' he'
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h13L : (2 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h11v : e' 11 = 2 := by omega
    have h13v : e' 13 = 2 := by omega
    have h17v : e' 17 = 2 := by omega
    rw [h11v,h13v,h17v] <;> norm_num [w15deltaA61]
  · exact he

theorem w15gapB5_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (75920/601749 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 3) (LB := 3) (δ := w15deltaB5) (by norm_num) (fun v hv1 hv2 => w15LB_B5_3 hv1 hv2) hv
  have hγ : (75920/601749 : ℚ) = w15deltaB5 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w15deltaB5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (117080/898909 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaB5) (by norm_num) (fun v hv1 hv2 => w15LB_B5_11 hv1 hv2) hv
  have hγ : (117080/898909 : ℚ) = w15deltaB5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (17056/126293 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaB5) (by norm_num) (fun v hv1 hv2 => w15LB_B5_17 hv1 hv2) hv
  have hγ : (17056/126293 : ℚ) = w15deltaB5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB5_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {19} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (19160/141151 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 1) (δ := w15deltaB5) (by norm_num) (fun v hv1 hv2 => w15LB_B5_19 hv1 hv2) hv
  have hγ : (19160/141151 : ℚ) = w15deltaB5 - 1 / (19 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB5_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (23344/170867 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 1) (δ := w15deltaB5) (by norm_num) (fun v hv1 hv2 => w15LB_B5_23 hv1 hv2) hv
  have hγ : (23344/170867 : ℚ) = w15deltaB5 - 1 / (23 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB5_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (2864000/24270543 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w15deltaB5) (γnew := (2864000/24270543 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (117080/898909 : ℚ) else (75920/601749 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (117080/898909 : ℚ); norm_num
    · show (0 : ℚ) < (75920/601749 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (117080/898909 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB5_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (75920/601749 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB5_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2864000/24270543 : ℚ) ≤ (117080/898909 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((117080/898909 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (2864000/24270543 : ℚ) ≤ (75920/601749 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((75920/601749 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (139520/1136637 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w15deltaB5) (γnew := (139520/1136637 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (17056/126293 : ℚ) else (75920/601749 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (17056/126293 : ℚ); norm_num
    · show (0 : ℚ) < (75920/601749 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (17056/126293 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB5_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (75920/601749 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB5_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (139520/1136637 : ℚ) ≤ (17056/126293 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((17056/126293 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (139520/1136637 : ℚ) ≤ (75920/601749 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((75920/601749 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,19} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (156800/1270359 : ℚ) ≤ w15Pi {3,19} e := by
  apply w15_gap_step (S := {3,19}) (δ := w15deltaB5) (γnew := (156800/1270359 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (19160/141151 : ℚ) else (75920/601749 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (19160/141151 : ℚ); norm_num
    · show (0 : ℚ) < (75920/601749 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,19} : Finset ℕ).erase 3 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (19160/141151 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB5_19 he'
    · have hS : ({3,19} : Finset ℕ).erase 19 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (75920/601749 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB5_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (156800/1270359 : ℚ) ≤ (19160/141151 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((19160/141151 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (156800/1270359 : ℚ) ≤ (75920/601749 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((75920/601749 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (573440/4613409 : ℚ) ≤ w15Pi {3,23} e := by
  apply w15_gap_step (S := {3,23}) (δ := w15deltaB5) (γnew := (573440/4613409 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (23344/170867 : ℚ) else (75920/601749 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23344/170867 : ℚ); norm_num
    · show (0 : ℚ) < (75920/601749 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,23} : Finset ℕ).erase 3 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (23344/170867 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB5_23 he'
    · have hS : ({3,23} : Finset ℕ).erase 23 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (75920/601749 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB5_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (573440/4613409 : ℚ) ≤ (23344/170867 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((23344/170867 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (573440/4613409 : ℚ) ≤ (75920/601749 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((75920/601749 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1937920/15281453 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaB5) (γnew := (1937920/15281453 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (17056/126293 : ℚ) else (117080/898909 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (17056/126293 : ℚ); norm_num
    · show (0 : ℚ) < (117080/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (17056/126293 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB5_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (117080/898909 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1937920/15281453 : ℚ) ≤ (17056/126293 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((17056/126293 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (1937920/15281453 : ℚ) ≤ (117080/898909 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((117080/898909 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB5_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,19} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (2177600/17079271 : ℚ) ≤ w15Pi {11,19} e := by
  apply w15_gap_step (S := {11,19}) (δ := w15deltaB5) (γnew := (2177600/17079271 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (19160/141151 : ℚ) else (117080/898909 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (19160/141151 : ℚ); norm_num
    · show (0 : ℚ) < (117080/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,19} : Finset ℕ).erase 11 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (19160/141151 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB5_19 he'
    · have hS : ({11,19} : Finset ℕ).erase 19 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (117080/898909 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2177600/17079271 : ℚ) ≤ (19160/141151 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((19160/141151 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (2177600/17079271 : ℚ) ≤ (117080/898909 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((117080/898909 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB5_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (241280/1879537 : ℚ) ≤ w15Pi {11,23} e := by
  apply w15_gap_step (S := {11,23}) (δ := w15deltaB5) (γnew := (241280/1879537 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (23344/170867 : ℚ) else (117080/898909 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23344/170867 : ℚ); norm_num
    · show (0 : ℚ) < (117080/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,23} : Finset ℕ).erase 11 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (23344/170867 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB5_23 he'
    · have hS : ({11,23} : Finset ℕ).erase 23 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (117080/898909 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (241280/1879537 : ℚ) ≤ (23344/170867 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((23344/170867 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (241280/1879537 : ℚ) ≤ (117080/898909 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((117080/898909 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,19} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (317440/2399567 : ℚ) ≤ w15Pi {17,19} e := by
  apply w15_gap_step (S := {17,19}) (δ := w15deltaB5) (γnew := (317440/2399567 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (19160/141151 : ℚ) else (17056/126293 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (19160/141151 : ℚ); norm_num
    · show (0 : ℚ) < (17056/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,19} : Finset ℕ).erase 17 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (19160/141151 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB5_19 he'
    · have hS : ({17,19} : Finset ℕ).erase 19 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (17056/126293 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB5_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (317440/2399567 : ℚ) ≤ (19160/141151 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((19160/141151 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (317440/2399567 : ℚ) ≤ (17056/126293 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((17056/126293 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB5_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (386816/2904739 : ℚ) ≤ w15Pi {17,23} e := by
  apply w15_gap_step (S := {17,23}) (δ := w15deltaB5) (γnew := (386816/2904739 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (23344/170867 : ℚ) else (17056/126293 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23344/170867 : ℚ); norm_num
    · show (0 : ℚ) < (17056/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,23} : Finset ℕ).erase 17 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (23344/170867 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB5_23 he'
    · have hS : ({17,23} : Finset ℕ).erase 23 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (17056/126293 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB5_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (386816/2904739 : ℚ) ≤ (23344/170867 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((23344/170867 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (386816/2904739 : ℚ) ≤ (17056/126293 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((17056/126293 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {19,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (434560/3246473 : ℚ) ≤ w15Pi {19,23} e := by
  apply w15_gap_step (S := {19,23}) (δ := w15deltaB5) (γnew := (434560/3246473 : ℚ)) (LB := (fun p => if p = 19 then 1 else 1)) (B := (fun p => if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 19 then (23344/170867 : ℚ) else (19160/141151 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23344/170867 : ℚ); norm_num
    · show (0 : ℚ) < (19160/141151 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({19,23} : Finset ℕ).erase 19 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (23344/170867 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB5_23 he'
    · have hS : ({19,23} : Finset ℕ).erase 23 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (19160/141151 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB5_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B5_19 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (434560/3246473 : ℚ) ≤ (23344/170867 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((23344/170867 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (434560/3246473 : ℚ) ≤ (19160/141151 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((19160/141151 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (5254400/45844359 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w15deltaB5) (γnew := (5254400/45844359 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (1937920/15281453 : ℚ) else if p = 11 then (139520/1136637 : ℚ) else (2864000/24270543 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1937920/15281453 : ℚ); norm_num
    · show (0 : ℚ) < (139520/1136637 : ℚ); norm_num
    · show (0 : ℚ) < (2864000/24270543 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1937920/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB5_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (139520/1136637 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB5_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (2864000/24270543 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB5_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5254400/45844359 : ℚ) ≤ (1937920/15281453 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1937920/15281453 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (5254400/45844359 : ℚ) ≤ (139520/1136637 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((139520/1136637 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (5254400/45844359 : ℚ) ≤ (2864000/24270543 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2864000/24270543 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,19} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (5907200/51237813 : ℚ) ≤ w15Pi {3,11,19} e := by
  apply w15_gap_step (S := {3,11,19}) (δ := w15deltaB5) (γnew := (5907200/51237813 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (2177600/17079271 : ℚ) else if p = 11 then (156800/1270359 : ℚ) else (2864000/24270543 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2177600/17079271 : ℚ); norm_num
    · show (0 : ℚ) < (156800/1270359 : ℚ); norm_num
    · show (0 : ℚ) < (2864000/24270543 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,19} : Finset ℕ).erase 3 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (2177600/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB5_11_19 he'
    · have hS : ({3,11,19} : Finset ℕ).erase 11 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (156800/1270359 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB5_3_19 he'
    · have hS : ({3,11,19} : Finset ℕ).erase 19 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (2864000/24270543 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB5_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5907200/51237813 : ℚ) ≤ (2177600/17079271 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2177600/17079271 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (5907200/51237813 : ℚ) ≤ (156800/1270359 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((156800/1270359 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (5907200/51237813 : ℚ) ≤ (2864000/24270543 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((2864000/24270543 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1964800/16915833 : ℚ) ≤ w15Pi {3,11,23} e := by
  apply w15_gap_step (S := {3,11,23}) (δ := w15deltaB5) (γnew := (1964800/16915833 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (241280/1879537 : ℚ) else if p = 11 then (573440/4613409 : ℚ) else (2864000/24270543 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (241280/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (573440/4613409 : ℚ); norm_num
    · show (0 : ℚ) < (2864000/24270543 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,23} : Finset ℕ).erase 3 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (241280/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB5_11_23 he'
    · have hS : ({3,11,23} : Finset ℕ).erase 11 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (573440/4613409 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB5_3_23 he'
    · have hS : ({3,11,23} : Finset ℕ).erase 23 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (2864000/24270543 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB5_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1964800/16915833 : ℚ) ≤ (241280/1879537 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((241280/1879537 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (1964800/16915833 : ℚ) ≤ (573440/4613409 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((573440/4613409 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (1964800/16915833 : ℚ) ≤ (2864000/24270543 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((2864000/24270543 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,19} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (288000/2399567 : ℚ) ≤ w15Pi {3,17,19} e := by
  apply w15_gap_step (S := {3,17,19}) (δ := w15deltaB5) (γnew := (288000/2399567 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (317440/2399567 : ℚ) else if p = 17 then (156800/1270359 : ℚ) else (139520/1136637 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (317440/2399567 : ℚ); norm_num
    · show (0 : ℚ) < (156800/1270359 : ℚ); norm_num
    · show (0 : ℚ) < (139520/1136637 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,17,19} : Finset ℕ).erase 3 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (317440/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB5_17_19 he'
    · have hS : ({3,17,19} : Finset ℕ).erase 17 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (156800/1270359 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB5_3_19 he'
    · have hS : ({3,17,19} : Finset ℕ).erase 19 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (139520/1136637 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB5_3_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (288000/2399567 : ℚ) ≤ (317440/2399567 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((317440/2399567 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (288000/2399567 : ℚ) ≤ (156800/1270359 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((156800/1270359 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (288000/2399567 : ℚ) ≤ (139520/1136637 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((139520/1136637 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1053440/8714217 : ℚ) ≤ w15Pi {3,17,23} e := by
  apply w15_gap_step (S := {3,17,23}) (δ := w15deltaB5) (γnew := (1053440/8714217 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (386816/2904739 : ℚ) else if p = 17 then (573440/4613409 : ℚ) else (139520/1136637 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (386816/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (573440/4613409 : ℚ); norm_num
    · show (0 : ℚ) < (139520/1136637 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,17,23} : Finset ℕ).erase 3 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (386816/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB5_17_23 he'
    · have hS : ({3,17,23} : Finset ℕ).erase 17 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (573440/4613409 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB5_3_23 he'
    · have hS : ({3,17,23} : Finset ℕ).erase 23 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (139520/1136637 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB5_3_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1053440/8714217 : ℚ) ≤ (386816/2904739 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((386816/2904739 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (1053440/8714217 : ℚ) ≤ (573440/4613409 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((573440/4613409 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (1053440/8714217 : ℚ) ≤ (139520/1136637 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((139520/1136637 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,19,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1184000/9739419 : ℚ) ≤ w15Pi {3,19,23} e := by
  apply w15_gap_step (S := {3,19,23}) (δ := w15deltaB5) (γnew := (1184000/9739419 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 19 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (434560/3246473 : ℚ) else if p = 19 then (573440/4613409 : ℚ) else (156800/1270359 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (434560/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (573440/4613409 : ℚ); norm_num
    · show (0 : ℚ) < (156800/1270359 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,19,23} : Finset ℕ).erase 3 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (434560/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB5_19_23 he'
    · have hS : ({3,19,23} : Finset ℕ).erase 19 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (573440/4613409 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB5_3_23 he'
    · have hS : ({3,19,23} : Finset ℕ).erase 23 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (156800/1270359 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB5_3_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1184000/9739419 : ℚ) ≤ (434560/3246473 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((434560/3246473 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (1184000/9739419 : ℚ) ≤ (573440/4613409 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((573440/4613409 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (1184000/9739419 : ℚ) ≤ (156800/1270359 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((156800/1270359 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,19} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (36025600/290347607 : ℚ) ≤ w15Pi {11,17,19} e := by
  apply w15_gap_step (S := {11,17,19}) (δ := w15deltaB5) (γnew := (36025600/290347607 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (317440/2399567 : ℚ) else if p = 17 then (2177600/17079271 : ℚ) else (1937920/15281453 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (317440/2399567 : ℚ); norm_num
    · show (0 : ℚ) < (2177600/17079271 : ℚ); norm_num
    · show (0 : ℚ) < (1937920/15281453 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,19} : Finset ℕ).erase 11 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (317440/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB5_17_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 17 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (2177600/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB5_11_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 19 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1937920/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB5_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (36025600/290347607 : ℚ) ≤ (317440/2399567 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((317440/2399567 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (36025600/290347607 : ℚ) ≤ (2177600/17079271 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2177600/17079271 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (36025600/290347607 : ℚ) ≤ (1937920/15281453 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1937920/15281453 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB5_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (3992320/31952129 : ℚ) ≤ w15Pi {11,17,23} e := by
  apply w15_gap_step (S := {11,17,23}) (δ := w15deltaB5) (γnew := (3992320/31952129 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (386816/2904739 : ℚ) else if p = 17 then (241280/1879537 : ℚ) else (1937920/15281453 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (386816/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (241280/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (1937920/15281453 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,23} : Finset ℕ).erase 11 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (386816/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB5_17_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 17 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (241280/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB5_11_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 23 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1937920/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB5_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3992320/31952129 : ℚ) ≤ (386816/2904739 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((386816/2904739 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (3992320/31952129 : ℚ) ≤ (241280/1879537 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((241280/1879537 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (3992320/31952129 : ℚ) ≤ (1937920/15281453 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((1937920/15281453 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,19,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (4486400/35711203 : ℚ) ≤ w15Pi {11,19,23} e := by
  apply w15_gap_step (S := {11,19,23}) (δ := w15deltaB5) (γnew := (4486400/35711203 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (434560/3246473 : ℚ) else if p = 19 then (241280/1879537 : ℚ) else (2177600/17079271 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (434560/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (241280/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (2177600/17079271 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,19,23} : Finset ℕ).erase 11 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (434560/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB5_19_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 19 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (241280/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB5_11_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 23 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (2177600/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB5_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4486400/35711203 : ℚ) ≤ (434560/3246473 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((434560/3246473 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (4486400/35711203 : ℚ) ≤ (241280/1879537 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((241280/1879537 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (4486400/35711203 : ℚ) ≤ (2177600/17079271 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((2177600/17079271 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,19,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (7197440/55190041 : ℚ) ≤ w15Pi {17,19,23} e := by
  apply w15_gap_step (S := {17,19,23}) (δ := w15deltaB5) (γnew := (7197440/55190041 : ℚ)) (LB := (fun p => if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (434560/3246473 : ℚ) else if p = 19 then (386816/2904739 : ℚ) else (317440/2399567 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (434560/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (386816/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (317440/2399567 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({17,19,23} : Finset ℕ).erase 17 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (434560/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB5_19_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 19 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (386816/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB5_17_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 23 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (317440/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB5_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (7197440/55190041 : ℚ) ≤ (434560/3246473 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((434560/3246473 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (7197440/55190041 : ℚ) ≤ (386816/2904739 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((386816/2904739 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (7197440/55190041 : ℚ) ≤ (317440/2399567 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((317440/2399567 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17,19} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (32492800/290347607 : ℚ) ≤ w15Pi {3,11,17,19} e := by
  apply w15_gap_step (S := {3,11,17,19}) (δ := w15deltaB5) (γnew := (32492800/290347607 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (36025600/290347607 : ℚ) else if p = 11 then (288000/2399567 : ℚ) else if p = 17 then (5907200/51237813 : ℚ) else (5254400/45844359 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (36025600/290347607 : ℚ); norm_num
    · show (0 : ℚ) < (288000/2399567 : ℚ); norm_num
    · show (0 : ℚ) < (5907200/51237813 : ℚ); norm_num
    · show (0 : ℚ) < (5254400/45844359 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,17,19} : Finset ℕ).erase 3 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (36025600/290347607 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w15gapB5_11_17_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 11 = {3,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (288000/2399567 : ℚ) ≤ w15Pi {3,17,19} e'
      exact w15gapB5_3_17_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 17 = {3,11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (5907200/51237813 : ℚ) ≤ w15Pi {3,11,19} e'
      exact w15gapB5_3_11_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 19 = {3,11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (5254400/45844359 : ℚ) ≤ w15Pi {3,11,17} e'
      exact w15gapB5_3_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (32492800/290347607 : ℚ) ≤ (36025600/290347607 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((36025600/290347607 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (32492800/290347607 : ℚ) ≤ (288000/2399567 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((288000/2399567 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (32492800/290347607 : ℚ) ≤ (5907200/51237813 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((5907200/51237813 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (32492800/290347607 : ℚ) ≤ (5254400/45844359 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((5254400/45844359 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (3603200/31952129 : ℚ) ≤ w15Pi {3,11,17,23} e := by
  apply w15_gap_step (S := {3,11,17,23}) (δ := w15deltaB5) (γnew := (3603200/31952129 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (3992320/31952129 : ℚ) else if p = 11 then (1053440/8714217 : ℚ) else if p = 17 then (1964800/16915833 : ℚ) else (5254400/45844359 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (3992320/31952129 : ℚ); norm_num
    · show (0 : ℚ) < (1053440/8714217 : ℚ); norm_num
    · show (0 : ℚ) < (1964800/16915833 : ℚ); norm_num
    · show (0 : ℚ) < (5254400/45844359 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,17,23} : Finset ℕ).erase 3 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (3992320/31952129 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w15gapB5_11_17_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 11 = {3,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1053440/8714217 : ℚ) ≤ w15Pi {3,17,23} e'
      exact w15gapB5_3_17_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 17 = {3,11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1964800/16915833 : ℚ) ≤ w15Pi {3,11,23} e'
      exact w15gapB5_3_11_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 23 = {3,11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,17} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (5254400/45844359 : ℚ) ≤ w15Pi {3,11,17} e'
      exact w15gapB5_3_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (3603200/31952129 : ℚ) ≤ (3992320/31952129 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3992320/31952129 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (3603200/31952129 : ℚ) ≤ (1053440/8714217 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1053440/8714217 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (3603200/31952129 : ℚ) ≤ (1964800/16915833 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1964800/16915833 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (3603200/31952129 : ℚ) ≤ (5254400/45844359 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((5254400/45844359 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,19,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (4051200/35711203 : ℚ) ≤ w15Pi {3,11,19,23} e := by
  apply w15_gap_step (S := {3,11,19,23}) (δ := w15deltaB5) (γnew := (4051200/35711203 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (4486400/35711203 : ℚ) else if p = 11 then (1184000/9739419 : ℚ) else if p = 19 then (1964800/16915833 : ℚ) else (5907200/51237813 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (4486400/35711203 : ℚ); norm_num
    · show (0 : ℚ) < (1184000/9739419 : ℚ); norm_num
    · show (0 : ℚ) < (1964800/16915833 : ℚ); norm_num
    · show (0 : ℚ) < (5907200/51237813 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,19,23} : Finset ℕ).erase 3 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (4486400/35711203 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w15gapB5_11_19_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 11 = {3,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1184000/9739419 : ℚ) ≤ w15Pi {3,19,23} e'
      exact w15gapB5_3_19_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 19 = {3,11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1964800/16915833 : ℚ) ≤ w15Pi {3,11,23} e'
      exact w15gapB5_3_11_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 23 = {3,11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (5907200/51237813 : ℚ) ≤ w15Pi {3,11,19} e'
      exact w15gapB5_3_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (4051200/35711203 : ℚ) ≤ (4486400/35711203 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((4486400/35711203 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (4051200/35711203 : ℚ) ≤ (1184000/9739419 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1184000/9739419 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (4051200/35711203 : ℚ) ≤ (1964800/16915833 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1964800/16915833 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (4051200/35711203 : ℚ) ≤ (5907200/51237813 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((5907200/51237813 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_3_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,19,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (6521600/55190041 : ℚ) ≤ w15Pi {3,17,19,23} e := by
  apply w15_gap_step (S := {3,17,19,23}) (δ := w15deltaB5) (γnew := (6521600/55190041 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (7197440/55190041 : ℚ) else if p = 17 then (1184000/9739419 : ℚ) else if p = 19 then (1053440/8714217 : ℚ) else (288000/2399567 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (7197440/55190041 : ℚ); norm_num
    · show (0 : ℚ) < (1184000/9739419 : ℚ); norm_num
    · show (0 : ℚ) < (1053440/8714217 : ℚ); norm_num
    · show (0 : ℚ) < (288000/2399567 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,17,19,23} : Finset ℕ).erase 3 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (7197440/55190041 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w15gapB5_17_19_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 17 = {3,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1184000/9739419 : ℚ) ≤ w15Pi {3,19,23} e'
      exact w15gapB5_3_19_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 19 = {3,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (1053440/8714217 : ℚ) ≤ w15Pi {3,17,23} e'
      exact w15gapB5_3_17_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 23 = {3,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (288000/2399567 : ℚ) ≤ w15Pi {3,17,19} e'
      exact w15gapB5_3_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B5_3 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (6521600/55190041 : ℚ) ≤ (7197440/55190041 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((7197440/55190041 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (6521600/55190041 : ℚ) ≤ (1184000/9739419 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1184000/9739419 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (6521600/55190041 : ℚ) ≤ (1053440/8714217 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1053440/8714217 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (6521600/55190041 : ℚ) ≤ (288000/2399567 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((288000/2399567 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB5_11_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,19,23} e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (74195200/607090451 : ℚ) ≤ w15Pi {11,17,19,23} e := by
  apply w15_gap_step (S := {11,17,19,23}) (δ := w15deltaB5) (γnew := (74195200/607090451 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (7197440/55190041 : ℚ) else if p = 17 then (4486400/35711203 : ℚ) else if p = 19 then (3992320/31952129 : ℚ) else (36025600/290347607 : ℚ)))
  · norm_num [w15deltaB5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (7197440/55190041 : ℚ); norm_num
    · show (0 : ℚ) < (4486400/35711203 : ℚ); norm_num
    · show (0 : ℚ) < (3992320/31952129 : ℚ); norm_num
    · show (0 : ℚ) < (36025600/290347607 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({11,17,19,23} : Finset ℕ).erase 11 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (7197440/55190041 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w15gapB5_17_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 17 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (4486400/35711203 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w15gapB5_11_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 19 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (3992320/31952129 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w15gapB5_11_17_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 23 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (36025600/290347607 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w15gapB5_11_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B5_11 hv1 hv2
    · exact w15LB_B5_17 hv1 hv2
    · exact w15LB_B5_19 hv1 hv2
    · exact w15LB_B5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (74195200/607090451 : ℚ) ≤ (7197440/55190041 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((7197440/55190041 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (74195200/607090451 : ℚ) ≤ (4486400/35711203 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4486400/35711203 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (74195200/607090451 : ℚ) ≤ (3992320/31952129 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((3992320/31952129 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
    · show (74195200/607090451 : ℚ) ≤ (36025600/290347607 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((36025600/290347607 : ℚ) + (1 - w15deltaB5)); norm_num [w15deltaB5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w15gapB7_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (50000/601749 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 3) (LB := 3) (δ := w15deltaB7) (by norm_num) (fun v hv1 hv2 => w15LB_B7_3 hv1 hv2) hv
  have hγ : (50000/601749 : ℚ) = w15deltaB7 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w15deltaB7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (78360/898909 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaB7) (by norm_num) (fun v hv1 hv2 => w15LB_B7_11 hv1 hv2) hv
  have hγ : (78360/898909 : ℚ) = w15deltaB7 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (11616/126293 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaB7) (by norm_num) (fun v hv1 hv2 => w15LB_B7_17 hv1 hv2) hv
  have hγ : (11616/126293 : ℚ) = w15deltaB7 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB7_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {19} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (13080/141151 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 1) (δ := w15deltaB7) (by norm_num) (fun v hv1 hv2 => w15LB_B7_19 hv1 hv2) hv
  have hγ : (13080/141151 : ℚ) = w15deltaB7 - 1 / (19 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB7_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (15984/170867 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 1) (δ := w15deltaB7) (by norm_num) (fun v hv1 hv2 => w15LB_B7_23 hv1 hv2) hv
  have hγ : (15984/170867 : ℚ) = w15deltaB7 - 1 / (23 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB7_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1818560/24270543 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w15deltaB7) (γnew := (1818560/24270543 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (78360/898909 : ℚ) else (50000/601749 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (78360/898909 : ℚ); norm_num
    · show (0 : ℚ) < (50000/601749 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (78360/898909 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB7_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (50000/601749 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB7_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1818560/24270543 : ℚ) ≤ (78360/898909 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((78360/898909 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (1818560/24270543 : ℚ) ≤ (50000/601749 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((50000/601749 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (90560/1136637 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w15deltaB7) (γnew := (90560/1136637 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (11616/126293 : ℚ) else (50000/601749 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (11616/126293 : ℚ); norm_num
    · show (0 : ℚ) < (50000/601749 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (11616/126293 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB7_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (50000/601749 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB7_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (90560/1136637 : ℚ) ≤ (11616/126293 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((11616/126293 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (90560/1136637 : ℚ) ≤ (50000/601749 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((50000/601749 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,19} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (102080/1270359 : ℚ) ≤ w15Pi {3,19} e := by
  apply w15_gap_step (S := {3,19}) (δ := w15deltaB7) (γnew := (102080/1270359 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (13080/141151 : ℚ) else (50000/601749 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13080/141151 : ℚ); norm_num
    · show (0 : ℚ) < (50000/601749 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,19} : Finset ℕ).erase 3 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (13080/141151 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB7_19 he'
    · have hS : ({3,19} : Finset ℕ).erase 19 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (50000/601749 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB7_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (102080/1270359 : ℚ) ≤ (13080/141151 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((13080/141151 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (102080/1270359 : ℚ) ≤ (50000/601749 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((50000/601749 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (374720/4613409 : ℚ) ≤ w15Pi {3,23} e := by
  apply w15_gap_step (S := {3,23}) (δ := w15deltaB7) (γnew := (374720/4613409 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (15984/170867 : ℚ) else (50000/601749 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15984/170867 : ℚ); norm_num
    · show (0 : ℚ) < (50000/601749 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,23} : Finset ℕ).erase 3 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (15984/170867 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB7_23 he'
    · have hS : ({3,23} : Finset ℕ).erase 23 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (50000/601749 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB7_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (374720/4613409 : ℚ) ≤ (15984/170867 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((15984/170867 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (374720/4613409 : ℚ) ≤ (50000/601749 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((50000/601749 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1279680/15281453 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaB7) (γnew := (1279680/15281453 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (11616/126293 : ℚ) else (78360/898909 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (11616/126293 : ℚ); norm_num
    · show (0 : ℚ) < (78360/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (11616/126293 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB7_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (78360/898909 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1279680/15281453 : ℚ) ≤ (11616/126293 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((11616/126293 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (1279680/15281453 : ℚ) ≤ (78360/898909 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((78360/898909 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB7_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,19} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1441920/17079271 : ℚ) ≤ w15Pi {11,19} e := by
  apply w15_gap_step (S := {11,19}) (δ := w15deltaB7) (γnew := (1441920/17079271 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (13080/141151 : ℚ) else (78360/898909 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13080/141151 : ℚ); norm_num
    · show (0 : ℚ) < (78360/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,19} : Finset ℕ).erase 11 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (13080/141151 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB7_19 he'
    · have hS : ({11,19} : Finset ℕ).erase 19 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (78360/898909 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1441920/17079271 : ℚ) ≤ (13080/141151 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((13080/141151 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (1441920/17079271 : ℚ) ≤ (78360/898909 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((78360/898909 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB7_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (160320/1879537 : ℚ) ≤ w15Pi {11,23} e := by
  apply w15_gap_step (S := {11,23}) (δ := w15deltaB7) (γnew := (160320/1879537 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (15984/170867 : ℚ) else (78360/898909 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15984/170867 : ℚ); norm_num
    · show (0 : ℚ) < (78360/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,23} : Finset ℕ).erase 11 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (15984/170867 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB7_23 he'
    · have hS : ({11,23} : Finset ℕ).erase 23 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (78360/898909 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (160320/1879537 : ℚ) ≤ (15984/170867 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((15984/170867 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (160320/1879537 : ℚ) ≤ (78360/898909 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((78360/898909 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,19} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (214080/2399567 : ℚ) ≤ w15Pi {17,19} e := by
  apply w15_gap_step (S := {17,19}) (δ := w15deltaB7) (γnew := (214080/2399567 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (13080/141151 : ℚ) else (11616/126293 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13080/141151 : ℚ); norm_num
    · show (0 : ℚ) < (11616/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,19} : Finset ℕ).erase 17 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (13080/141151 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB7_19 he'
    · have hS : ({17,19} : Finset ℕ).erase 19 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (11616/126293 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB7_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (214080/2399567 : ℚ) ≤ (13080/141151 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((13080/141151 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (214080/2399567 : ℚ) ≤ (11616/126293 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((11616/126293 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB7_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (261696/2904739 : ℚ) ≤ w15Pi {17,23} e := by
  apply w15_gap_step (S := {17,23}) (δ := w15deltaB7) (γnew := (261696/2904739 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (15984/170867 : ℚ) else (11616/126293 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15984/170867 : ℚ); norm_num
    · show (0 : ℚ) < (11616/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,23} : Finset ℕ).erase 17 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (15984/170867 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB7_23 he'
    · have hS : ({17,23} : Finset ℕ).erase 23 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (11616/126293 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB7_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (261696/2904739 : ℚ) ≤ (15984/170867 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((15984/170867 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (261696/2904739 : ℚ) ≤ (11616/126293 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((11616/126293 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {19,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (294720/3246473 : ℚ) ≤ w15Pi {19,23} e := by
  apply w15_gap_step (S := {19,23}) (δ := w15deltaB7) (γnew := (294720/3246473 : ℚ)) (LB := (fun p => if p = 19 then 1 else 1)) (B := (fun p => if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 19 then (15984/170867 : ℚ) else (13080/141151 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15984/170867 : ℚ); norm_num
    · show (0 : ℚ) < (13080/141151 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({19,23} : Finset ℕ).erase 19 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (15984/170867 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB7_23 he'
    · have hS : ({19,23} : Finset ℕ).erase 23 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (13080/141151 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB7_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B7_19 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (294720/3246473 : ℚ) ≤ (15984/170867 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((15984/170867 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (294720/3246473 : ℚ) ≤ (13080/141151 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((13080/141151 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (3279680/45844359 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w15deltaB7) (γnew := (3279680/45844359 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (1279680/15281453 : ℚ) else if p = 11 then (90560/1136637 : ℚ) else (1818560/24270543 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1279680/15281453 : ℚ); norm_num
    · show (0 : ℚ) < (90560/1136637 : ℚ); norm_num
    · show (0 : ℚ) < (1818560/24270543 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1279680/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB7_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (90560/1136637 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB7_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1818560/24270543 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB7_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3279680/45844359 : ℚ) ≤ (1279680/15281453 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1279680/15281453 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (3279680/45844359 : ℚ) ≤ (90560/1136637 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((90560/1136637 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (3279680/45844359 : ℚ) ≤ (1818560/24270543 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1818560/24270543 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,19} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (3700160/51237813 : ℚ) ≤ w15Pi {3,11,19} e := by
  apply w15_gap_step (S := {3,11,19}) (δ := w15deltaB7) (γnew := (3700160/51237813 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (1441920/17079271 : ℚ) else if p = 11 then (102080/1270359 : ℚ) else (1818560/24270543 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1441920/17079271 : ℚ); norm_num
    · show (0 : ℚ) < (102080/1270359 : ℚ); norm_num
    · show (0 : ℚ) < (1818560/24270543 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,19} : Finset ℕ).erase 3 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1441920/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB7_11_19 he'
    · have hS : ({3,11,19} : Finset ℕ).erase 11 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (102080/1270359 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB7_3_19 he'
    · have hS : ({3,11,19} : Finset ℕ).erase 19 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1818560/24270543 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB7_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3700160/51237813 : ℚ) ≤ (1441920/17079271 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1441920/17079271 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (3700160/51237813 : ℚ) ≤ (102080/1270359 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((102080/1270359 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (3700160/51237813 : ℚ) ≤ (1818560/24270543 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1818560/24270543 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1236160/16915833 : ℚ) ≤ w15Pi {3,11,23} e := by
  apply w15_gap_step (S := {3,11,23}) (δ := w15deltaB7) (γnew := (1236160/16915833 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (160320/1879537 : ℚ) else if p = 11 then (374720/4613409 : ℚ) else (1818560/24270543 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (160320/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (374720/4613409 : ℚ); norm_num
    · show (0 : ℚ) < (1818560/24270543 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,23} : Finset ℕ).erase 3 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (160320/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB7_11_23 he'
    · have hS : ({3,11,23} : Finset ℕ).erase 11 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (374720/4613409 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB7_3_23 he'
    · have hS : ({3,11,23} : Finset ℕ).erase 23 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1818560/24270543 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB7_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1236160/16915833 : ℚ) ≤ (160320/1879537 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((160320/1879537 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (1236160/16915833 : ℚ) ≤ (374720/4613409 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((374720/4613409 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (1236160/16915833 : ℚ) ≤ (1818560/24270543 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((1818560/24270543 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,19} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (184640/2399567 : ℚ) ≤ w15Pi {3,17,19} e := by
  apply w15_gap_step (S := {3,17,19}) (δ := w15deltaB7) (γnew := (184640/2399567 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (214080/2399567 : ℚ) else if p = 17 then (102080/1270359 : ℚ) else (90560/1136637 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (214080/2399567 : ℚ); norm_num
    · show (0 : ℚ) < (102080/1270359 : ℚ); norm_num
    · show (0 : ℚ) < (90560/1136637 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,17,19} : Finset ℕ).erase 3 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (214080/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB7_17_19 he'
    · have hS : ({3,17,19} : Finset ℕ).erase 17 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (102080/1270359 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB7_3_19 he'
    · have hS : ({3,17,19} : Finset ℕ).erase 19 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (90560/1136637 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB7_3_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (184640/2399567 : ℚ) ≤ (214080/2399567 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((214080/2399567 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (184640/2399567 : ℚ) ≤ (102080/1270359 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((102080/1270359 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (184640/2399567 : ℚ) ≤ (90560/1136637 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((90560/1136637 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (678080/8714217 : ℚ) ≤ w15Pi {3,17,23} e := by
  apply w15_gap_step (S := {3,17,23}) (δ := w15deltaB7) (γnew := (678080/8714217 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (261696/2904739 : ℚ) else if p = 17 then (374720/4613409 : ℚ) else (90560/1136637 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (261696/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (374720/4613409 : ℚ); norm_num
    · show (0 : ℚ) < (90560/1136637 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,17,23} : Finset ℕ).erase 3 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (261696/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB7_17_23 he'
    · have hS : ({3,17,23} : Finset ℕ).erase 17 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (374720/4613409 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB7_3_23 he'
    · have hS : ({3,17,23} : Finset ℕ).erase 23 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (90560/1136637 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB7_3_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (678080/8714217 : ℚ) ≤ (261696/2904739 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((261696/2904739 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (678080/8714217 : ℚ) ≤ (374720/4613409 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((374720/4613409 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (678080/8714217 : ℚ) ≤ (90560/1136637 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((90560/1136637 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,19,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (764480/9739419 : ℚ) ≤ w15Pi {3,19,23} e := by
  apply w15_gap_step (S := {3,19,23}) (δ := w15deltaB7) (γnew := (764480/9739419 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 19 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (294720/3246473 : ℚ) else if p = 19 then (374720/4613409 : ℚ) else (102080/1270359 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (294720/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (374720/4613409 : ℚ); norm_num
    · show (0 : ℚ) < (102080/1270359 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,19,23} : Finset ℕ).erase 3 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (294720/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB7_19_23 he'
    · have hS : ({3,19,23} : Finset ℕ).erase 19 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (374720/4613409 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB7_3_23 he'
    · have hS : ({3,19,23} : Finset ℕ).erase 23 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (102080/1270359 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB7_3_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (764480/9739419 : ℚ) ≤ (294720/3246473 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((294720/3246473 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (764480/9739419 : ℚ) ≤ (374720/4613409 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((374720/4613409 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (764480/9739419 : ℚ) ≤ (102080/1270359 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((102080/1270359 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,19} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (23519040/290347607 : ℚ) ≤ w15Pi {11,17,19} e := by
  apply w15_gap_step (S := {11,17,19}) (δ := w15deltaB7) (γnew := (23519040/290347607 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (214080/2399567 : ℚ) else if p = 17 then (1441920/17079271 : ℚ) else (1279680/15281453 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (214080/2399567 : ℚ); norm_num
    · show (0 : ℚ) < (1441920/17079271 : ℚ); norm_num
    · show (0 : ℚ) < (1279680/15281453 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,19} : Finset ℕ).erase 11 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (214080/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB7_17_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 17 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1441920/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB7_11_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 19 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1279680/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB7_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (23519040/290347607 : ℚ) ≤ (214080/2399567 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((214080/2399567 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (23519040/290347607 : ℚ) ≤ (1441920/17079271 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1441920/17079271 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (23519040/290347607 : ℚ) ≤ (1279680/15281453 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1279680/15281453 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB7_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2616000/31952129 : ℚ) ≤ w15Pi {11,17,23} e := by
  apply w15_gap_step (S := {11,17,23}) (δ := w15deltaB7) (γnew := (2616000/31952129 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (261696/2904739 : ℚ) else if p = 17 then (160320/1879537 : ℚ) else (1279680/15281453 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (261696/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (160320/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (1279680/15281453 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,23} : Finset ℕ).erase 11 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (261696/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB7_17_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 17 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (160320/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB7_11_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 23 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1279680/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB7_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2616000/31952129 : ℚ) ≤ (261696/2904739 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((261696/2904739 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2616000/31952129 : ℚ) ≤ (160320/1879537 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((160320/1879537 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2616000/31952129 : ℚ) ≤ (1279680/15281453 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((1279680/15281453 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,19,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2948160/35711203 : ℚ) ≤ w15Pi {11,19,23} e := by
  apply w15_gap_step (S := {11,19,23}) (δ := w15deltaB7) (γnew := (2948160/35711203 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (294720/3246473 : ℚ) else if p = 19 then (160320/1879537 : ℚ) else (1441920/17079271 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (294720/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (160320/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (1441920/17079271 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,19,23} : Finset ℕ).erase 11 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (294720/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB7_19_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 19 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (160320/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB7_11_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 23 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1441920/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB7_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2948160/35711203 : ℚ) ≤ (294720/3246473 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((294720/3246473 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2948160/35711203 : ℚ) ≤ (160320/1879537 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((160320/1879537 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2948160/35711203 : ℚ) ≤ (1441920/17079271 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((1441920/17079271 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,19,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (4820160/55190041 : ℚ) ≤ w15Pi {17,19,23} e := by
  apply w15_gap_step (S := {17,19,23}) (δ := w15deltaB7) (γnew := (4820160/55190041 : ℚ)) (LB := (fun p => if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (294720/3246473 : ℚ) else if p = 19 then (261696/2904739 : ℚ) else (214080/2399567 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (294720/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (261696/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (214080/2399567 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({17,19,23} : Finset ℕ).erase 17 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (294720/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB7_19_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 19 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (261696/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB7_17_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 23 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (214080/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB7_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4820160/55190041 : ℚ) ≤ (294720/3246473 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((294720/3246473 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (4820160/55190041 : ℚ) ≤ (261696/2904739 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((261696/2904739 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (4820160/55190041 : ℚ) ≤ (214080/2399567 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((214080/2399567 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17,19} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (19986240/290347607 : ℚ) ≤ w15Pi {3,11,17,19} e := by
  apply w15_gap_step (S := {3,11,17,19}) (δ := w15deltaB7) (γnew := (19986240/290347607 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (23519040/290347607 : ℚ) else if p = 11 then (184640/2399567 : ℚ) else if p = 17 then (3700160/51237813 : ℚ) else (3279680/45844359 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (23519040/290347607 : ℚ); norm_num
    · show (0 : ℚ) < (184640/2399567 : ℚ); norm_num
    · show (0 : ℚ) < (3700160/51237813 : ℚ); norm_num
    · show (0 : ℚ) < (3279680/45844359 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,17,19} : Finset ℕ).erase 3 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (23519040/290347607 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w15gapB7_11_17_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 11 = {3,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (184640/2399567 : ℚ) ≤ w15Pi {3,17,19} e'
      exact w15gapB7_3_17_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 17 = {3,11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (3700160/51237813 : ℚ) ≤ w15Pi {3,11,19} e'
      exact w15gapB7_3_11_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 19 = {3,11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (3279680/45844359 : ℚ) ≤ w15Pi {3,11,17} e'
      exact w15gapB7_3_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (19986240/290347607 : ℚ) ≤ (23519040/290347607 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((23519040/290347607 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (19986240/290347607 : ℚ) ≤ (184640/2399567 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((184640/2399567 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (19986240/290347607 : ℚ) ≤ (3700160/51237813 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3700160/51237813 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (19986240/290347607 : ℚ) ≤ (3279680/45844359 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((3279680/45844359 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2226880/31952129 : ℚ) ≤ w15Pi {3,11,17,23} e := by
  apply w15_gap_step (S := {3,11,17,23}) (δ := w15deltaB7) (γnew := (2226880/31952129 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (2616000/31952129 : ℚ) else if p = 11 then (678080/8714217 : ℚ) else if p = 17 then (1236160/16915833 : ℚ) else (3279680/45844359 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (2616000/31952129 : ℚ); norm_num
    · show (0 : ℚ) < (678080/8714217 : ℚ); norm_num
    · show (0 : ℚ) < (1236160/16915833 : ℚ); norm_num
    · show (0 : ℚ) < (3279680/45844359 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,17,23} : Finset ℕ).erase 3 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2616000/31952129 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w15gapB7_11_17_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 11 = {3,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (678080/8714217 : ℚ) ≤ w15Pi {3,17,23} e'
      exact w15gapB7_3_17_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 17 = {3,11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1236160/16915833 : ℚ) ≤ w15Pi {3,11,23} e'
      exact w15gapB7_3_11_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 23 = {3,11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,17} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (3279680/45844359 : ℚ) ≤ w15Pi {3,11,17} e'
      exact w15gapB7_3_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (2226880/31952129 : ℚ) ≤ (2616000/31952129 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2616000/31952129 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2226880/31952129 : ℚ) ≤ (678080/8714217 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((678080/8714217 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2226880/31952129 : ℚ) ≤ (1236160/16915833 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1236160/16915833 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2226880/31952129 : ℚ) ≤ (3279680/45844359 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((3279680/45844359 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,19,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2512960/35711203 : ℚ) ≤ w15Pi {3,11,19,23} e := by
  apply w15_gap_step (S := {3,11,19,23}) (δ := w15deltaB7) (γnew := (2512960/35711203 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (2948160/35711203 : ℚ) else if p = 11 then (764480/9739419 : ℚ) else if p = 19 then (1236160/16915833 : ℚ) else (3700160/51237813 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (2948160/35711203 : ℚ); norm_num
    · show (0 : ℚ) < (764480/9739419 : ℚ); norm_num
    · show (0 : ℚ) < (1236160/16915833 : ℚ); norm_num
    · show (0 : ℚ) < (3700160/51237813 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,19,23} : Finset ℕ).erase 3 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2948160/35711203 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w15gapB7_11_19_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 11 = {3,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (764480/9739419 : ℚ) ≤ w15Pi {3,19,23} e'
      exact w15gapB7_3_19_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 19 = {3,11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (1236160/16915833 : ℚ) ≤ w15Pi {3,11,23} e'
      exact w15gapB7_3_11_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 23 = {3,11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (3700160/51237813 : ℚ) ≤ w15Pi {3,11,19} e'
      exact w15gapB7_3_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (2512960/35711203 : ℚ) ≤ (2948160/35711203 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2948160/35711203 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2512960/35711203 : ℚ) ≤ (764480/9739419 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((764480/9739419 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2512960/35711203 : ℚ) ≤ (1236160/16915833 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1236160/16915833 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (2512960/35711203 : ℚ) ≤ (3700160/51237813 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((3700160/51237813 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_3_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,19,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (4144320/55190041 : ℚ) ≤ w15Pi {3,17,19,23} e := by
  apply w15_gap_step (S := {3,17,19,23}) (δ := w15deltaB7) (γnew := (4144320/55190041 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (4820160/55190041 : ℚ) else if p = 17 then (764480/9739419 : ℚ) else if p = 19 then (678080/8714217 : ℚ) else (184640/2399567 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (4820160/55190041 : ℚ); norm_num
    · show (0 : ℚ) < (764480/9739419 : ℚ); norm_num
    · show (0 : ℚ) < (678080/8714217 : ℚ); norm_num
    · show (0 : ℚ) < (184640/2399567 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,17,19,23} : Finset ℕ).erase 3 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (4820160/55190041 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w15gapB7_17_19_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 17 = {3,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (764480/9739419 : ℚ) ≤ w15Pi {3,19,23} e'
      exact w15gapB7_3_19_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 19 = {3,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (678080/8714217 : ℚ) ≤ w15Pi {3,17,23} e'
      exact w15gapB7_3_17_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 23 = {3,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (184640/2399567 : ℚ) ≤ w15Pi {3,17,19} e'
      exact w15gapB7_3_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B7_3 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (4144320/55190041 : ℚ) ≤ (4820160/55190041 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((4820160/55190041 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (4144320/55190041 : ℚ) ≤ (764480/9739419 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((764480/9739419 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (4144320/55190041 : ℚ) ≤ (678080/8714217 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((678080/8714217 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (4144320/55190041 : ℚ) ≤ (184640/2399567 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((184640/2399567 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB7_11_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,19,23} e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (48045120/607090451 : ℚ) ≤ w15Pi {11,17,19,23} e := by
  apply w15_gap_step (S := {11,17,19,23}) (δ := w15deltaB7) (γnew := (48045120/607090451 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (4820160/55190041 : ℚ) else if p = 17 then (2948160/35711203 : ℚ) else if p = 19 then (2616000/31952129 : ℚ) else (23519040/290347607 : ℚ)))
  · norm_num [w15deltaB7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (4820160/55190041 : ℚ); norm_num
    · show (0 : ℚ) < (2948160/35711203 : ℚ); norm_num
    · show (0 : ℚ) < (2616000/31952129 : ℚ); norm_num
    · show (0 : ℚ) < (23519040/290347607 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({11,17,19,23} : Finset ℕ).erase 11 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (4820160/55190041 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w15gapB7_17_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 17 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2948160/35711203 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w15gapB7_11_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 19 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2616000/31952129 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w15gapB7_11_17_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 23 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (23519040/290347607 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w15gapB7_11_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B7_11 hv1 hv2
    · exact w15LB_B7_17 hv1 hv2
    · exact w15LB_B7_19 hv1 hv2
    · exact w15LB_B7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (48045120/607090451 : ℚ) ≤ (4820160/55190041 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4820160/55190041 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (48045120/607090451 : ℚ) ≤ (2948160/35711203 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2948160/35711203 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (48045120/607090451 : ℚ) ≤ (2616000/31952129 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((2616000/31952129 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
    · show (48045120/607090451 : ℚ) ≤ (23519040/290347607 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((23519040/290347607 : ℚ) + (1 - w15deltaB7)); norm_num [w15deltaB7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w15gapB13_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (116720/4212243 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 3) (LB := 3) (δ := w15deltaB13) (by norm_num) (fun v hv1 hv2 => w15LB_B13_3 hv1 hv2) hv
  have hγ : (116720/4212243 : ℚ) = w15deltaB13 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w15deltaB13]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB13_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (200040/6292363 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w15deltaB13) (by norm_num) (fun v hv1 hv2 => w15LB_B13_11 hv1 hv2) hv
  have hγ : (200040/6292363 : ℚ) = w15deltaB13 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB13]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (32352/884051 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w15deltaB13) (by norm_num) (fun v hv1 hv2 => w15LB_B13_17 hv1 hv2) hv
  have hγ : (32352/884051 : ℚ) = w15deltaB13 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB13]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB13_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {19} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (36840/988057 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 1) (δ := w15deltaB13) (by norm_num) (fun v hv1 hv2 => w15LB_B13_19 hv1 hv2) hv
  have hγ : (36840/988057 : ℚ) = w15deltaB13 - 1 / (19 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB13]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB13_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (45648/1196069 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 1) (δ := w15deltaB13) (by norm_num) (fun v hv1 hv2 => w15LB_B13_23 hv1 hv2) hv
  have hγ : (45648/1196069 : ℚ) = w15deltaB13 - 1 / (23 : ℚ) ^ (1 + 1) := by norm_num [w15deltaB13]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB13_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3320960/169893801 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w15deltaB13) (γnew := (3320960/169893801 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (200040/6292363 : ℚ) else (116720/4212243 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (200040/6292363 : ℚ); norm_num
    · show (0 : ℚ) < (116720/4212243 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (200040/6292363 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB13_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (116720/4212243 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB13_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3320960/169893801 : ℚ) ≤ (200040/6292363 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((200040/6292363 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (3320960/169893801 : ℚ) ≤ (116720/4212243 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((116720/4212243 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (193280/7956459 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w15deltaB13) (γnew := (193280/7956459 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (32352/884051 : ℚ) else (116720/4212243 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (32352/884051 : ℚ); norm_num
    · show (0 : ℚ) < (116720/4212243 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (32352/884051 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB13_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (116720/4212243 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB13_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (193280/7956459 : ℚ) ≤ (32352/884051 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((32352/884051 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (193280/7956459 : ℚ) ≤ (116720/4212243 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((116720/4212243 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,19} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (222080/8892513 : ℚ) ≤ w15Pi {3,19} e := by
  apply w15_gap_step (S := {3,19}) (δ := w15deltaB13) (γnew := (222080/8892513 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (36840/988057 : ℚ) else (116720/4212243 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (36840/988057 : ℚ); norm_num
    · show (0 : ℚ) < (116720/4212243 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,19} : Finset ℕ).erase 3 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (36840/988057 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB13_19 he'
    · have hS : ({3,19} : Finset ℕ).erase 19 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (116720/4212243 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB13_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (222080/8892513 : ℚ) ≤ (36840/988057 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((36840/988057 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (222080/8892513 : ℚ) ≤ (116720/4212243 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((116720/4212243 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (834560/32293863 : ℚ) ≤ w15Pi {3,23} e := by
  apply w15_gap_step (S := {3,23}) (δ := w15deltaB13) (γnew := (834560/32293863 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (45648/1196069 : ℚ) else (116720/4212243 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (45648/1196069 : ℚ); norm_num
    · show (0 : ℚ) < (116720/4212243 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,23} : Finset ℕ).erase 3 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (45648/1196069 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB13_23 he'
    · have hS : ({3,23} : Finset ℕ).erase 23 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (116720/4212243 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB13_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (834560/32293863 : ℚ) ≤ (45648/1196069 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((45648/1196069 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (834560/32293863 : ℚ) ≤ (116720/4212243 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((116720/4212243 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3033600/106970171 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaB13) (γnew := (3033600/106970171 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (32352/884051 : ℚ) else (200040/6292363 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (32352/884051 : ℚ); norm_num
    · show (0 : ℚ) < (200040/6292363 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (32352/884051 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB13_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (200040/6292363 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB13_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3033600/106970171 : ℚ) ≤ (32352/884051 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((32352/884051 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (3033600/106970171 : ℚ) ≤ (200040/6292363 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((200040/6292363 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB13_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,19} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3472320/119554897 : ℚ) ≤ w15Pi {11,19} e := by
  apply w15_gap_step (S := {11,19}) (δ := w15deltaB13) (γnew := (3472320/119554897 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (36840/988057 : ℚ) else (200040/6292363 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (36840/988057 : ℚ); norm_num
    · show (0 : ℚ) < (200040/6292363 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,19} : Finset ℕ).erase 11 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (36840/988057 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB13_19 he'
    · have hS : ({11,19} : Finset ℕ).erase 19 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (200040/6292363 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB13_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3472320/119554897 : ℚ) ≤ (36840/988057 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((36840/988057 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (3472320/119554897 : ℚ) ≤ (200040/6292363 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((200040/6292363 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB13_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (393600/13156759 : ℚ) ≤ w15Pi {11,23} e := by
  apply w15_gap_step (S := {11,23}) (δ := w15deltaB13) (γnew := (393600/13156759 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (45648/1196069 : ℚ) else (200040/6292363 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (45648/1196069 : ℚ); norm_num
    · show (0 : ℚ) < (200040/6292363 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,23} : Finset ℕ).erase 11 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (45648/1196069 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB13_23 he'
    · have hS : ({11,23} : Finset ℕ).erase 23 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (200040/6292363 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB13_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (393600/13156759 : ℚ) ≤ (45648/1196069 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((45648/1196069 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (393600/13156759 : ℚ) ≤ (200040/6292363 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((200040/6292363 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,19} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (568320/16796969 : ℚ) ≤ w15Pi {17,19} e := by
  apply w15_gap_step (S := {17,19}) (δ := w15deltaB13) (γnew := (568320/16796969 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (36840/988057 : ℚ) else (32352/884051 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (36840/988057 : ℚ); norm_num
    · show (0 : ℚ) < (32352/884051 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,19} : Finset ℕ).erase 17 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (36840/988057 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB13_19 he'
    · have hS : ({17,19} : Finset ℕ).erase 19 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (32352/884051 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB13_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (568320/16796969 : ℚ) ≤ (36840/988057 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((36840/988057 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (568320/16796969 : ℚ) ≤ (32352/884051 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((32352/884051 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB13_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (705792/20333173 : ℚ) ≤ w15Pi {17,23} e := by
  apply w15_gap_step (S := {17,23}) (δ := w15deltaB13) (γnew := (705792/20333173 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (45648/1196069 : ℚ) else (32352/884051 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (45648/1196069 : ℚ); norm_num
    · show (0 : ℚ) < (32352/884051 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,23} : Finset ℕ).erase 17 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (45648/1196069 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB13_23 he'
    · have hS : ({17,23} : Finset ℕ).erase 23 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (32352/884051 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB13_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (705792/20333173 : ℚ) ≤ (45648/1196069 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((45648/1196069 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (705792/20333173 : ℚ) ≤ (32352/884051 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((32352/884051 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {19,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (804480/22725311 : ℚ) ≤ w15Pi {19,23} e := by
  apply w15_gap_step (S := {19,23}) (δ := w15deltaB13) (γnew := (804480/22725311 : ℚ)) (LB := (fun p => if p = 19 then 1 else 1)) (B := (fun p => if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 19 then (45648/1196069 : ℚ) else (36840/988057 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (45648/1196069 : ℚ); norm_num
    · show (0 : ℚ) < (36840/988057 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({19,23} : Finset ℕ).erase 19 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (45648/1196069 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB13_23 he'
    · have hS : ({19,23} : Finset ℕ).erase 23 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (36840/988057 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB13_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B13_19 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (804480/22725311 : ℚ) ≤ (45648/1196069 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((45648/1196069 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (804480/22725311 : ℚ) ≤ (36840/988057 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((36840/988057 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (5185280/320910513 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w15deltaB13) (γnew := (5185280/320910513 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (3033600/106970171 : ℚ) else if p = 11 then (193280/7956459 : ℚ) else (3320960/169893801 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (3033600/106970171 : ℚ); norm_num
    · show (0 : ℚ) < (193280/7956459 : ℚ); norm_num
    · show (0 : ℚ) < (3320960/169893801 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3033600/106970171 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB13_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (193280/7956459 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB13_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3320960/169893801 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB13_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5185280/320910513 : ℚ) ≤ (3033600/106970171 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3033600/106970171 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (5185280/320910513 : ℚ) ≤ (193280/7956459 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((193280/7956459 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (5185280/320910513 : ℚ) ≤ (3320960/169893801 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3320960/169893801 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,19} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (6037760/358664691 : ℚ) ≤ w15Pi {3,11,19} e := by
  apply w15_gap_step (S := {3,11,19}) (δ := w15deltaB13) (γnew := (6037760/358664691 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (3472320/119554897 : ℚ) else if p = 11 then (222080/8892513 : ℚ) else (3320960/169893801 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (3472320/119554897 : ℚ); norm_num
    · show (0 : ℚ) < (222080/8892513 : ℚ); norm_num
    · show (0 : ℚ) < (3320960/169893801 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,19} : Finset ℕ).erase 3 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3472320/119554897 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB13_11_19 he'
    · have hS : ({3,11,19} : Finset ℕ).erase 11 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (222080/8892513 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB13_3_19 he'
    · have hS : ({3,11,19} : Finset ℕ).erase 19 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3320960/169893801 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB13_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6037760/358664691 : ℚ) ≤ (3472320/119554897 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3472320/119554897 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (6037760/358664691 : ℚ) ≤ (222080/8892513 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((222080/8892513 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (6037760/358664691 : ℚ) ≤ (3320960/169893801 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((3320960/169893801 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (2095360/118410831 : ℚ) ≤ w15Pi {3,11,23} e := by
  apply w15_gap_step (S := {3,11,23}) (δ := w15deltaB13) (γnew := (2095360/118410831 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (393600/13156759 : ℚ) else if p = 11 then (834560/32293863 : ℚ) else (3320960/169893801 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (393600/13156759 : ℚ); norm_num
    · show (0 : ℚ) < (834560/32293863 : ℚ); norm_num
    · show (0 : ℚ) < (3320960/169893801 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,23} : Finset ℕ).erase 3 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (393600/13156759 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB13_11_23 he'
    · have hS : ({3,11,23} : Finset ℕ).erase 11 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (834560/32293863 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB13_3_23 he'
    · have hS : ({3,11,23} : Finset ℕ).erase 23 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3320960/169893801 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB13_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2095360/118410831 : ℚ) ≤ (393600/13156759 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((393600/13156759 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (2095360/118410831 : ℚ) ≤ (834560/32293863 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((834560/32293863 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (2095360/118410831 : ℚ) ≤ (3320960/169893801 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((3320960/169893801 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,19} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (362240/16796969 : ℚ) ≤ w15Pi {3,17,19} e := by
  apply w15_gap_step (S := {3,17,19}) (δ := w15deltaB13) (γnew := (362240/16796969 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (568320/16796969 : ℚ) else if p = 17 then (222080/8892513 : ℚ) else (193280/7956459 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (568320/16796969 : ℚ); norm_num
    · show (0 : ℚ) < (222080/8892513 : ℚ); norm_num
    · show (0 : ℚ) < (193280/7956459 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,17,19} : Finset ℕ).erase 3 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (568320/16796969 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB13_17_19 he'
    · have hS : ({3,17,19} : Finset ℕ).erase 17 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (222080/8892513 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB13_3_19 he'
    · have hS : ({3,17,19} : Finset ℕ).erase 19 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (193280/7956459 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB13_3_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (362240/16796969 : ℚ) ≤ (568320/16796969 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((568320/16796969 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (362240/16796969 : ℚ) ≤ (222080/8892513 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((222080/8892513 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (362240/16796969 : ℚ) ≤ (193280/7956459 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((193280/7956459 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (1368320/60999519 : ℚ) ≤ w15Pi {3,17,23} e := by
  apply w15_gap_step (S := {3,17,23}) (δ := w15deltaB13) (γnew := (1368320/60999519 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (705792/20333173 : ℚ) else if p = 17 then (834560/32293863 : ℚ) else (193280/7956459 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (705792/20333173 : ℚ); norm_num
    · show (0 : ℚ) < (834560/32293863 : ℚ); norm_num
    · show (0 : ℚ) < (193280/7956459 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,17,23} : Finset ℕ).erase 3 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (705792/20333173 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB13_17_23 he'
    · have hS : ({3,17,23} : Finset ℕ).erase 17 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (834560/32293863 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB13_3_23 he'
    · have hS : ({3,17,23} : Finset ℕ).erase 23 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (193280/7956459 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB13_3_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1368320/60999519 : ℚ) ≤ (705792/20333173 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((705792/20333173 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (1368320/60999519 : ℚ) ≤ (834560/32293863 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((834560/32293863 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (1368320/60999519 : ℚ) ≤ (193280/7956459 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((193280/7956459 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,19,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (1575680/68175933 : ℚ) ≤ w15Pi {3,19,23} e := by
  apply w15_gap_step (S := {3,19,23}) (δ := w15deltaB13) (γnew := (1575680/68175933 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 19 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (804480/22725311 : ℚ) else if p = 19 then (834560/32293863 : ℚ) else (222080/8892513 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (804480/22725311 : ℚ); norm_num
    · show (0 : ℚ) < (834560/32293863 : ℚ); norm_num
    · show (0 : ℚ) < (222080/8892513 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,19,23} : Finset ℕ).erase 3 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (804480/22725311 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB13_19_23 he'
    · have hS : ({3,19,23} : Finset ℕ).erase 19 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (834560/32293863 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB13_3_23 he'
    · have hS : ({3,19,23} : Finset ℕ).erase 23 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (222080/8892513 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB13_3_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1575680/68175933 : ℚ) ≤ (804480/22725311 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((804480/22725311 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (1575680/68175933 : ℚ) ≤ (834560/32293863 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((834560/32293863 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (1575680/68175933 : ℚ) ≤ (222080/8892513 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((222080/8892513 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,19} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (52074240/2032433249 : ℚ) ≤ w15Pi {11,17,19} e := by
  apply w15_gap_step (S := {11,17,19}) (δ := w15deltaB13) (γnew := (52074240/2032433249 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (568320/16796969 : ℚ) else if p = 17 then (3472320/119554897 : ℚ) else (3033600/106970171 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (568320/16796969 : ℚ); norm_num
    · show (0 : ℚ) < (3472320/119554897 : ℚ); norm_num
    · show (0 : ℚ) < (3033600/106970171 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,19} : Finset ℕ).erase 11 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (568320/16796969 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB13_17_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 17 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3472320/119554897 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB13_11_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 19 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3033600/106970171 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB13_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (52074240/2032433249 : ℚ) ≤ (568320/16796969 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((568320/16796969 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (52074240/2032433249 : ℚ) ≤ (3472320/119554897 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3472320/119554897 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (52074240/2032433249 : ℚ) ≤ (3033600/106970171 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((3033600/106970171 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB13_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (5925120/223664903 : ℚ) ≤ w15Pi {11,17,23} e := by
  apply w15_gap_step (S := {11,17,23}) (δ := w15deltaB13) (γnew := (5925120/223664903 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (705792/20333173 : ℚ) else if p = 17 then (393600/13156759 : ℚ) else (3033600/106970171 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (705792/20333173 : ℚ); norm_num
    · show (0 : ℚ) < (393600/13156759 : ℚ); norm_num
    · show (0 : ℚ) < (3033600/106970171 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,23} : Finset ℕ).erase 11 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (705792/20333173 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB13_17_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 17 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (393600/13156759 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB13_11_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 23 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3033600/106970171 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB13_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5925120/223664903 : ℚ) ≤ (705792/20333173 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((705792/20333173 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (5925120/223664903 : ℚ) ≤ (393600/13156759 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((393600/13156759 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (5925120/223664903 : ℚ) ≤ (3033600/106970171 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((3033600/106970171 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,19,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (6792960/249978421 : ℚ) ≤ w15Pi {11,19,23} e := by
  apply w15_gap_step (S := {11,19,23}) (δ := w15deltaB13) (γnew := (6792960/249978421 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (804480/22725311 : ℚ) else if p = 19 then (393600/13156759 : ℚ) else (3472320/119554897 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (804480/22725311 : ℚ); norm_num
    · show (0 : ℚ) < (393600/13156759 : ℚ); norm_num
    · show (0 : ℚ) < (3472320/119554897 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,19,23} : Finset ℕ).erase 11 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (804480/22725311 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB13_19_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 19 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (393600/13156759 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB13_11_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 23 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3472320/119554897 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB13_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6792960/249978421 : ℚ) ≤ (804480/22725311 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((804480/22725311 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (6792960/249978421 : ℚ) ≤ (393600/13156759 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((393600/13156759 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (6792960/249978421 : ℚ) ≤ (3472320/119554897 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((3472320/119554897 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,19,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (12345600/386330287 : ℚ) ≤ w15Pi {17,19,23} e := by
  apply w15_gap_step (S := {17,19,23}) (δ := w15deltaB13) (γnew := (12345600/386330287 : ℚ)) (LB := (fun p => if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (804480/22725311 : ℚ) else if p = 19 then (705792/20333173 : ℚ) else (568320/16796969 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (804480/22725311 : ℚ); norm_num
    · show (0 : ℚ) < (705792/20333173 : ℚ); norm_num
    · show (0 : ℚ) < (568320/16796969 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({17,19,23} : Finset ℕ).erase 17 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (804480/22725311 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB13_19_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 19 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (705792/20333173 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB13_17_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 23 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (568320/16796969 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB13_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (12345600/386330287 : ℚ) ≤ (804480/22725311 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((804480/22725311 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (12345600/386330287 : ℚ) ≤ (705792/20333173 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((705792/20333173 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (12345600/386330287 : ℚ) ≤ (568320/16796969 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((568320/16796969 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17,19} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (27344640/2032433249 : ℚ) ≤ w15Pi {3,11,17,19} e := by
  apply w15_gap_step (S := {3,11,17,19}) (δ := w15deltaB13) (γnew := (27344640/2032433249 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (52074240/2032433249 : ℚ) else if p = 11 then (362240/16796969 : ℚ) else if p = 17 then (6037760/358664691 : ℚ) else (5185280/320910513 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (52074240/2032433249 : ℚ); norm_num
    · show (0 : ℚ) < (362240/16796969 : ℚ); norm_num
    · show (0 : ℚ) < (6037760/358664691 : ℚ); norm_num
    · show (0 : ℚ) < (5185280/320910513 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,17,19} : Finset ℕ).erase 3 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (52074240/2032433249 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w15gapB13_11_17_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 11 = {3,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (362240/16796969 : ℚ) ≤ w15Pi {3,17,19} e'
      exact w15gapB13_3_17_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 17 = {3,11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (6037760/358664691 : ℚ) ≤ w15Pi {3,11,19} e'
      exact w15gapB13_3_11_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 19 = {3,11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (5185280/320910513 : ℚ) ≤ w15Pi {3,11,17} e'
      exact w15gapB13_3_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (27344640/2032433249 : ℚ) ≤ (52074240/2032433249 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((52074240/2032433249 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (27344640/2032433249 : ℚ) ≤ (362240/16796969 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((362240/16796969 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (27344640/2032433249 : ℚ) ≤ (6037760/358664691 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((6037760/358664691 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (27344640/2032433249 : ℚ) ≤ (5185280/320910513 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((5185280/320910513 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3201280/223664903 : ℚ) ≤ w15Pi {3,11,17,23} e := by
  apply w15_gap_step (S := {3,11,17,23}) (δ := w15deltaB13) (γnew := (3201280/223664903 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (5925120/223664903 : ℚ) else if p = 11 then (1368320/60999519 : ℚ) else if p = 17 then (2095360/118410831 : ℚ) else (5185280/320910513 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (5925120/223664903 : ℚ); norm_num
    · show (0 : ℚ) < (1368320/60999519 : ℚ); norm_num
    · show (0 : ℚ) < (2095360/118410831 : ℚ); norm_num
    · show (0 : ℚ) < (5185280/320910513 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,17,23} : Finset ℕ).erase 3 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (5925120/223664903 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w15gapB13_11_17_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 11 = {3,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (1368320/60999519 : ℚ) ≤ w15Pi {3,17,23} e'
      exact w15gapB13_3_17_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 17 = {3,11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (2095360/118410831 : ℚ) ≤ w15Pi {3,11,23} e'
      exact w15gapB13_3_11_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 23 = {3,11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,17} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (5185280/320910513 : ℚ) ≤ w15Pi {3,11,17} e'
      exact w15gapB13_3_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (3201280/223664903 : ℚ) ≤ (5925120/223664903 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((5925120/223664903 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (3201280/223664903 : ℚ) ≤ (1368320/60999519 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1368320/60999519 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (3201280/223664903 : ℚ) ≤ (2095360/118410831 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2095360/118410831 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (3201280/223664903 : ℚ) ≤ (5185280/320910513 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((5185280/320910513 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,19,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3746560/249978421 : ℚ) ≤ w15Pi {3,11,19,23} e := by
  apply w15_gap_step (S := {3,11,19,23}) (δ := w15deltaB13) (γnew := (3746560/249978421 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (6792960/249978421 : ℚ) else if p = 11 then (1575680/68175933 : ℚ) else if p = 19 then (2095360/118410831 : ℚ) else (6037760/358664691 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (6792960/249978421 : ℚ); norm_num
    · show (0 : ℚ) < (1575680/68175933 : ℚ); norm_num
    · show (0 : ℚ) < (2095360/118410831 : ℚ); norm_num
    · show (0 : ℚ) < (6037760/358664691 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,19,23} : Finset ℕ).erase 3 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (6792960/249978421 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w15gapB13_11_19_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 11 = {3,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (1575680/68175933 : ℚ) ≤ w15Pi {3,19,23} e'
      exact w15gapB13_3_19_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 19 = {3,11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (2095360/118410831 : ℚ) ≤ w15Pi {3,11,23} e'
      exact w15gapB13_3_11_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 23 = {3,11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (6037760/358664691 : ℚ) ≤ w15Pi {3,11,19} e'
      exact w15gapB13_3_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (3746560/249978421 : ℚ) ≤ (6792960/249978421 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((6792960/249978421 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (3746560/249978421 : ℚ) ≤ (1575680/68175933 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1575680/68175933 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (3746560/249978421 : ℚ) ≤ (2095360/118410831 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((2095360/118410831 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (3746560/249978421 : ℚ) ≤ (6037760/358664691 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((6037760/358664691 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_3_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,19,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (7614720/386330287 : ℚ) ≤ w15Pi {3,17,19,23} e := by
  apply w15_gap_step (S := {3,17,19,23}) (δ := w15deltaB13) (γnew := (7614720/386330287 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (12345600/386330287 : ℚ) else if p = 17 then (1575680/68175933 : ℚ) else if p = 19 then (1368320/60999519 : ℚ) else (362240/16796969 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (12345600/386330287 : ℚ); norm_num
    · show (0 : ℚ) < (1575680/68175933 : ℚ); norm_num
    · show (0 : ℚ) < (1368320/60999519 : ℚ); norm_num
    · show (0 : ℚ) < (362240/16796969 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,17,19,23} : Finset ℕ).erase 3 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (12345600/386330287 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w15gapB13_17_19_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 17 = {3,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (1575680/68175933 : ℚ) ≤ w15Pi {3,19,23} e'
      exact w15gapB13_3_19_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 19 = {3,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (1368320/60999519 : ℚ) ≤ w15Pi {3,17,23} e'
      exact w15gapB13_3_17_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 23 = {3,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (362240/16796969 : ℚ) ≤ w15Pi {3,17,19} e'
      exact w15gapB13_3_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B13_3 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (7614720/386330287 : ℚ) ≤ (12345600/386330287 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((12345600/386330287 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (7614720/386330287 : ℚ) ≤ (1575680/68175933 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1575680/68175933 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (7614720/386330287 : ℚ) ≤ (1368320/60999519 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1368320/60999519 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (7614720/386330287 : ℚ) ≤ (362240/16796969 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((362240/16796969 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB13_11_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,19,23} e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (100965120/4249633157 : ℚ) ≤ w15Pi {11,17,19,23} e := by
  apply w15_gap_step (S := {11,17,19,23}) (δ := w15deltaB13) (γnew := (100965120/4249633157 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (12345600/386330287 : ℚ) else if p = 17 then (6792960/249978421 : ℚ) else if p = 19 then (5925120/223664903 : ℚ) else (52074240/2032433249 : ℚ)))
  · norm_num [w15deltaB13]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (12345600/386330287 : ℚ); norm_num
    · show (0 : ℚ) < (6792960/249978421 : ℚ); norm_num
    · show (0 : ℚ) < (5925120/223664903 : ℚ); norm_num
    · show (0 : ℚ) < (52074240/2032433249 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({11,17,19,23} : Finset ℕ).erase 11 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (12345600/386330287 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w15gapB13_17_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 17 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (6792960/249978421 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w15gapB13_11_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 19 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (5925120/223664903 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w15gapB13_11_17_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 23 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (52074240/2032433249 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w15gapB13_11_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B13_11 hv1 hv2
    · exact w15LB_B13_17 hv1 hv2
    · exact w15LB_B13_19 hv1 hv2
    · exact w15LB_B13_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (100965120/4249633157 : ℚ) ≤ (12345600/386330287 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((12345600/386330287 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (100965120/4249633157 : ℚ) ≤ (6792960/249978421 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((6792960/249978421 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (100965120/4249633157 : ℚ) ≤ (5925120/223664903 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((5925120/223664903 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
    · show (100965120/4249633157 : ℚ) ≤ (52074240/2032433249 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((52074240/2032433249 : ℚ) + (1 - w15deltaB13)); norm_num [w15deltaB13]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w15gapB29_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (3506/16247223 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 3) (LB := 6) (δ := w15deltaB29) (by norm_num) (fun v hv1 hv2 => w15LB_B29_3 hv1 hv2) hv
  have hγ : (3506/16247223 : ℚ) = w15deltaB29 - 1 / (3 : ℚ) ^ (6 + 1) := by norm_num [w15deltaB29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB29_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (65776/108767989 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 3) (δ := w15deltaB29) (by norm_num) (fun v hv1 hv2 => w15LB_B29_11 hv1 hv2) hv
  have hγ : (65776/108767989 : ℚ) = w15deltaB29 - 1 / (11 : ℚ) ^ (3 + 1) := by norm_num [w15deltaB29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB29_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1008/2146981 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 2) (δ := w15deltaB29) (by norm_num) (fun v hv1 hv2 => w15LB_B29_17 hv1 hv2) hv
  have hγ : (1008/2146981 : ℚ) = w15deltaB29 - 1 / (17 : ℚ) ^ (2 + 1) := by norm_num [w15deltaB29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB29_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {19} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1414/2681869 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 2) (δ := w15deltaB29) (by norm_num) (fun v hv1 hv2 => w15LB_B29_19 hv1 hv2) hv
  have hγ : (1414/2681869 : ℚ) = w15deltaB29 - 1 / (19 : ℚ) ^ (2 + 1) := by norm_num [w15deltaB29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB29_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2322/3929941 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 2) (δ := w15deltaB29) (by norm_num) (fun v hv1 hv2 => w15LB_B29_23 hv1 hv2) hv
  have hγ : (2322/3929941 : ℚ) = w15deltaB29 - 1 / (23 : ℚ) ^ (2 + 1) := by norm_num [w15deltaB29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h
theorem w15gapB29_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (11697184/79291863981 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w15deltaB29) (γnew := (11697184/79291863981 : ℚ)) (LB := (fun p => if p = 3 then 6 else 3)) (B := (fun p => if p = 3 then 6 else 2)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (65776/108767989 : ℚ) else (3506/16247223 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (65776/108767989 : ℚ); norm_num
    · show (0 : ℚ) < (3506/16247223 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (65776/108767989 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB29_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (3506/16247223 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (11697184/79291863981 : ℚ) ≤ (65776/108767989 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((65776/108767989 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (11697184/79291863981 : ℚ) ≤ (3506/16247223 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((3506/16247223 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he
theorem w15gapB29_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (57952/4695447447 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w15deltaB29) (γnew := (57952/4695447447 : ℚ)) (LB := (fun p => if p = 3 then 6 else 2)) (B := (fun p => if p = 3 then 6 else 2)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (1008/2146981 : ℚ) else (3506/16247223 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1008/2146981 : ℚ); norm_num
    · show (0 : ℚ) < (3506/16247223 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1008/2146981 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB29_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (3506/16247223 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (57952/4695447447 : ℚ) ≤ (1008/2146981 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((1008/2146981 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (57952/4695447447 : ℚ) ≤ (3506/16247223 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((3506/16247223 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have h17v : e' 17 = 2 := by omega
    rw [h3v,h17v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,19} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (15220/217231389 : ℚ) ≤ w15Pi {3,19} e := by
  apply w15_gap_step (S := {3,19}) (δ := w15deltaB29) (γnew := (15220/217231389 : ℚ)) (LB := (fun p => if p = 3 then 6 else 2)) (B := (fun p => if p = 3 then 6 else 2)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (1414/2681869 : ℚ) else (3506/16247223 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1414/2681869 : ℚ); norm_num
    · show (0 : ℚ) < (3506/16247223 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,19} : Finset ℕ).erase 3 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1414/2681869 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB29_19 he'
    · have hS : ({3,19} : Finset ℕ).erase 19 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (3506/16247223 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (15220/217231389 : ℚ) ≤ (1414/2681869 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((1414/2681869 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (15220/217231389 : ℚ) ≤ (3506/16247223 : ℚ) - (1 / (19 : ℚ) ^ (2 + 2)) * ((3506/16247223 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (2 : ℕ) := (he' 19 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have h19v : e' 19 = 2 := by omega
    rw [h3v,h19v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1148596/8594780967 : ℚ) ≤ w15Pi {3,23} e := by
  apply w15_gap_step (S := {3,23}) (δ := w15deltaB29) (γnew := (1148596/8594780967 : ℚ)) (LB := (fun p => if p = 3 then 6 else 2)) (B := (fun p => if p = 3 then 6 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (2322/3929941 : ℚ) else (3506/16247223 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2322/3929941 : ℚ); norm_num
    · show (0 : ℚ) < (3506/16247223 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,23} : Finset ℕ).erase 3 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2322/3929941 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB29_23 he'
    · have hS : ({3,23} : Finset ℕ).erase 23 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (3506/16247223 : ℚ) ≤ w15Pi {3} e'
      exact w15gapB29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1148596/8594780967 : ℚ) ≤ (2322/3929941 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((2322/3929941 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (1148596/8594780967 : ℚ) ≤ (3506/16247223 : ℚ) - (1 / (23 : ℚ) ^ (1 + 2)) * ((3506/16247223 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (1 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB29_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (12611584/31433948821 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w15deltaB29) (γnew := (12611584/31433948821 : ℚ)) (LB := (fun p => if p = 11 then 3 else 2)) (B := (fun p => if p = 11 then 2 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (1008/2146981 : ℚ) else (65776/108767989 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1008/2146981 : ℚ); norm_num
    · show (0 : ℚ) < (65776/108767989 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1008/2146981 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB29_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (65776/108767989 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB29_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (12611584/31433948821 : ℚ) ≤ (1008/2146981 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((1008/2146981 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (12611584/31433948821 : ℚ) ≤ (65776/108767989 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((65776/108767989 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he
theorem w15gapB29_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,19} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (18020896/39265244029 : ℚ) ≤ w15Pi {11,19} e := by
  apply w15_gap_step (S := {11,19}) (δ := w15deltaB29) (γnew := (18020896/39265244029 : ℚ)) (LB := (fun p => if p = 11 then 3 else 2)) (B := (fun p => if p = 11 then 2 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (1414/2681869 : ℚ) else (65776/108767989 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1414/2681869 : ℚ); norm_num
    · show (0 : ℚ) < (65776/108767989 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,19} : Finset ℕ).erase 11 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1414/2681869 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB29_19 he'
    · have hS : ({11,19} : Finset ℕ).erase 19 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (65776/108767989 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB29_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (18020896/39265244029 : ℚ) ≤ (1414/2681869 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((1414/2681869 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (18020896/39265244029 : ℚ) ≤ (65776/108767989 : ℚ) - (1 / (19 : ℚ) ^ (1 + 2)) * ((65776/108767989 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (1 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB29_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2733344/5230751471 : ℚ) ≤ w15Pi {11,23} e := by
  apply w15_gap_step (S := {11,23}) (δ := w15deltaB29) (γnew := (2733344/5230751471 : ℚ)) (LB := (fun p => if p = 11 then 3 else 2)) (B := (fun p => if p = 11 then 2 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (2322/3929941 : ℚ) else (65776/108767989 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2322/3929941 : ℚ); norm_num
    · show (0 : ℚ) < (65776/108767989 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,23} : Finset ℕ).erase 11 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2322/3929941 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB29_23 he'
    · have hS : ({11,23} : Finset ℕ).erase 23 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (65776/108767989 : ℚ) ≤ w15Pi {11} e'
      exact w15gapB29_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2733344/5230751471 : ℚ) ≤ (2322/3929941 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((2322/3929941 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (2733344/5230751471 : ℚ) ≤ (65776/108767989 : ℚ) - (1 / (23 : ℚ) ^ (1 + 2)) * ((65776/108767989 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (1 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB29_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,19} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (250912/775060141 : ℚ) ≤ w15Pi {17,19} e := by
  apply w15_gap_step (S := {17,19}) (δ := w15deltaB29) (γnew := (250912/775060141 : ℚ)) (LB := (fun p => if p = 17 then 2 else 2)) (B := (fun p => if p = 17 then 1 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (1414/2681869 : ℚ) else (1008/2146981 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1414/2681869 : ℚ); norm_num
    · show (0 : ℚ) < (1008/2146981 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,19} : Finset ℕ).erase 17 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1414/2681869 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB29_19 he'
    · have hS : ({17,19} : Finset ℕ).erase 19 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1008/2146981 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB29_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (250912/775060141 : ℚ) ≤ (1414/2681869 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((1414/2681869 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (250912/775060141 : ℚ) ≤ (1008/2146981 : ℚ) - (1 / (19 : ℚ) ^ (1 + 2)) * ((1008/2146981 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (1 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB29_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (439904/1135752949 : ℚ) ≤ w15Pi {17,23} e := by
  apply w15_gap_step (S := {17,23}) (δ := w15deltaB29) (γnew := (439904/1135752949 : ℚ)) (LB := (fun p => if p = 17 then 2 else 2)) (B := (fun p => if p = 17 then 1 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (2322/3929941 : ℚ) else (1008/2146981 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2322/3929941 : ℚ); norm_num
    · show (0 : ℚ) < (1008/2146981 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,23} : Finset ℕ).erase 17 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2322/3929941 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB29_23 he'
    · have hS : ({17,23} : Finset ℕ).erase 23 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1008/2146981 : ℚ) ≤ w15Pi {17} e'
      exact w15gapB29_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (439904/1135752949 : ℚ) ≤ (2322/3929941 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((2322/3929941 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (439904/1135752949 : ℚ) ≤ (1008/2146981 : ℚ) - (1 / (23 : ℚ) ^ (1 + 2)) * ((1008/2146981 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (1 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB29_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {19,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (631420/1418708701 : ℚ) ≤ w15Pi {19,23} e := by
  apply w15_gap_step (S := {19,23}) (δ := w15deltaB29) (γnew := (631420/1418708701 : ℚ)) (LB := (fun p => if p = 19 then 2 else 2)) (B := (fun p => if p = 19 then 1 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 19 then (2322/3929941 : ℚ) else (1414/2681869 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2322/3929941 : ℚ); norm_num
    · show (0 : ℚ) < (1414/2681869 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({19,23} : Finset ℕ).erase 19 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2322/3929941 : ℚ) ≤ w15Pi {23} e'
      exact w15gapB29_23 he'
    · have hS : ({19,23} : Finset ℕ).erase 23 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1414/2681869 : ℚ) ≤ w15Pi {19} e'
      exact w15gapB29_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w15LB_B29_19 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (631420/1418708701 : ℚ) ≤ (2322/3929941 : ℚ) - (1 / (19 : ℚ) ^ (1 + 2)) * ((2322/3929941 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (631420/1418708701 : ℚ) ≤ (1414/2681869 : ℚ) - (1 / (23 : ℚ) ^ (1 + 2)) * ((1414/2681869 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (1 : ℕ) := (he' 19 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (1 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB29_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (4640882368/756206506786797 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w15deltaB29) (γnew := (4640882368/756206506786797 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 11 then 3 else 2)) (B := (fun p => if p = 3 then 6 else if p = 11 then 4 else 2)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (12611584/31433948821 : ℚ) else if p = 11 then (57952/4695447447 : ℚ) else (11697184/79291863981 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (12611584/31433948821 : ℚ); norm_num
    · show (0 : ℚ) < (57952/4695447447 : ℚ); norm_num
    · show (0 : ℚ) < (11697184/79291863981 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (12611584/31433948821 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB29_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (57952/4695447447 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB29_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (11697184/79291863981 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB29_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4640882368/756206506786797 : ℚ) ≤ (12611584/31433948821 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((12611584/31433948821 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (4640882368/756206506786797 : ℚ) ≤ (57952/4695447447 : ℚ) - (1 / (11 : ℚ) ^ (4 + 2)) * ((57952/4695447447 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (4640882368/756206506786797 : ℚ) ≤ (11697184/79291863981 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((11697184/79291863981 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (4 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have hc11 : e' 11 = 3 ∨ e' 11 = 4 := by omega
    have h17v : e' 17 = 2 := by omega
    rcases hc11 with h11v|h11v <;> rw [h3v,h11v,h17v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,19} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1911872/1060161588783 : ℚ) ≤ w15Pi {3,11,19} e := by
  apply w15_gap_step (S := {3,11,19}) (δ := w15deltaB29) (γnew := (1911872/1060161588783 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 11 then 3 else 2)) (B := (fun p => if p = 3 then 6 else if p = 11 then 3 else 2)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (18020896/39265244029 : ℚ) else if p = 11 then (15220/217231389 : ℚ) else (11697184/79291863981 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (18020896/39265244029 : ℚ); norm_num
    · show (0 : ℚ) < (15220/217231389 : ℚ); norm_num
    · show (0 : ℚ) < (11697184/79291863981 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,19} : Finset ℕ).erase 3 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (18020896/39265244029 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB29_11_19 he'
    · have hS : ({3,11,19} : Finset ℕ).erase 11 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (15220/217231389 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB29_3_19 he'
    · have hS : ({3,11,19} : Finset ℕ).erase 19 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (11697184/79291863981 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB29_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1911872/1060161588783 : ℚ) ≤ (18020896/39265244029 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((18020896/39265244029 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (1911872/1060161588783 : ℚ) ≤ (15220/217231389 : ℚ) - (1 / (11 : ℚ) ^ (3 + 2)) * ((15220/217231389 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (1911872/1060161588783 : ℚ) ≤ (11697184/79291863981 : ℚ) - (1 / (19 : ℚ) ^ (2 + 2)) * ((11697184/79291863981 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (3 : ℕ) := (he' 11 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (2 : ℕ) := (he' 19 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have h11v : e' 11 = 3 := by omega
    have h19v : e' 19 = 2 := by omega
    rw [h3v,h11v,h19v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (249286336/3813217822359 : ℚ) ≤ w15Pi {3,11,23} e := by
  apply w15_gap_step (S := {3,11,23}) (δ := w15deltaB29) (γnew := (249286336/3813217822359 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 11 then 3 else 2)) (B := (fun p => if p = 3 then 6 else if p = 11 then 3 else 2)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (2733344/5230751471 : ℚ) else if p = 11 then (1148596/8594780967 : ℚ) else (11697184/79291863981 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2733344/5230751471 : ℚ); norm_num
    · show (0 : ℚ) < (1148596/8594780967 : ℚ); norm_num
    · show (0 : ℚ) < (11697184/79291863981 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,23} : Finset ℕ).erase 3 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2733344/5230751471 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB29_11_23 he'
    · have hS : ({3,11,23} : Finset ℕ).erase 11 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1148596/8594780967 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB29_3_23 he'
    · have hS : ({3,11,23} : Finset ℕ).erase 23 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (11697184/79291863981 : ℚ) ≤ w15Pi {3,11} e'
      exact w15gapB29_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (249286336/3813217822359 : ℚ) ≤ (2733344/5230751471 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((2733344/5230751471 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (249286336/3813217822359 : ℚ) ≤ (1148596/8594780967 : ℚ) - (1 / (11 : ℚ) ^ (3 + 2)) * ((1148596/8594780967 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (249286336/3813217822359 : ℚ) ≤ (11697184/79291863981 : ℚ) - (1 / (23 : ℚ) ^ (2 + 2)) * ((11697184/79291863981 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (3 : ℕ) := (he' 11 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (2 : ℕ) := (he' 23 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have h11v : e' 11 = 3 := by omega
    have h23v : e' 23 = 2 := by omega
    rw [h3v,h11v,h23v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,19} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (16725248/3578452670997 : ℚ) ≤ w15Pi {3,17,19} e := by
  apply w15_gap_step (S := {3,17,19}) (δ := w15deltaB29) (γnew := (16725248/3578452670997 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 17 then 2 else 2)) (B := (fun p => if p = 3 then 6 else if p = 17 then 2 else 3)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (250912/775060141 : ℚ) else if p = 17 then (15220/217231389 : ℚ) else (57952/4695447447 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (250912/775060141 : ℚ); norm_num
    · show (0 : ℚ) < (15220/217231389 : ℚ); norm_num
    · show (0 : ℚ) < (57952/4695447447 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,17,19} : Finset ℕ).erase 3 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (250912/775060141 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB29_17_19 he'
    · have hS : ({3,17,19} : Finset ℕ).erase 17 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (15220/217231389 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB29_3_19 he'
    · have hS : ({3,17,19} : Finset ℕ).erase 19 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (57952/4695447447 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB29_3_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (16725248/3578452670997 : ℚ) ≤ (250912/775060141 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((250912/775060141 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (16725248/3578452670997 : ℚ) ≤ (15220/217231389 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((15220/217231389 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (16725248/3578452670997 : ℚ) ≤ (57952/4695447447 : ℚ) - (1 / (19 : ℚ) ^ (3 + 2)) * ((57952/4695447447 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (3 : ℕ) := (he' 19 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have h17v : e' 17 = 2 := by omega
    have hc19 : e' 19 = 2 ∨ e' 19 = 3 := by omega
    rcases hc19 with h19v|h19v <;> rw [h3v,h17v,h19v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (167028992/19043169695883 : ℚ) ≤ w15Pi {3,17,23} e := by
  apply w15_gap_step (S := {3,17,23}) (δ := w15deltaB29) (γnew := (167028992/19043169695883 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 17 then 2 else 2)) (B := (fun p => if p = 3 then 6 else if p = 17 then 2 else 2)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (439904/1135752949 : ℚ) else if p = 17 then (1148596/8594780967 : ℚ) else (57952/4695447447 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (439904/1135752949 : ℚ); norm_num
    · show (0 : ℚ) < (1148596/8594780967 : ℚ); norm_num
    · show (0 : ℚ) < (57952/4695447447 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,17,23} : Finset ℕ).erase 3 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (439904/1135752949 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB29_17_23 he'
    · have hS : ({3,17,23} : Finset ℕ).erase 17 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1148596/8594780967 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB29_3_23 he'
    · have hS : ({3,17,23} : Finset ℕ).erase 23 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (57952/4695447447 : ℚ) ≤ w15Pi {3,17} e'
      exact w15gapB29_3_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (167028992/19043169695883 : ℚ) ≤ (439904/1135752949 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((439904/1135752949 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (167028992/19043169695883 : ℚ) ≤ (1148596/8594780967 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((1148596/8594780967 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (167028992/19043169695883 : ℚ) ≤ (57952/4695447447 : ℚ) - (1 / (23 : ℚ) ^ (2 + 2)) * ((57952/4695447447 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (2 : ℕ) := (he' 23 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have h17v : e' 17 = 2 := by omega
    have h23v : e' 23 = 2 := by omega
    rw [h3v,h17v,h23v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,19,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (58580864/881018103321 : ℚ) ≤ w15Pi {3,19,23} e := by
  apply w15_gap_step (S := {3,19,23}) (δ := w15deltaB29) (γnew := (58580864/881018103321 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 19 then 2 else 2)) (B := (fun p => if p = 3 then 6 else if p = 19 then 2 else 2)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (631420/1418708701 : ℚ) else if p = 19 then (1148596/8594780967 : ℚ) else (15220/217231389 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (631420/1418708701 : ℚ); norm_num
    · show (0 : ℚ) < (1148596/8594780967 : ℚ); norm_num
    · show (0 : ℚ) < (15220/217231389 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,19,23} : Finset ℕ).erase 3 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (631420/1418708701 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB29_19_23 he'
    · have hS : ({3,19,23} : Finset ℕ).erase 19 = {3,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1148596/8594780967 : ℚ) ≤ w15Pi {3,23} e'
      exact w15gapB29_3_23 he'
    · have hS : ({3,19,23} : Finset ℕ).erase 23 = {3,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (15220/217231389 : ℚ) ≤ w15Pi {3,19} e'
      exact w15gapB29_3_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (58580864/881018103321 : ℚ) ≤ (631420/1418708701 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((631420/1418708701 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (58580864/881018103321 : ℚ) ≤ (1148596/8594780967 : ℚ) - (1 / (19 : ℚ) ^ (2 + 2)) * ((1148596/8594780967 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (58580864/881018103321 : ℚ) ≤ (15220/217231389 : ℚ) - (1 / (23 : ℚ) ^ (2 + 2)) * ((15220/217231389 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (2 : ℕ) := (he' 19 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (2 : ℕ) := (he' 23 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have h19v : e' 19 = 2 := by omega
    have h23v : e' 23 = 2 := by omega
    rw [h3v,h19v,h23v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,19} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2898813184/11347655524381 : ℚ) ≤ w15Pi {11,17,19} e := by
  apply w15_gap_step (S := {11,17,19}) (δ := w15deltaB29) (γnew := (2898813184/11347655524381 : ℚ)) (LB := (fun p => if p = 11 then 3 else if p = 17 then 2 else 2)) (B := (fun p => if p = 11 then 2 else if p = 17 then 1 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (250912/775060141 : ℚ) else if p = 17 then (18020896/39265244029 : ℚ) else (12611584/31433948821 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (250912/775060141 : ℚ); norm_num
    · show (0 : ℚ) < (18020896/39265244029 : ℚ); norm_num
    · show (0 : ℚ) < (12611584/31433948821 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,19} : Finset ℕ).erase 11 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (250912/775060141 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB29_17_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 17 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (18020896/39265244029 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB29_11_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 19 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (12611584/31433948821 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB29_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2898813184/11347655524381 : ℚ) ≤ (250912/775060141 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((250912/775060141 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (2898813184/11347655524381 : ℚ) ≤ (18020896/39265244029 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((18020896/39265244029 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (2898813184/11347655524381 : ℚ) ≤ (12611584/31433948821 : ℚ) - (1 / (19 : ℚ) ^ (1 + 2)) * ((12611584/31433948821 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (1 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he
theorem w15gapB29_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (482291456/1511687175119 : ℚ) ≤ w15Pi {11,17,23} e := by
  apply w15_gap_step (S := {11,17,23}) (δ := w15deltaB29) (γnew := (482291456/1511687175119 : ℚ)) (LB := (fun p => if p = 11 then 3 else if p = 17 then 2 else 2)) (B := (fun p => if p = 11 then 2 else if p = 17 then 1 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (439904/1135752949 : ℚ) else if p = 17 then (2733344/5230751471 : ℚ) else (12611584/31433948821 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (439904/1135752949 : ℚ); norm_num
    · show (0 : ℚ) < (2733344/5230751471 : ℚ); norm_num
    · show (0 : ℚ) < (12611584/31433948821 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,23} : Finset ℕ).erase 11 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (439904/1135752949 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB29_17_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 17 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2733344/5230751471 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB29_11_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 23 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (12611584/31433948821 : ℚ) ≤ w15Pi {11,17} e'
      exact w15gapB29_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (482291456/1511687175119 : ℚ) ≤ (439904/1135752949 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((439904/1135752949 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (482291456/1511687175119 : ℚ) ≤ (2733344/5230751471 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((2733344/5230751471 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (482291456/1511687175119 : ℚ) ≤ (12611584/31433948821 : ℚ) - (1 / (23 : ℚ) ^ (1 + 2)) * ((12611584/31433948821 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (1 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB29_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,19,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (711475904/1888301281031 : ℚ) ≤ w15Pi {11,19,23} e := by
  apply w15_gap_step (S := {11,19,23}) (δ := w15deltaB29) (γnew := (711475904/1888301281031 : ℚ)) (LB := (fun p => if p = 11 then 3 else if p = 19 then 2 else 2)) (B := (fun p => if p = 11 then 2 else if p = 19 then 1 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (631420/1418708701 : ℚ) else if p = 19 then (2733344/5230751471 : ℚ) else (18020896/39265244029 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (631420/1418708701 : ℚ); norm_num
    · show (0 : ℚ) < (2733344/5230751471 : ℚ); norm_num
    · show (0 : ℚ) < (18020896/39265244029 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,19,23} : Finset ℕ).erase 11 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (631420/1418708701 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB29_19_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 19 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2733344/5230751471 : ℚ) ≤ w15Pi {11,23} e'
      exact w15gapB29_11_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 23 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (18020896/39265244029 : ℚ) ≤ w15Pi {11,19} e'
      exact w15gapB29_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (711475904/1888301281031 : ℚ) ≤ (631420/1418708701 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((631420/1418708701 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (711475904/1888301281031 : ℚ) ≤ (2733344/5230751471 : ℚ) - (1 / (19 : ℚ) ^ (1 + 2)) * ((2733344/5230751471 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (711475904/1888301281031 : ℚ) ≤ (18020896/39265244029 : ℚ) - (1 / (23 : ℚ) ^ (1 + 2)) * ((18020896/39265244029 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (1 : ℕ) := (he' 19 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (1 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB29_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {17,19,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (99045952/410006814589 : ℚ) ≤ w15Pi {17,19,23} e := by
  apply w15_gap_step (S := {17,19,23}) (δ := w15deltaB29) (γnew := (99045952/410006814589 : ℚ)) (LB := (fun p => if p = 17 then 2 else if p = 19 then 2 else 2)) (B := (fun p => if p = 17 then 1 else if p = 19 then 1 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 17 then (631420/1418708701 : ℚ) else if p = 19 then (439904/1135752949 : ℚ) else (250912/775060141 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (631420/1418708701 : ℚ); norm_num
    · show (0 : ℚ) < (439904/1135752949 : ℚ); norm_num
    · show (0 : ℚ) < (250912/775060141 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({17,19,23} : Finset ℕ).erase 17 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (631420/1418708701 : ℚ) ≤ w15Pi {19,23} e'
      exact w15gapB29_19_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 19 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (439904/1135752949 : ℚ) ≤ w15Pi {17,23} e'
      exact w15gapB29_17_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 23 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (250912/775060141 : ℚ) ≤ w15Pi {17,19} e'
      exact w15gapB29_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (99045952/410006814589 : ℚ) ≤ (631420/1418708701 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((631420/1418708701 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (99045952/410006814589 : ℚ) ≤ (439904/1135752949 : ℚ) - (1 / (19 : ℚ) ^ (1 + 2)) * ((439904/1135752949 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (99045952/410006814589 : ℚ) ≤ (250912/775060141 : ℚ) - (1 / (23 : ℚ) ^ (1 + 2)) * ((250912/775060141 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (1 : ℕ) := (he' 19 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (1 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he
theorem w15gapB29_3_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17,19} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17,19} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (97360874752/88545756056744943 : ℚ) ≤ w15Pi {3,11,17,19} e := by
  apply w15_gap_step (S := {3,11,17,19}) (δ := w15deltaB29) (γnew := (97360874752/88545756056744943 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 11 then 3 else if p = 17 then 2 else 2)) (B := (fun p => if p = 3 then 7 else if p = 11 then 4 else if p = 17 then 3 else 3)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (2898813184/11347655524381 : ℚ) else if p = 11 then (16725248/3578452670997 : ℚ) else if p = 17 then (1911872/1060161588783 : ℚ) else (4640882368/756206506786797 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (2898813184/11347655524381 : ℚ); norm_num
    · show (0 : ℚ) < (16725248/3578452670997 : ℚ); norm_num
    · show (0 : ℚ) < (1911872/1060161588783 : ℚ); norm_num
    · show (0 : ℚ) < (4640882368/756206506786797 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,17,19} : Finset ℕ).erase 3 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2898813184/11347655524381 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w15gapB29_11_17_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 11 = {3,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (16725248/3578452670997 : ℚ) ≤ w15Pi {3,17,19} e'
      exact w15gapB29_3_17_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 17 = {3,11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1911872/1060161588783 : ℚ) ≤ w15Pi {3,11,19} e'
      exact w15gapB29_3_11_19 he'
    · have hS : ({3,11,17,19} : Finset ℕ).erase 19 = {3,11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (4640882368/756206506786797 : ℚ) ≤ w15Pi {3,11,17} e'
      exact w15gapB29_3_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (97360874752/88545756056744943 : ℚ) ≤ (2898813184/11347655524381 : ℚ) - (1 / (3 : ℚ) ^ (7 + 2)) * ((2898813184/11347655524381 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (97360874752/88545756056744943 : ℚ) ≤ (16725248/3578452670997 : ℚ) - (1 / (11 : ℚ) ^ (4 + 2)) * ((16725248/3578452670997 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (97360874752/88545756056744943 : ℚ) ≤ (1911872/1060161588783 : ℚ) - (1 / (17 : ℚ) ^ (3 + 2)) * ((1911872/1060161588783 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (97360874752/88545756056744943 : ℚ) ≤ (4640882368/756206506786797 : ℚ) - (1 / (19 : ℚ) ^ (3 + 2)) * ((4640882368/756206506786797 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (7 : ℕ) := (he' 3 (by decide)).2
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (4 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (3 : ℕ) := (he' 17 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (3 : ℕ) := (he' 19 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 6 ∨ e' 3 = 7 := by omega
    have hc11 : e' 11 = 3 ∨ e' 11 = 4 := by omega
    have hc17 : e' 17 = 2 ∨ e' 17 = 3 := by omega
    have hc19 : e' 19 = 2 ∨ e' 19 = 3 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc11 with h11v|h11v <;> rcases hc17 with h17v|h17v <;> rcases hc19 with h19v|h19v <;> rw [h3v,h11v,h17v,h19v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,17,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (715424204032/278811047517423003 : ℚ) ≤ w15Pi {3,11,17,23} e := by
  apply w15_gap_step (S := {3,11,17,23}) (δ := w15deltaB29) (γnew := (715424204032/278811047517423003 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 11 then 3 else if p = 17 then 2 else 2)) (B := (fun p => if p = 3 then 6 else if p = 11 then 4 else if p = 17 then 2 else 3)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (482291456/1511687175119 : ℚ) else if p = 11 then (167028992/19043169695883 : ℚ) else if p = 17 then (249286336/3813217822359 : ℚ) else (4640882368/756206506786797 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (482291456/1511687175119 : ℚ); norm_num
    · show (0 : ℚ) < (167028992/19043169695883 : ℚ); norm_num
    · show (0 : ℚ) < (249286336/3813217822359 : ℚ); norm_num
    · show (0 : ℚ) < (4640882368/756206506786797 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,17,23} : Finset ℕ).erase 3 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (482291456/1511687175119 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w15gapB29_11_17_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 11 = {3,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (167028992/19043169695883 : ℚ) ≤ w15Pi {3,17,23} e'
      exact w15gapB29_3_17_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 17 = {3,11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (249286336/3813217822359 : ℚ) ≤ w15Pi {3,11,23} e'
      exact w15gapB29_3_11_23 he'
    · have hS : ({3,11,17,23} : Finset ℕ).erase 23 = {3,11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,17} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (4640882368/756206506786797 : ℚ) ≤ w15Pi {3,11,17} e'
      exact w15gapB29_3_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (715424204032/278811047517423003 : ℚ) ≤ (482291456/1511687175119 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((482291456/1511687175119 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (715424204032/278811047517423003 : ℚ) ≤ (167028992/19043169695883 : ℚ) - (1 / (11 : ℚ) ^ (4 + 2)) * ((167028992/19043169695883 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (715424204032/278811047517423003 : ℚ) ≤ (249286336/3813217822359 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((249286336/3813217822359 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (715424204032/278811047517423003 : ℚ) ≤ (4640882368/756206506786797 : ℚ) - (1 / (23 : ℚ) ^ (3 + 2)) * ((4640882368/756206506786797 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (4 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (3 : ℕ) := (he' 23 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have hc11 : e' 11 = 3 ∨ e' 11 = 4 := by omega
    have h17v : e' 17 = 2 := by omega
    have hc23 : e' 23 = 2 ∨ e' 23 = 3 := by omega
    rcases hc11 with h11v|h11v <;> rcases hc23 with h23v|h23v <;> rw [h3v,h11v,h17v,h23v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,11,19,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (44450648192/26970607196965773 : ℚ) ≤ w15Pi {3,11,19,23} e := by
  apply w15_gap_step (S := {3,11,19,23}) (δ := w15deltaB29) (γnew := (44450648192/26970607196965773 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 11 then 3 else if p = 19 then 2 else 2)) (B := (fun p => if p = 3 then 6 else if p = 11 then 3 else if p = 19 then 2 else 3)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (711475904/1888301281031 : ℚ) else if p = 11 then (58580864/881018103321 : ℚ) else if p = 19 then (249286336/3813217822359 : ℚ) else (1911872/1060161588783 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (711475904/1888301281031 : ℚ); norm_num
    · show (0 : ℚ) < (58580864/881018103321 : ℚ); norm_num
    · show (0 : ℚ) < (249286336/3813217822359 : ℚ); norm_num
    · show (0 : ℚ) < (1911872/1060161588783 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,11,19,23} : Finset ℕ).erase 3 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (711475904/1888301281031 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w15gapB29_11_19_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 11 = {3,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (58580864/881018103321 : ℚ) ≤ w15Pi {3,19,23} e'
      exact w15gapB29_3_19_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 19 = {3,11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (249286336/3813217822359 : ℚ) ≤ w15Pi {3,11,23} e'
      exact w15gapB29_3_11_23 he'
    · have hS : ({3,11,19,23} : Finset ℕ).erase 23 = {3,11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (1911872/1060161588783 : ℚ) ≤ w15Pi {3,11,19} e'
      exact w15gapB29_3_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (44450648192/26970607196965773 : ℚ) ≤ (711475904/1888301281031 : ℚ) - (1 / (3 : ℚ) ^ (6 + 2)) * ((711475904/1888301281031 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (44450648192/26970607196965773 : ℚ) ≤ (58580864/881018103321 : ℚ) - (1 / (11 : ℚ) ^ (3 + 2)) * ((58580864/881018103321 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (44450648192/26970607196965773 : ℚ) ≤ (249286336/3813217822359 : ℚ) - (1 / (19 : ℚ) ^ (2 + 2)) * ((249286336/3813217822359 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (44450648192/26970607196965773 : ℚ) ≤ (1911872/1060161588783 : ℚ) - (1 / (23 : ℚ) ^ (3 + 2)) * ((1911872/1060161588783 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (6 : ℕ) := (he' 3 (by decide)).2
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (3 : ℕ) := (he' 11 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (2 : ℕ) := (he' 19 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (3 : ℕ) := (he' 23 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 6 := by omega
    have h11v : e' 11 = 3 := by omega
    have h19v : e' 19 = 2 := by omega
    have hc23 : e' 23 = 2 ∨ e' 23 = 3 := by omega
    rcases hc23 with h23v|h23v <;> rw [h3v,h11v,h19v,h23v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_3_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {3,17,19,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (16005060352/14513011216006833 : ℚ) ≤ w15Pi {3,17,19,23} e := by
  apply w15_gap_step (S := {3,17,19,23}) (δ := w15deltaB29) (γnew := (16005060352/14513011216006833 : ℚ)) (LB := (fun p => if p = 3 then 6 else if p = 17 then 2 else if p = 19 then 2 else 2)) (B := (fun p => if p = 3 then 7 else if p = 17 then 2 else if p = 19 then 3 else 3)) (vmin := w15vminB) (γsub := (fun p => if p = 3 then (99045952/410006814589 : ℚ) else if p = 17 then (58580864/881018103321 : ℚ) else if p = 19 then (167028992/19043169695883 : ℚ) else (16725248/3578452670997 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (99045952/410006814589 : ℚ); norm_num
    · show (0 : ℚ) < (58580864/881018103321 : ℚ); norm_num
    · show (0 : ℚ) < (167028992/19043169695883 : ℚ); norm_num
    · show (0 : ℚ) < (16725248/3578452670997 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({3,17,19,23} : Finset ℕ).erase 3 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (99045952/410006814589 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w15gapB29_17_19_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 17 = {3,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,19,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (58580864/881018103321 : ℚ) ≤ w15Pi {3,19,23} e'
      exact w15gapB29_3_19_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 19 = {3,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (167028992/19043169695883 : ℚ) ≤ w15Pi {3,17,23} e'
      exact w15gapB29_3_17_23 he'
    · have hS : ({3,17,19,23} : Finset ℕ).erase 23 = {3,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (16725248/3578452670997 : ℚ) ≤ w15Pi {3,17,19} e'
      exact w15gapB29_3_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B29_3 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (16005060352/14513011216006833 : ℚ) ≤ (99045952/410006814589 : ℚ) - (1 / (3 : ℚ) ^ (7 + 2)) * ((99045952/410006814589 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (16005060352/14513011216006833 : ℚ) ≤ (58580864/881018103321 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((58580864/881018103321 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (16005060352/14513011216006833 : ℚ) ≤ (167028992/19043169695883 : ℚ) - (1 / (19 : ℚ) ^ (3 + 2)) * ((167028992/19043169695883 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (16005060352/14513011216006833 : ℚ) ≤ (16725248/3578452670997 : ℚ) - (1 / (23 : ℚ) ^ (3 + 2)) * ((16725248/3578452670997 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h3L : (6 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (7 : ℕ) := (he' 3 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (3 : ℕ) := (he' 19 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (3 : ℕ) := (he' 23 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 6 ∨ e' 3 = 7 := by omega
    have h17v : e' 17 = 2 := by omega
    have hc19 : e' 19 = 2 ∨ e' 19 = 3 := by omega
    have hc23 : e' 23 = 2 ∨ e' 23 = 3 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc19 with h19v|h19v <;> rcases hc23 with h23v|h23v <;> rw [h3v,h17v,h19v,h23v] <;> norm_num [w15deltaB29]
  · exact he
theorem w15gapB29_11_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19,23} : Finset ℕ), w15vminB p ≤ e p) :
    w15Pi {11,17,19,23} e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (94572897536/545719070217959 : ℚ) ≤ w15Pi {11,17,19,23} e := by
  apply w15_gap_step (S := {11,17,19,23}) (δ := w15deltaB29) (γnew := (94572897536/545719070217959 : ℚ)) (LB := (fun p => if p = 11 then 3 else if p = 17 then 2 else if p = 19 then 2 else 2)) (B := (fun p => if p = 11 then 2 else if p = 17 then 2 else if p = 19 then 1 else 1)) (vmin := w15vminB) (γsub := (fun p => if p = 11 then (99045952/410006814589 : ℚ) else if p = 17 then (711475904/1888301281031 : ℚ) else if p = 19 then (482291456/1511687175119 : ℚ) else (2898813184/11347655524381 : ℚ)))
  · norm_num [w15deltaB29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (99045952/410006814589 : ℚ); norm_num
    · show (0 : ℚ) < (711475904/1888301281031 : ℚ); norm_num
    · show (0 : ℚ) < (482291456/1511687175119 : ℚ); norm_num
    · show (0 : ℚ) < (2898813184/11347655524381 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({11,17,19,23} : Finset ℕ).erase 11 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (99045952/410006814589 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w15gapB29_17_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 17 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (711475904/1888301281031 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w15gapB29_11_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 19 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (482291456/1511687175119 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w15gapB29_11_17_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 23 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (2898813184/11347655524381 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w15gapB29_11_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w15LB_B29_11 hv1 hv2
    · exact w15LB_B29_17 hv1 hv2
    · exact w15LB_B29_19 hv1 hv2
    · exact w15LB_B29_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (94572897536/545719070217959 : ℚ) ≤ (99045952/410006814589 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((99045952/410006814589 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (94572897536/545719070217959 : ℚ) ≤ (711475904/1888301281031 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((711475904/1888301281031 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (94572897536/545719070217959 : ℚ) ≤ (482291456/1511687175119 : ℚ) - (1 / (19 : ℚ) ^ (1 + 2)) * ((482291456/1511687175119 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
    · show (94572897536/545719070217959 : ℚ) ≤ (2898813184/11347655524381 : ℚ) - (1 / (23 : ℚ) ^ (1 + 2)) * ((2898813184/11347655524381 : ℚ) + (1 - w15deltaB29)); norm_num [w15deltaB29]
  · intro e' he'
    have h11L : (3 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (2 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    have h19L : (2 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (1 : ℕ) := (he' 19 (by decide)).2
    have h23L : (2 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (1 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w15capgapA5_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (5636160/41368327 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA5_11_13_17 he
theorem w15capgapA5_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (467136/3760757 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA5_7_13_17 he
theorem w15capgapA5_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (2715840/22275253 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA5_7_11_17 he
theorem w15capgapA5_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA5 ∨ 1 - w15deltaA5 + (290880/2433431 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA5_7_11_13 he
theorem w15capgapA19_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (735264/41368327 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA19_11_13_17 he
theorem w15capgapA19_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (21600/3760757 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA19_7_13_17 he
theorem w15capgapA19_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (76896/22275253 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA19_7_11_17 he
theorem w15capgapA19_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA19 ∨ 1 - w15deltaA19 + (2592/2433431 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA19_7_11_13 he
theorem w15capgapA23_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (385200/41368327 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA23_11_13_17 he
theorem w15capgapA23_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (28944/63932869 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA23_7_13_17 he
theorem w15capgapA23_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (81360/35003969 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA23_7_11_17 he
theorem w15capgapA23_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA23 ∨ 1 - w15deltaA23 + (172080/294445151 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA23_7_11_13 he
theorem w15capgapA29_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (35136/41368327 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA29_11_13_17 he
theorem w15capgapA29_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (161856/26325299 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA29_7_13_17 he
theorem w15capgapA29_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (595008/155926771 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA29_7_11_17 he
theorem w15capgapA29_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA29 ∨ 1 - w15deltaA29 + (23616/17034017 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA29_7_11_13 he
theorem w15capgapA31_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (1367460/703261559 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA31_11_13_17 he
theorem w15capgapA31_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (106164/26325299 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA31_7_13_17 he
theorem w15capgapA31_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (265140/155926771 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA31_7_11_17 he
theorem w15capgapA31_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA31 ∨ 1 - w15deltaA31 + (206820/119238119 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA31_7_11_13 he
theorem w15capgapA37_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (10082880/8645980343 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA37_11_13_17 he
theorem w15capgapA37_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (5244480/3501264767 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA37_7_13_17 he
theorem w15capgapA37_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (85371840/856193899561 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA37_7_11_17 he
theorem w15capgapA37_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA37 ∨ 1 - w15deltaA37 + (4207680/54696228587 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA37_7_11_13 he
theorem w15capgapA41_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (107357760/18495075740141 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA41_11_13_17 he
theorem w15capgapA41_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (4562496/2395602209 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA41_7_13_17 he
theorem w15capgapA41_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (10405440/315439857733 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA41_7_11_17 he
theorem w15capgapA41_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA41 ∨ 1 - w15deltaA41 + (19722240/3721779408347 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA41_7_11_13 he
theorem w15capgapA43_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (5857440/7735877149 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA43_11_13_17 he
theorem w15capgapA43_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (21227616/26351624299 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA43_7_13_17 he
theorem w15capgapA43_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (125280/245027783 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA43_7_11_17 he
theorem w15capgapA43_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA43 ∨ 1 - w15deltaA43 + (102240/187374187 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA43_7_11_13 he
theorem w15capgapA47_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (6140520/5915670761 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA47_11_13_17 he
theorem w15capgapA47_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (22999320/16769215463 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA47_7_13_17 he
theorem w15capgapA47_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (1846440/1715194481 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA47_7_11_17 he
theorem w15capgapA47_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA47 ∨ 1 - w15deltaA47 + (3853800/2435864431 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA47_7_11_13 he
theorem w15capgapA53_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (195114560/100566402937 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA53_11_13_17 he
theorem w15capgapA53_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (873280/4448975531 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA53_7_13_17 he
theorem w15capgapA53_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (52313920/320741367947 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA53_7_11_17 he
theorem w15capgapA53_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA53 ∨ 1 - w15deltaA53 + (115341760/348328613633 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA53_7_11_13 he
theorem w15capgapA59_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (6002208/100566402937 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA59_11_13_17 he
theorem w15capgapA59_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (112401504/285076662871 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA59_7_13_17 he
theorem w15capgapA59_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (2866848/29158306177 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA59_7_11_17 he
theorem w15capgapA59_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA59 ∨ 1 - w15deltaA59 + (24295536/119357357119 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA59_7_11_13 he
theorem w15capgapA61_7 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 7, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 7) e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (5062409280/40528260383611 : ℚ) ≤ w15Pi (w15VA.erase 7) e := by
  have hS : w15VA.erase 7 = {11,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA61_11_13_17 he
theorem w15capgapA61_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 11, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 11) e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (5970836160/150235401333017 : ℚ) ≤ w15Pi (w15VA.erase 11) e := by
  have hS : w15VA.erase 11 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA61_7_13_17 he
theorem w15capgapA61_13 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 13, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 13) e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (10804155840/107564991486953 : ℚ) ≤ w15Pi (w15VA.erase 13) e := by
  have hS : w15VA.erase 13 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w15gapA61_7_11_17 he
theorem w15capgapA61_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VA.erase 17, w15vminA i ≤ e i) :
    w15Pi (w15VA.erase 17) e ≤ 1 - w15deltaA61 ∨ 1 - w15deltaA61 + (20371677120/447709446553369 : ℚ) ≤ w15Pi (w15VA.erase 17) e := by
  have hS : w15VA.erase 17 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w15gapA61_7_11_13 he

theorem w15capgapB5_3 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 3, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 3) e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (74195200/607090451 : ℚ) ≤ w15Pi (w15VB.erase 3) e := by
  have hS : w15VB.erase 3 = {11,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB5_11_17_19_23 he
theorem w15capgapB5_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 11, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 11) e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (6521600/55190041 : ℚ) ≤ w15Pi (w15VB.erase 11) e := by
  have hS : w15VB.erase 11 = {3,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB5_3_17_19_23 he
theorem w15capgapB5_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 17, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 17) e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (4051200/35711203 : ℚ) ≤ w15Pi (w15VB.erase 17) e := by
  have hS : w15VB.erase 17 = {3,11,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB5_3_11_19_23 he
theorem w15capgapB5_19 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 19, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 19) e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (3603200/31952129 : ℚ) ≤ w15Pi (w15VB.erase 19) e := by
  have hS : w15VB.erase 19 = {3,11,17,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB5_3_11_17_23 he
theorem w15capgapB5_23 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 23, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 23) e ≤ 1 - w15deltaB5 ∨ 1 - w15deltaB5 + (32492800/290347607 : ℚ) ≤ w15Pi (w15VB.erase 23) e := by
  have hS : w15VB.erase 23 = {3,11,17,19} := by decide
  rw [hS] at he ⊢
  exact w15gapB5_3_11_17_19 he
theorem w15capgapB7_3 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 3, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 3) e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (48045120/607090451 : ℚ) ≤ w15Pi (w15VB.erase 3) e := by
  have hS : w15VB.erase 3 = {11,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB7_11_17_19_23 he
theorem w15capgapB7_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 11, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 11) e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (4144320/55190041 : ℚ) ≤ w15Pi (w15VB.erase 11) e := by
  have hS : w15VB.erase 11 = {3,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB7_3_17_19_23 he
theorem w15capgapB7_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 17, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 17) e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2512960/35711203 : ℚ) ≤ w15Pi (w15VB.erase 17) e := by
  have hS : w15VB.erase 17 = {3,11,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB7_3_11_19_23 he
theorem w15capgapB7_19 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 19, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 19) e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (2226880/31952129 : ℚ) ≤ w15Pi (w15VB.erase 19) e := by
  have hS : w15VB.erase 19 = {3,11,17,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB7_3_11_17_23 he
theorem w15capgapB7_23 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 23, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 23) e ≤ 1 - w15deltaB7 ∨ 1 - w15deltaB7 + (19986240/290347607 : ℚ) ≤ w15Pi (w15VB.erase 23) e := by
  have hS : w15VB.erase 23 = {3,11,17,19} := by decide
  rw [hS] at he ⊢
  exact w15gapB7_3_11_17_19 he
theorem w15capgapB13_3 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 3, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 3) e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (100965120/4249633157 : ℚ) ≤ w15Pi (w15VB.erase 3) e := by
  have hS : w15VB.erase 3 = {11,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB13_11_17_19_23 he
theorem w15capgapB13_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 11, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 11) e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (7614720/386330287 : ℚ) ≤ w15Pi (w15VB.erase 11) e := by
  have hS : w15VB.erase 11 = {3,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB13_3_17_19_23 he
theorem w15capgapB13_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 17, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 17) e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3746560/249978421 : ℚ) ≤ w15Pi (w15VB.erase 17) e := by
  have hS : w15VB.erase 17 = {3,11,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB13_3_11_19_23 he
theorem w15capgapB13_19 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 19, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 19) e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (3201280/223664903 : ℚ) ≤ w15Pi (w15VB.erase 19) e := by
  have hS : w15VB.erase 19 = {3,11,17,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB13_3_11_17_23 he
theorem w15capgapB13_23 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 23, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 23) e ≤ 1 - w15deltaB13 ∨ 1 - w15deltaB13 + (27344640/2032433249 : ℚ) ≤ w15Pi (w15VB.erase 23) e := by
  have hS : w15VB.erase 23 = {3,11,17,19} := by decide
  rw [hS] at he ⊢
  exact w15gapB13_3_11_17_19 he
theorem w15capgapB29_3 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 3, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 3) e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (94572897536/545719070217959 : ℚ) ≤ w15Pi (w15VB.erase 3) e := by
  have hS : w15VB.erase 3 = {11,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB29_11_17_19_23 he
theorem w15capgapB29_11 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 11, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 11) e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (16005060352/14513011216006833 : ℚ) ≤ w15Pi (w15VB.erase 11) e := by
  have hS : w15VB.erase 11 = {3,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB29_3_17_19_23 he
theorem w15capgapB29_17 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 17, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 17) e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (44450648192/26970607196965773 : ℚ) ≤ w15Pi (w15VB.erase 17) e := by
  have hS : w15VB.erase 17 = {3,11,19,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB29_3_11_19_23 he
theorem w15capgapB29_19 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 19, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 19) e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (715424204032/278811047517423003 : ℚ) ≤ w15Pi (w15VB.erase 19) e := by
  have hS : w15VB.erase 19 = {3,11,17,23} := by decide
  rw [hS] at he ⊢
  exact w15gapB29_3_11_17_23 he
theorem w15capgapB29_23 {e : ℕ → ℕ} (he : ∀ i ∈ w15VB.erase 23, w15vminB i ≤ e i) :
    w15Pi (w15VB.erase 23) e ≤ 1 - w15deltaB29 ∨ 1 - w15deltaB29 + (97360874752/88545756056744943 : ℚ) ≤ w15Pi (w15VB.erase 23) e := by
  have hS : w15VB.erase 23 = {3,11,17,19} := by decide
  rw [hS] at he ⊢
  exact w15gapB29_3_11_17_19 he

def w15CheckA5 : Bool := (List.range' 1 0).all fun a => (List.range' 1 0).all fun b => (List.range' 1 0).all fun c => (List.range' 1 0).all fun d => decide ((5 + 1) * w15SA a b c d ≤ 2 * 5 * w15MA a b c d) || decide (26 + 2 * 5 * w15MA a b c d < (5 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA5_true : w15CheckA5 = true := by decide
theorem w15_gridA5 {a b c d : ℕ} (ha : a ∈ List.range' 1 0) (hb : b ∈ List.range' 1 0) (hc : c ∈ List.range' 1 0) (hd : d ∈ List.range' 1 0) : (5 + 1) * w15SA a b c d ≤ 2 * 5 * w15MA a b c d ∨ 26 + 2 * 5 * w15MA a b c d < (5 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA5_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA19 : Bool := (List.range' 1 1).all fun a => (List.range' 1 1).all fun b => (List.range' 1 1).all fun c => (List.range' 1 1).all fun d => decide ((19 + 1) * w15SA a b c d ≤ 2 * 19 * w15MA a b c d) || decide (26 + 2 * 19 * w15MA a b c d < (19 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA19_true : w15CheckA19 = true := by decide
theorem w15_gridA19 {a b c d : ℕ} (ha : a ∈ List.range' 1 1) (hb : b ∈ List.range' 1 1) (hc : c ∈ List.range' 1 1) (hd : d ∈ List.range' 1 1) : (19 + 1) * w15SA a b c d ≤ 2 * 19 * w15MA a b c d ∨ 26 + 2 * 19 * w15MA a b c d < (19 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA19_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA23 : Bool := (List.range' 1 1).all fun a => (List.range' 1 2).all fun b => (List.range' 1 1).all fun c => (List.range' 1 1).all fun d => decide ((23 + 1) * w15SA a b c d ≤ 2 * 23 * w15MA a b c d) || decide (26 + 2 * 23 * w15MA a b c d < (23 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA23_true : w15CheckA23 = true := by decide
theorem w15_gridA23 {a b c d : ℕ} (ha : a ∈ List.range' 1 1) (hb : b ∈ List.range' 1 2) (hc : c ∈ List.range' 1 1) (hd : d ∈ List.range' 1 1) : (23 + 1) * w15SA a b c d ≤ 2 * 23 * w15MA a b c d ∨ 26 + 2 * 23 * w15MA a b c d < (23 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA23_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA29 : Bool := (List.range' 2 1).all fun a => (List.range' 1 1).all fun b => (List.range' 1 1).all fun c => (List.range' 1 1).all fun d => decide ((29 + 1) * w15SA a b c d ≤ 2 * 29 * w15MA a b c d) || decide (26 + 2 * 29 * w15MA a b c d < (29 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA29_true : w15CheckA29 = true := by decide
theorem w15_gridA29 {a b c d : ℕ} (ha : a ∈ List.range' 2 1) (hb : b ∈ List.range' 1 1) (hc : c ∈ List.range' 1 1) (hd : d ∈ List.range' 1 1) : (29 + 1) * w15SA a b c d ≤ 2 * 29 * w15MA a b c d ∨ 26 + 2 * 29 * w15MA a b c d < (29 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA29_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA31 : Bool := (List.range' 2 1).all fun a => (List.range' 1 1).all fun b => (List.range' 1 1).all fun c => (List.range' 1 1).all fun d => decide ((31 + 1) * w15SA a b c d ≤ 2 * 31 * w15MA a b c d) || decide (26 + 2 * 31 * w15MA a b c d < (31 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA31_true : w15CheckA31 = true := by decide
theorem w15_gridA31 {a b c d : ℕ} (ha : a ∈ List.range' 2 1) (hb : b ∈ List.range' 1 1) (hc : c ∈ List.range' 1 1) (hd : d ∈ List.range' 1 1) : (31 + 1) * w15SA a b c d ≤ 2 * 31 * w15MA a b c d ∨ 26 + 2 * 31 * w15MA a b c d < (31 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA31_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA37 : Bool := (List.range' 2 1).all fun a => (List.range' 1 1).all fun b => (List.range' 1 2).all fun c => (List.range' 1 2).all fun d => decide ((37 + 1) * w15SA a b c d ≤ 2 * 37 * w15MA a b c d) || decide (26 + 2 * 37 * w15MA a b c d < (37 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA37_true : w15CheckA37 = true := by decide
theorem w15_gridA37 {a b c d : ℕ} (ha : a ∈ List.range' 2 1) (hb : b ∈ List.range' 1 1) (hc : c ∈ List.range' 1 2) (hd : d ∈ List.range' 1 2) : (37 + 1) * w15SA a b c d ≤ 2 * 37 * w15MA a b c d ∨ 26 + 2 * 37 * w15MA a b c d < (37 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA37_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA41 : Bool := (List.range' 2 4).all fun a => (List.range' 1 1).all fun b => (List.range' 1 3).all fun c => (List.range' 1 3).all fun d => decide ((41 + 1) * w15SA a b c d ≤ 2 * 41 * w15MA a b c d) || decide (26 + 2 * 41 * w15MA a b c d < (41 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA41_true : w15CheckA41 = true := by decide
theorem w15_gridA41 {a b c d : ℕ} (ha : a ∈ List.range' 2 4) (hb : b ∈ List.range' 1 1) (hc : c ∈ List.range' 1 3) (hd : d ∈ List.range' 1 3) : (41 + 1) * w15SA a b c d ≤ 2 * 41 * w15MA a b c d ∨ 26 + 2 * 41 * w15MA a b c d < (41 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA41_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA43 : Bool := (List.range' 2 1).all fun a => (List.range' 2 0).all fun b => (List.range' 1 1).all fun c => (List.range' 1 1).all fun d => decide ((43 + 1) * w15SA a b c d ≤ 2 * 43 * w15MA a b c d) || decide (26 + 2 * 43 * w15MA a b c d < (43 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA43_true : w15CheckA43 = true := by decide
theorem w15_gridA43 {a b c d : ℕ} (ha : a ∈ List.range' 2 1) (hb : b ∈ List.range' 2 0) (hc : c ∈ List.range' 1 1) (hd : d ∈ List.range' 1 1) : (43 + 1) * w15SA a b c d ≤ 2 * 43 * w15MA a b c d ∨ 26 + 2 * 43 * w15MA a b c d < (43 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA43_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA47 : Bool := (List.range' 2 1).all fun a => (List.range' 2 0).all fun b => (List.range' 2 0).all fun c => (List.range' 1 1).all fun d => decide ((47 + 1) * w15SA a b c d ≤ 2 * 47 * w15MA a b c d) || decide (26 + 2 * 47 * w15MA a b c d < (47 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA47_true : w15CheckA47 = true := by decide
theorem w15_gridA47 {a b c d : ℕ} (ha : a ∈ List.range' 2 1) (hb : b ∈ List.range' 2 0) (hc : c ∈ List.range' 2 0) (hd : d ∈ List.range' 1 1) : (47 + 1) * w15SA a b c d ≤ 2 * 47 * w15MA a b c d ∨ 26 + 2 * 47 * w15MA a b c d < (47 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA47_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA53 : Bool := (List.range' 2 1).all fun a => (List.range' 2 1).all fun b => (List.range' 2 1).all fun c => (List.range' 2 0).all fun d => decide ((53 + 1) * w15SA a b c d ≤ 2 * 53 * w15MA a b c d) || decide (26 + 2 * 53 * w15MA a b c d < (53 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA53_true : w15CheckA53 = true := by decide
theorem w15_gridA53 {a b c d : ℕ} (ha : a ∈ List.range' 2 1) (hb : b ∈ List.range' 2 1) (hc : c ∈ List.range' 2 1) (hd : d ∈ List.range' 2 0) : (53 + 1) * w15SA a b c d ≤ 2 * 53 * w15MA a b c d ∨ 26 + 2 * 53 * w15MA a b c d < (53 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA53_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA59 : Bool := (List.range' 3 1).all fun a => (List.range' 2 1).all fun b => (List.range' 2 1).all fun c => (List.range' 2 1).all fun d => decide ((59 + 1) * w15SA a b c d ≤ 2 * 59 * w15MA a b c d) || decide (26 + 2 * 59 * w15MA a b c d < (59 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA59_true : w15CheckA59 = true := by decide
theorem w15_gridA59 {a b c d : ℕ} (ha : a ∈ List.range' 3 1) (hb : b ∈ List.range' 2 1) (hc : c ∈ List.range' 2 1) (hd : d ∈ List.range' 2 1) : (59 + 1) * w15SA a b c d ≤ 2 * 59 * w15MA a b c d ∨ 26 + 2 * 59 * w15MA a b c d < (59 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA59_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall
def w15CheckA61 : Bool := (List.range' 3 1).all fun a => (List.range' 2 2).all fun b => (List.range' 2 1).all fun c => (List.range' 2 1).all fun d => decide ((61 + 1) * w15SA a b c d ≤ 2 * 61 * w15MA a b c d) || decide (26 + 2 * 61 * w15MA a b c d < (61 + 1) * w15SA a b c d)
set_option maxRecDepth 100000 in
theorem w15CheckA61_true : w15CheckA61 = true := by decide
theorem w15_gridA61 {a b c d : ℕ} (ha : a ∈ List.range' 3 1) (hb : b ∈ List.range' 2 2) (hc : c ∈ List.range' 2 1) (hd : d ∈ List.range' 2 1) : (61 + 1) * w15SA a b c d ≤ 2 * 61 * w15MA a b c d ∨ 26 + 2 * 61 * w15MA a b c d < (61 + 1) * w15SA a b c d := by
  have hall := List.all_eq_true.mp w15CheckA61_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := hall d hd
  simp at hall
  exact hall

def w15CheckB5 : Bool := (List.range' 3 0).all fun a => (List.range' 1 0).all fun b => (List.range' 1 0).all fun c => (List.range' 1 0).all fun d => (List.range' 1 0).all fun e => decide ((5 + 1) * w15SB a b c d e ≤ 2 * 5 * w15MB a b c d e) || decide (26 + 2 * 5 * w15MB a b c d e < (5 + 1) * w15SB a b c d e)
set_option maxRecDepth 100000 in
theorem w15CheckB5_true : w15CheckB5 = true := by decide
theorem w15_gridB5 {a b c d e : ℕ} (ha : a ∈ List.range' 3 0) (hb : b ∈ List.range' 1 0) (hc : c ∈ List.range' 1 0) (hd : d ∈ List.range' 1 0) (he : e ∈ List.range' 1 0) : (5 + 1) * w15SB a b c d e ≤ 2 * 5 * w15MB a b c d e ∨ 26 + 2 * 5 * w15MB a b c d e < (5 + 1) * w15SB a b c d e := by
  have hall := List.all_eq_true.mp w15CheckB5_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := List.all_eq_true.mp (hall d hd)
  have hall := hall e he
  simp at hall
  exact hall
def w15CheckB7 : Bool := (List.range' 3 0).all fun a => (List.range' 1 0).all fun b => (List.range' 1 0).all fun c => (List.range' 1 0).all fun d => (List.range' 1 0).all fun e => decide ((7 + 1) * w15SB a b c d e ≤ 2 * 7 * w15MB a b c d e) || decide (26 + 2 * 7 * w15MB a b c d e < (7 + 1) * w15SB a b c d e)
set_option maxRecDepth 100000 in
theorem w15CheckB7_true : w15CheckB7 = true := by decide
theorem w15_gridB7 {a b c d e : ℕ} (ha : a ∈ List.range' 3 0) (hb : b ∈ List.range' 1 0) (hc : c ∈ List.range' 1 0) (hd : d ∈ List.range' 1 0) (he : e ∈ List.range' 1 0) : (7 + 1) * w15SB a b c d e ≤ 2 * 7 * w15MB a b c d e ∨ 26 + 2 * 7 * w15MB a b c d e < (7 + 1) * w15SB a b c d e := by
  have hall := List.all_eq_true.mp w15CheckB7_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := List.all_eq_true.mp (hall d hd)
  have hall := hall e he
  simp at hall
  exact hall
def w15CheckB13 : Bool := (List.range' 3 0).all fun a => (List.range' 1 0).all fun b => (List.range' 1 0).all fun c => (List.range' 1 0).all fun d => (List.range' 1 0).all fun e => decide ((13 + 1) * w15SB a b c d e ≤ 2 * 13 * w15MB a b c d e) || decide (26 + 2 * 13 * w15MB a b c d e < (13 + 1) * w15SB a b c d e)
set_option maxRecDepth 100000 in
theorem w15CheckB13_true : w15CheckB13 = true := by decide
theorem w15_gridB13 {a b c d e : ℕ} (ha : a ∈ List.range' 3 0) (hb : b ∈ List.range' 1 0) (hc : c ∈ List.range' 1 0) (hd : d ∈ List.range' 1 0) (he : e ∈ List.range' 1 0) : (13 + 1) * w15SB a b c d e ≤ 2 * 13 * w15MB a b c d e ∨ 26 + 2 * 13 * w15MB a b c d e < (13 + 1) * w15SB a b c d e := by
  have hall := List.all_eq_true.mp w15CheckB13_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := List.all_eq_true.mp (hall d hd)
  have hall := hall e he
  simp at hall
  exact hall
def w15CheckB29 : Bool := (List.range' 6 1).all fun a => (List.range' 3 2).all fun b => (List.range' 2 2).all fun c => (List.range' 2 2).all fun d => (List.range' 2 2).all fun e => decide ((29 + 1) * w15SB a b c d e ≤ 2 * 29 * w15MB a b c d e) || decide (26 + 2 * 29 * w15MB a b c d e < (29 + 1) * w15SB a b c d e)
set_option maxRecDepth 100000 in
theorem w15CheckB29_true : w15CheckB29 = true := by decide
theorem w15_gridB29 {a b c d e : ℕ} (ha : a ∈ List.range' 6 1) (hb : b ∈ List.range' 3 2) (hc : c ∈ List.range' 2 2) (hd : d ∈ List.range' 2 2) (he : e ∈ List.range' 2 2) : (29 + 1) * w15SB a b c d e ≤ 2 * 29 * w15MB a b c d e ∨ 26 + 2 * 29 * w15MB a b c d e < (29 + 1) * w15SB a b c d e := by
  have hall := List.all_eq_true.mp w15CheckB29_true
  have hall := List.all_eq_true.mp (hall a ha)
  have hall := List.all_eq_true.mp (hall b hb)
  have hall := List.all_eq_true.mp (hall c hc)
  have hall := List.all_eq_true.mp (hall d hd)
  have hall := hall e he
  simp at hall
  exact hall

set_option maxHeartbeats 6400000 in
theorem w15_excess_betaA {M q : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M) :
    27 + 2 * (M * q) ≤ sigma (M * q) := by
  obtain ⟨hq, hqn, hqodd, hM0pos, hModd, -, hIlo, -⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hq64 : q ≤ 64 := w807_q_le_64 (lt_of_lt_of_le hIlo (w12_I_le_betaA hMne hModd hpmax hβ))
  have hqmem : q ∈ w12QsA := w12_q_mem_betaA hq hqodd hqn hβ hq64
  simp only [w12QsA, List.mem_cons, List.mem_nil_iff, or_false] at hqmem
  have hσMq : sigma (M * q) = sigma M * (q + 1) := sigma_mul_of_not_dvd hq hqn
  by_contra hcon
  push_neg at hcon
  have hE26 : ((q : ℚ) + 1) * (sigma M : ℚ) - 2 * (q : ℚ) * (M : ℚ) ≤ 26 := by
    have hltN : sigma M * (q + 1) ≤ 26 + 2 * (M * q) := by omega
    have hlt : (sigma M : ℚ) * ((q : ℚ) + 1) ≤ 26 + 2 * ((M : ℚ) * (q : ℚ)) := by exact_mod_cast hltN
    linarith [hlt]
  rcases hqmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · -- q = 5
    have hPiAll := w15_Pi_all_gt (q := 5) (δ := w15deltaA5) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA5]) hIlo
    have hcap7le : M.factorization 7 ≤ 0 := by
      have hcap := w15_cap (q := 5) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA5) (γ := (5636160/41368327 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA5]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA5_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (0 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 0 := by
      have hcap := w15_cap (q := 5) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA5) (γ := (467136/3760757 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA5]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA5_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (0 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 0 := by
      have hcap := w15_cap (q := 5) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA5) (γ := (2715840/22275253 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA5]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA5_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (0 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 0 := by
      have hcap := w15_cap (q := 5) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA5) (γ := (290880/2433431 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA5]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA5_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (0 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (1 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA5 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A5_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA5 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A5_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (1 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA5 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A5_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA5 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A5_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 7 - 1, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 13 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hgrid := w15_gridA5 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (5 : ℚ) * (M : ℚ) < ((5 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (5 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((5 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (5 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 19
    have hPiAll := w15_Pi_all_gt (q := 19) (δ := w15deltaA19) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA19]) hIlo
    have hcap7le : M.factorization 7 ≤ 1 := by
      have hcap := w15_cap (q := 19) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA19) (γ := (735264/41368327 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA19]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA19_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (1 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 1 := by
      have hcap := w15_cap (q := 19) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA19) (γ := (21600/3760757 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA19]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA19_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (1 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 1 := by
      have hcap := w15_cap (q := 19) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA19) (γ := (76896/22275253 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA19]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA19_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (1 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 1 := by
      have hcap := w15_cap (q := 19) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA19) (γ := (2592/2433431 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA19]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA19_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (1 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (1 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA19 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A19_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA19 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A19_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (1 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA19 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A19_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA19 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A19_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 7 - 1, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 13 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hgrid := w15_gridA19 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (19 : ℚ) * (M : ℚ) < ((19 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (19 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((19 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (19 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 23
    have hPiAll := w15_Pi_all_gt (q := 23) (δ := w15deltaA23) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA23]) hIlo
    have hcap7le : M.factorization 7 ≤ 1 := by
      have hcap := w15_cap (q := 23) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA23) (γ := (385200/41368327 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA23]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA23_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (1 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 2 := by
      have hcap := w15_cap (q := 23) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA23) (γ := (28944/63932869 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA23]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA23_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (2 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 1 := by
      have hcap := w15_cap (q := 23) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA23) (γ := (81360/35003969 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA23]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA23_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (1 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 1 := by
      have hcap := w15_cap (q := 23) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA23) (γ := (172080/294445151 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA23]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA23_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (1 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (1 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA23 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A23_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA23 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A23_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (1 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA23 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A23_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA23 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A23_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 7 - 1, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 2 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 13 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hgrid := w15_gridA23 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (23 : ℚ) * (M : ℚ) < ((23 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (23 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((23 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (23 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 29
    have hPiAll := w15_Pi_all_gt (q := 29) (δ := w15deltaA29) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA29]) hIlo
    have hcap7le : M.factorization 7 ≤ 2 := by
      have hcap := w15_cap (q := 29) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA29) (γ := (35136/41368327 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA29]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA29_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (2 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 1 := by
      have hcap := w15_cap (q := 29) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA29) (γ := (161856/26325299 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA29]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA29_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (1 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 1 := by
      have hcap := w15_cap (q := 29) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA29) (γ := (595008/155926771 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA29]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA29_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (1 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 1 := by
      have hcap := w15_cap (q := 29) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA29) (γ := (23616/17034017 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA29]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA29_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (1 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (2 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA29 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A29_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA29 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A29_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (1 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA29 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A29_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA29 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A29_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 7 - 2, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 13 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hgrid := w15_gridA29 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (29 : ℚ) * (M : ℚ) < ((29 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (29 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((29 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (29 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 31
    have hPiAll := w15_Pi_all_gt (q := 31) (δ := w15deltaA31) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA31]) hIlo
    have hcap7le : M.factorization 7 ≤ 2 := by
      have hcap := w15_cap (q := 31) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA31) (γ := (1367460/703261559 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA31]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA31_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (2 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 1 := by
      have hcap := w15_cap (q := 31) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA31) (γ := (106164/26325299 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA31]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA31_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (1 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 1 := by
      have hcap := w15_cap (q := 31) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA31) (γ := (265140/155926771 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA31]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA31_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (1 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 1 := by
      have hcap := w15_cap (q := 31) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA31) (γ := (206820/119238119 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA31]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA31_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (1 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (2 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA31 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A31_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA31 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A31_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (1 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA31 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A31_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA31 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A31_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 7 - 2, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 13 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hgrid := w15_gridA31 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (31 : ℚ) * (M : ℚ) < ((31 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (31 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((31 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (31 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 37
    have hPiAll := w15_Pi_all_gt (q := 37) (δ := w15deltaA37) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA37]) hIlo
    have hcap7le : M.factorization 7 ≤ 2 := by
      have hcap := w15_cap (q := 37) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA37) (γ := (10082880/8645980343 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA37]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA37_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (2 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 1 := by
      have hcap := w15_cap (q := 37) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA37) (γ := (5244480/3501264767 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA37]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA37_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (1 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 2 := by
      have hcap := w15_cap (q := 37) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA37) (γ := (85371840/856193899561 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA37]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA37_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (2 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 2 := by
      have hcap := w15_cap (q := 37) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA37) (γ := (4207680/54696228587 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA37]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA37_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (2 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (2 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA37 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A37_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA37 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A37_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (1 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA37 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A37_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA37 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A37_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 7 - 2, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 1 2 := List.mem_range'.mpr ⟨M.factorization 13 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 2 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hgrid := w15_gridA37 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (37 : ℚ) * (M : ℚ) < ((37 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (37 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((37 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (37 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 41
    have hPiAll := w15_Pi_all_gt (q := 41) (δ := w15deltaA41) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA41]) hIlo
    have hcap7le : M.factorization 7 ≤ 5 := by
      have hcap := w15_cap (q := 41) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA41) (γ := (107357760/18495075740141 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA41]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA41_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (5 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 1 := by
      have hcap := w15_cap (q := 41) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA41) (γ := (4562496/2395602209 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA41]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA41_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (1 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 3 := by
      have hcap := w15_cap (q := 41) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA41) (γ := (10405440/315439857733 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA41]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA41_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (3 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 3 := by
      have hcap := w15_cap (q := 41) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA41) (γ := (19722240/3721779408347 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA41]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA41_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (3 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (2 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA41 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A41_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA41 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A41_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (1 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA41 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A41_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA41 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A41_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 2 4 := List.mem_range'.mpr ⟨M.factorization 7 - 2, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 1 3 := List.mem_range'.mpr ⟨M.factorization 13 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 3 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hgrid := w15_gridA41 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (41 : ℚ) * (M : ℚ) < ((41 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (41 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((41 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (41 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 43
    have hPiAll := w15_Pi_all_gt (q := 43) (δ := w15deltaA43) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA43]) hIlo
    have hcap7le : M.factorization 7 ≤ 2 := by
      have hcap := w15_cap (q := 43) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA43) (γ := (5857440/7735877149 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA43]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA43_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (2 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 1 := by
      have hcap := w15_cap (q := 43) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA43) (γ := (21227616/26351624299 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA43]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA43_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (1 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 1 := by
      have hcap := w15_cap (q := 43) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA43) (γ := (125280/245027783 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA43]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA43_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (1 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 1 := by
      have hcap := w15_cap (q := 43) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA43) (γ := (102240/187374187 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA43]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA43_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (1 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (2 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA43 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A43_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (2 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA43 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A43_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (1 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA43 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A43_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA43 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A43_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 7 - 2, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 2 0 := List.mem_range'.mpr ⟨M.factorization 11 - 2, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 13 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hgrid := w15_gridA43 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (43 : ℚ) * (M : ℚ) < ((43 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (43 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((43 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (43 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 47
    have hPiAll := w15_Pi_all_gt (q := 47) (δ := w15deltaA47) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA47]) hIlo
    have hcap7le : M.factorization 7 ≤ 2 := by
      have hcap := w15_cap (q := 47) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA47) (γ := (6140520/5915670761 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA47]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA47_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (2 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 1 := by
      have hcap := w15_cap (q := 47) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA47) (γ := (22999320/16769215463 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA47]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA47_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (1 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 1 := by
      have hcap := w15_cap (q := 47) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA47) (γ := (1846440/1715194481 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA47]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA47_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (1 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 1 := by
      have hcap := w15_cap (q := 47) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA47) (γ := (3853800/2435864431 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA47]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA47_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (1 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (2 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA47 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A47_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (2 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA47 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A47_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (2 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA47 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A47_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA47 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A47_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 7 - 2, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 2 0 := List.mem_range'.mpr ⟨M.factorization 11 - 2, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 2 0 := List.mem_range'.mpr ⟨M.factorization 13 - 2, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 1 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hgrid := w15_gridA47 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (47 : ℚ) * (M : ℚ) < ((47 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (47 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((47 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (47 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 53
    have hPiAll := w15_Pi_all_gt (q := 53) (δ := w15deltaA53) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA53]) hIlo
    have hcap7le : M.factorization 7 ≤ 2 := by
      have hcap := w15_cap (q := 53) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA53) (γ := (195114560/100566402937 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA53]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA53_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (2 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 2 := by
      have hcap := w15_cap (q := 53) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA53) (γ := (873280/4448975531 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA53]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA53_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (2 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 2 := by
      have hcap := w15_cap (q := 53) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA53) (γ := (52313920/320741367947 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA53]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA53_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (2 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 1 := by
      have hcap := w15_cap (q := 53) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA53) (γ := (115341760/348328613633 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA53]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA53_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (1 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (2 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA53 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A53_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (2 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA53 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A53_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (2 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA53 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A53_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (2 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA53 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A53_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 7 - 2, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 11 - 2, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 13 - 2, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 2 0 := List.mem_range'.mpr ⟨M.factorization 17 - 2, by omega, by omega⟩
    have hgrid := w15_gridA53 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (53 : ℚ) * (M : ℚ) < ((53 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (53 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((53 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (53 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 59
    have hPiAll := w15_Pi_all_gt (q := 59) (δ := w15deltaA59) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA59]) hIlo
    have hcap7le : M.factorization 7 ≤ 3 := by
      have hcap := w15_cap (q := 59) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA59) (γ := (6002208/100566402937 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA59]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA59_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (3 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 2 := by
      have hcap := w15_cap (q := 59) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA59) (γ := (112401504/285076662871 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA59]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA59_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (2 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 2 := by
      have hcap := w15_cap (q := 59) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA59) (γ := (2866848/29158306177 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA59]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA59_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (2 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 2 := by
      have hcap := w15_cap (q := 59) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA59) (γ := (24295536/119357357119 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA59]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA59_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (2 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (3 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA59 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A59_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (2 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA59 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A59_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (2 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA59 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A59_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (2 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA59 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A59_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 3 1 := List.mem_range'.mpr ⟨M.factorization 7 - 3, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 11 - 2, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 13 - 2, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 17 - 2, by omega, by omega⟩
    have hgrid := w15_gridA59 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (59 : ℚ) * (M : ℚ) < ((59 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (59 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((59 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (59 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 61
    have hPiAll := w15_Pi_all_gt (q := 61) (δ := w15deltaA61) hq (w15_I_betaA hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaA61]) hIlo
    have hcap7le : M.factorization 7 ≤ 3 := by
      have hcap := w15_cap (q := 61) (M := M) (p := 7) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA61) (γ := (5062409280/40528260383611 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA61]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA61_7 he) (by norm_num) hIlo hE26
      have hS7 : w15AA.erase 7 = {3,11,13,17} := by decide
      rw [hS7] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (7 : ℚ) ^ (3 + 1) ≤ (7 : ℚ) ^ (M.factorization 7) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 3 := by
      have hcap := w15_cap (q := 61) (M := M) (p := 11) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA61) (γ := (5970836160/150235401333017 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA61]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA61_11 he) (by norm_num) hIlo hE26
      have hS11 : w15AA.erase 11 = {3,7,13,17} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (3 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap13le : M.factorization 13 ≤ 2 := by
      have hcap := w15_cap (q := 61) (M := M) (p := 13) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA61) (γ := (10804155840/107564991486953 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA61]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA61_13 he) (by norm_num) hIlo hE26
      have hS13 : w15AA.erase 13 = {3,7,11,17} := by decide
      rw [hS13] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (13 : ℚ) ^ (2 + 1) ≤ (13 : ℚ) ^ (M.factorization 13) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 2 := by
      have hcap := w15_cap (q := 61) (M := M) (p := 17) (Sall := w15AA) (Svar := w15VA) (Iinf := (17017/8640 : ℚ)) (δ := w15deltaA61) (γ := (20371677120/447709446553369 : ℚ)) (vmin := w15vminA) hq hqn hMne (w15_I_betaA hMne hModd hpmax hβ) (w15_Mprod_betaA hMne hModd hpmax hβ) (w15VA_sub_AA) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaA61]) (w15_vmin_betaA hβ) (w15_two_le_betaA) (fun e he => w15capgapA61_17 he) (by norm_num) hIlo hE26
      have hS17 : w15AA.erase 17 = {3,7,11,13} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminA] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (2 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB7 : (3 : ℕ) ≤ M.factorization 7 := by
      by_contra hc
      push_neg at hc
      have hsplit7 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 7) (by decide)
      have hPiE17 : w15Pi (w15VA.erase 7) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha7 : (1 : ℚ) / (7 : ℚ) ^ (M.factorization 7 + 1) < w15deltaA61 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by
          rw [hsplit7]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (7 : ℚ) ^ (M.factorization 7 + 1) := by have h := w15_a_le_one (show 2 ≤ 7 by norm_num) (M.factorization 7); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE17 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A61_7 (w15_vmin_betaA hβ 7 (by decide)) hc
      linarith [ha7, hcontra]
    have hLB11 : (2 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VA.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaA61 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A61_11 (w15_vmin_betaA hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB13 : (2 : ℕ) ≤ M.factorization 13 := by
      by_contra hc
      push_neg at hc
      have hsplit13 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 13) (by decide)
      have hPiE113 : w15Pi (w15VA.erase 13) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha13 : (1 : ℚ) / (13 : ℚ) ^ (M.factorization 13 + 1) < w15deltaA61 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by
          rw [hsplit13]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (13 : ℚ) ^ (M.factorization 13 + 1) := by have h := w15_a_le_one (show 2 ≤ 13 by norm_num) (M.factorization 13); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE113 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A61_13 (w15_vmin_betaA hβ 13 (by decide)) hc
      linarith [ha13, hcontra]
    have hLB17 : (2 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VA) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VA.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaA i (w15VA_sub_AA (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaA61 := by
        have h1a : w15Pi w15VA M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_A61_17 (w15_vmin_betaA hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hmem7 : M.factorization 7 ∈ List.range' 3 1 := List.mem_range'.mpr ⟨M.factorization 7 - 3, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 2 2 := List.mem_range'.mpr ⟨M.factorization 11 - 2, by omega, by omega⟩
    have hmem13 : M.factorization 13 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 13 - 2, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 2 1 := List.mem_range'.mpr ⟨M.factorization 17 - 2, by omega, by omega⟩
    have hgrid := w15_gridA61 hmem7 hmem11 hmem13 hmem17
    rw [w15_MA_eq hMne hModd hpmax hβ, w15_SA_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (61 : ℚ) * (M : ℚ) < ((61 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (61 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((61 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (61 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega

set_option maxHeartbeats 6400000 in
theorem w15_excess_betaB {M q : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M) :
    26 + 2 * (M * q) ≤ sigma (M * q) := by
  obtain ⟨hq, hqn, hqodd, hM0pos, hModd, -, hIlo, -⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hq29 : q ≤ 29 := w807_q_le_29 (lt_of_lt_of_le hIlo (w12_I_le_betaB hMne hModd hpmax hβ))
  have hqmem : q ∈ w12QsB := w12_q_mem_betaB hq hqodd hqn hβ hq29
  simp only [w12QsB, List.mem_cons, List.mem_nil_iff, or_false] at hqmem
  have hσMq : sigma (M * q) = sigma M * (q + 1) := sigma_mul_of_not_dvd hq hqn
  by_contra hcon
  push_neg at hcon
  have hE26 : ((q : ℚ) + 1) * (sigma M : ℚ) - 2 * (q : ℚ) * (M : ℚ) ≤ 26 := by
    have hltN : sigma M * (q + 1) ≤ 26 + 2 * (M * q) := by omega
    have hlt : (sigma M : ℚ) * ((q : ℚ) + 1) ≤ 26 + 2 * ((M : ℚ) * (q : ℚ)) := by exact_mod_cast hltN
    linarith [hlt]
  rcases hqmem with rfl|rfl|rfl|rfl
  · -- q = 5
    have hPiAll := w15_Pi_all_gt (q := 5) (δ := w15deltaB5) hq (w15_I_betaB hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaB5]) hIlo
    have hcap3le : M.factorization 3 ≤ 0 := by
      have hcap := w15_cap (q := 5) (M := M) (p := 3) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB5) (γ := (74195200/607090451 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB5]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB5_3 he) (by norm_num) hIlo hE26
      have hS3 : w15VB.erase 3 = {11,17,19,23} := by decide
      rw [hS3] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (3 : ℚ) ^ (0 + 1) ≤ (3 : ℚ) ^ (M.factorization 3) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 0 := by
      have hcap := w15_cap (q := 5) (M := M) (p := 11) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB5) (γ := (6521600/55190041 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB5]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB5_11 he) (by norm_num) hIlo hE26
      have hS11 : w15VB.erase 11 = {3,17,19,23} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (0 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 0 := by
      have hcap := w15_cap (q := 5) (M := M) (p := 17) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB5) (γ := (4051200/35711203 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB5]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB5_17 he) (by norm_num) hIlo hE26
      have hS17 : w15VB.erase 17 = {3,11,19,23} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (0 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap19le : M.factorization 19 ≤ 0 := by
      have hcap := w15_cap (q := 5) (M := M) (p := 19) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB5) (γ := (3603200/31952129 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB5]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB5_19 he) (by norm_num) hIlo hE26
      have hS19 : w15VB.erase 19 = {3,11,17,23} := by decide
      rw [hS19] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (19 : ℚ) ^ (0 + 1) ≤ (19 : ℚ) ^ (M.factorization 19) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap23le : M.factorization 23 ≤ 0 := by
      have hcap := w15_cap (q := 5) (M := M) (p := 23) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB5) (γ := (32492800/290347607 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB5]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB5_23 he) (by norm_num) hIlo hE26
      have hS23 : w15VB.erase 23 = {3,11,17,19} := by decide
      rw [hS23] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (23 : ℚ) ^ (0 + 1) ≤ (23 : ℚ) ^ (M.factorization 23) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB3 : (3 : ℕ) ≤ M.factorization 3 := by
      by_contra hc
      push_neg at hc
      have hsplit3 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 3) (by decide)
      have hPiE13 : w15Pi (w15VB.erase 3) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha3 : (1 : ℚ) / (3 : ℚ) ^ (M.factorization 3 + 1) < w15deltaB5 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (3 : ℚ) ^ (M.factorization 3 + 1) := by
          rw [hsplit3]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (3 : ℚ) ^ (M.factorization 3 + 1) := by have h := w15_a_le_one (show 2 ≤ 3 by norm_num) (M.factorization 3); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE13 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B5_3 (w15_vmin_betaB hβ 3 (by decide)) hc
      linarith [ha3, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VB.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaB5 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B5_11 (w15_vmin_betaB hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VB.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaB5 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B5_17 (w15_vmin_betaB hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hLB19 : (1 : ℕ) ≤ M.factorization 19 := by
      by_contra hc
      push_neg at hc
      have hsplit19 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 19) (by decide)
      have hPiE119 : w15Pi (w15VB.erase 19) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha19 : (1 : ℚ) / (19 : ℚ) ^ (M.factorization 19 + 1) < w15deltaB5 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (19 : ℚ) ^ (M.factorization 19 + 1) := by
          rw [hsplit19]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (19 : ℚ) ^ (M.factorization 19 + 1) := by have h := w15_a_le_one (show 2 ≤ 19 by norm_num) (M.factorization 19); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE119 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B5_19 (w15_vmin_betaB hβ 19 (by decide)) hc
      linarith [ha19, hcontra]
    have hLB23 : (1 : ℕ) ≤ M.factorization 23 := by
      by_contra hc
      push_neg at hc
      have hsplit23 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 23) (by decide)
      have hPiE123 : w15Pi (w15VB.erase 23) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha23 : (1 : ℚ) / (23 : ℚ) ^ (M.factorization 23 + 1) < w15deltaB5 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (23 : ℚ) ^ (M.factorization 23 + 1) := by
          rw [hsplit23]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (23 : ℚ) ^ (M.factorization 23 + 1) := by have h := w15_a_le_one (show 2 ≤ 23 by norm_num) (M.factorization 23); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE123 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B5_23 (w15_vmin_betaB hβ 23 (by decide)) hc
      linarith [ha23, hcontra]
    have hmem3 : M.factorization 3 ∈ List.range' 3 0 := List.mem_range'.mpr ⟨M.factorization 3 - 3, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hmem19 : M.factorization 19 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 19 - 1, by omega, by omega⟩
    have hmem23 : M.factorization 23 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 23 - 1, by omega, by omega⟩
    have hgrid := w15_gridB5 hmem3 hmem11 hmem17 hmem19 hmem23
    rw [w15_MB_eq hMne hModd hpmax hβ, w15_SB_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (5 : ℚ) * (M : ℚ) < ((5 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (5 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((5 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (5 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 7
    have hPiAll := w15_Pi_all_gt (q := 7) (δ := w15deltaB7) hq (w15_I_betaB hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaB7]) hIlo
    have hcap3le : M.factorization 3 ≤ 1 := by
      have hcap := w15_cap (q := 7) (M := M) (p := 3) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB7) (γ := (48045120/607090451 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB7]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB7_3 he) (by norm_num) hIlo hE26
      have hS3 : w15VB.erase 3 = {11,17,19,23} := by decide
      rw [hS3] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (3 : ℚ) ^ (1 + 1) ≤ (3 : ℚ) ^ (M.factorization 3) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 0 := by
      have hcap := w15_cap (q := 7) (M := M) (p := 11) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB7) (γ := (4144320/55190041 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB7]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB7_11 he) (by norm_num) hIlo hE26
      have hS11 : w15VB.erase 11 = {3,17,19,23} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (0 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 0 := by
      have hcap := w15_cap (q := 7) (M := M) (p := 17) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB7) (γ := (2512960/35711203 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB7]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB7_17 he) (by norm_num) hIlo hE26
      have hS17 : w15VB.erase 17 = {3,11,19,23} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (0 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap19le : M.factorization 19 ≤ 0 := by
      have hcap := w15_cap (q := 7) (M := M) (p := 19) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB7) (γ := (2226880/31952129 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB7]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB7_19 he) (by norm_num) hIlo hE26
      have hS19 : w15VB.erase 19 = {3,11,17,23} := by decide
      rw [hS19] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (19 : ℚ) ^ (0 + 1) ≤ (19 : ℚ) ^ (M.factorization 19) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap23le : M.factorization 23 ≤ 0 := by
      have hcap := w15_cap (q := 7) (M := M) (p := 23) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB7) (γ := (19986240/290347607 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB7]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB7_23 he) (by norm_num) hIlo hE26
      have hS23 : w15VB.erase 23 = {3,11,17,19} := by decide
      rw [hS23] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (23 : ℚ) ^ (0 + 1) ≤ (23 : ℚ) ^ (M.factorization 23) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB3 : (3 : ℕ) ≤ M.factorization 3 := by
      by_contra hc
      push_neg at hc
      have hsplit3 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 3) (by decide)
      have hPiE13 : w15Pi (w15VB.erase 3) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha3 : (1 : ℚ) / (3 : ℚ) ^ (M.factorization 3 + 1) < w15deltaB7 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (3 : ℚ) ^ (M.factorization 3 + 1) := by
          rw [hsplit3]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (3 : ℚ) ^ (M.factorization 3 + 1) := by have h := w15_a_le_one (show 2 ≤ 3 by norm_num) (M.factorization 3); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE13 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B7_3 (w15_vmin_betaB hβ 3 (by decide)) hc
      linarith [ha3, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VB.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaB7 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B7_11 (w15_vmin_betaB hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VB.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaB7 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B7_17 (w15_vmin_betaB hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hLB19 : (1 : ℕ) ≤ M.factorization 19 := by
      by_contra hc
      push_neg at hc
      have hsplit19 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 19) (by decide)
      have hPiE119 : w15Pi (w15VB.erase 19) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha19 : (1 : ℚ) / (19 : ℚ) ^ (M.factorization 19 + 1) < w15deltaB7 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (19 : ℚ) ^ (M.factorization 19 + 1) := by
          rw [hsplit19]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (19 : ℚ) ^ (M.factorization 19 + 1) := by have h := w15_a_le_one (show 2 ≤ 19 by norm_num) (M.factorization 19); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE119 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B7_19 (w15_vmin_betaB hβ 19 (by decide)) hc
      linarith [ha19, hcontra]
    have hLB23 : (1 : ℕ) ≤ M.factorization 23 := by
      by_contra hc
      push_neg at hc
      have hsplit23 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 23) (by decide)
      have hPiE123 : w15Pi (w15VB.erase 23) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha23 : (1 : ℚ) / (23 : ℚ) ^ (M.factorization 23 + 1) < w15deltaB7 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (23 : ℚ) ^ (M.factorization 23 + 1) := by
          rw [hsplit23]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (23 : ℚ) ^ (M.factorization 23 + 1) := by have h := w15_a_le_one (show 2 ≤ 23 by norm_num) (M.factorization 23); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE123 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B7_23 (w15_vmin_betaB hβ 23 (by decide)) hc
      linarith [ha23, hcontra]
    have hmem3 : M.factorization 3 ∈ List.range' 3 0 := List.mem_range'.mpr ⟨M.factorization 3 - 3, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hmem19 : M.factorization 19 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 19 - 1, by omega, by omega⟩
    have hmem23 : M.factorization 23 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 23 - 1, by omega, by omega⟩
    have hgrid := w15_gridB7 hmem3 hmem11 hmem17 hmem19 hmem23
    rw [w15_MB_eq hMne hModd hpmax hβ, w15_SB_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (7 : ℚ) * (M : ℚ) < ((7 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (7 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((7 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (7 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 13
    have hPiAll := w15_Pi_all_gt (q := 13) (δ := w15deltaB13) hq (w15_I_betaB hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaB13]) hIlo
    have hcap3le : M.factorization 3 ≤ 2 := by
      have hcap := w15_cap (q := 13) (M := M) (p := 3) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB13) (γ := (100965120/4249633157 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB13]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB13_3 he) (by norm_num) hIlo hE26
      have hS3 : w15VB.erase 3 = {11,17,19,23} := by decide
      rw [hS3] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (3 : ℚ) ^ (2 + 1) ≤ (3 : ℚ) ^ (M.factorization 3) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 0 := by
      have hcap := w15_cap (q := 13) (M := M) (p := 11) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB13) (γ := (7614720/386330287 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB13]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB13_11 he) (by norm_num) hIlo hE26
      have hS11 : w15VB.erase 11 = {3,17,19,23} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (0 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 0 := by
      have hcap := w15_cap (q := 13) (M := M) (p := 17) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB13) (γ := (3746560/249978421 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB13]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB13_17 he) (by norm_num) hIlo hE26
      have hS17 : w15VB.erase 17 = {3,11,19,23} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (0 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap19le : M.factorization 19 ≤ 0 := by
      have hcap := w15_cap (q := 13) (M := M) (p := 19) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB13) (γ := (3201280/223664903 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB13]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB13_19 he) (by norm_num) hIlo hE26
      have hS19 : w15VB.erase 19 = {3,11,17,23} := by decide
      rw [hS19] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (19 : ℚ) ^ (0 + 1) ≤ (19 : ℚ) ^ (M.factorization 19) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap23le : M.factorization 23 ≤ 0 := by
      have hcap := w15_cap (q := 13) (M := M) (p := 23) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB13) (γ := (27344640/2032433249 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB13]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB13_23 he) (by norm_num) hIlo hE26
      have hS23 : w15VB.erase 23 = {3,11,17,19} := by decide
      rw [hS23] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (23 : ℚ) ^ (0 + 1) ≤ (23 : ℚ) ^ (M.factorization 23) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB3 : (3 : ℕ) ≤ M.factorization 3 := by
      by_contra hc
      push_neg at hc
      have hsplit3 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 3) (by decide)
      have hPiE13 : w15Pi (w15VB.erase 3) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha3 : (1 : ℚ) / (3 : ℚ) ^ (M.factorization 3 + 1) < w15deltaB13 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (3 : ℚ) ^ (M.factorization 3 + 1) := by
          rw [hsplit3]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (3 : ℚ) ^ (M.factorization 3 + 1) := by have h := w15_a_le_one (show 2 ≤ 3 by norm_num) (M.factorization 3); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE13 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B13_3 (w15_vmin_betaB hβ 3 (by decide)) hc
      linarith [ha3, hcontra]
    have hLB11 : (1 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VB.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaB13 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B13_11 (w15_vmin_betaB hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB17 : (1 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VB.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaB13 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B13_17 (w15_vmin_betaB hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hLB19 : (1 : ℕ) ≤ M.factorization 19 := by
      by_contra hc
      push_neg at hc
      have hsplit19 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 19) (by decide)
      have hPiE119 : w15Pi (w15VB.erase 19) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha19 : (1 : ℚ) / (19 : ℚ) ^ (M.factorization 19 + 1) < w15deltaB13 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (19 : ℚ) ^ (M.factorization 19 + 1) := by
          rw [hsplit19]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (19 : ℚ) ^ (M.factorization 19 + 1) := by have h := w15_a_le_one (show 2 ≤ 19 by norm_num) (M.factorization 19); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE119 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B13_19 (w15_vmin_betaB hβ 19 (by decide)) hc
      linarith [ha19, hcontra]
    have hLB23 : (1 : ℕ) ≤ M.factorization 23 := by
      by_contra hc
      push_neg at hc
      have hsplit23 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 23) (by decide)
      have hPiE123 : w15Pi (w15VB.erase 23) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha23 : (1 : ℚ) / (23 : ℚ) ^ (M.factorization 23 + 1) < w15deltaB13 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (23 : ℚ) ^ (M.factorization 23 + 1) := by
          rw [hsplit23]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (23 : ℚ) ^ (M.factorization 23 + 1) := by have h := w15_a_le_one (show 2 ≤ 23 by norm_num) (M.factorization 23); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE123 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B13_23 (w15_vmin_betaB hβ 23 (by decide)) hc
      linarith [ha23, hcontra]
    have hmem3 : M.factorization 3 ∈ List.range' 3 0 := List.mem_range'.mpr ⟨M.factorization 3 - 3, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 11 - 1, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 17 - 1, by omega, by omega⟩
    have hmem19 : M.factorization 19 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 19 - 1, by omega, by omega⟩
    have hmem23 : M.factorization 23 ∈ List.range' 1 0 := List.mem_range'.mpr ⟨M.factorization 23 - 1, by omega, by omega⟩
    have hgrid := w15_gridB13 hmem3 hmem11 hmem17 hmem19 hmem23
    rw [w15_MB_eq hMne hModd hpmax hβ, w15_SB_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (13 : ℚ) * (M : ℚ) < ((13 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (13 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((13 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (13 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega
  · -- q = 29
    have hPiAll := w15_Pi_all_gt (q := 29) (δ := w15deltaB29) hq (w15_I_betaB hMne hModd hpmax hβ) (by norm_num) (by norm_num [w15deltaB29]) hIlo
    have hcap3le : M.factorization 3 ≤ 6 := by
      have hcap := w15_cap (q := 29) (M := M) (p := 3) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB29) (γ := (94572897536/545719070217959 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB29]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB29_3 he) (by norm_num) hIlo hE26
      have hS3 : w15VB.erase 3 = {11,17,19,23} := by decide
      rw [hS3] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (3 : ℚ) ^ (6 + 1) ≤ (3 : ℚ) ^ (M.factorization 3) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap11le : M.factorization 11 ≤ 4 := by
      have hcap := w15_cap (q := 29) (M := M) (p := 11) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB29) (γ := (16005060352/14513011216006833 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB29]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB29_11 he) (by norm_num) hIlo hE26
      have hS11 : w15VB.erase 11 = {3,17,19,23} := by decide
      rw [hS11] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (11 : ℚ) ^ (4 + 1) ≤ (11 : ℚ) ^ (M.factorization 11) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap17le : M.factorization 17 ≤ 3 := by
      have hcap := w15_cap (q := 29) (M := M) (p := 17) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB29) (γ := (44450648192/26970607196965773 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB29]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB29_17 he) (by norm_num) hIlo hE26
      have hS17 : w15VB.erase 17 = {3,11,19,23} := by decide
      rw [hS17] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (17 : ℚ) ^ (3 + 1) ≤ (17 : ℚ) ^ (M.factorization 17) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap19le : M.factorization 19 ≤ 3 := by
      have hcap := w15_cap (q := 29) (M := M) (p := 19) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB29) (γ := (715424204032/278811047517423003 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB29]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB29_19 he) (by norm_num) hIlo hE26
      have hS19 : w15VB.erase 19 = {3,11,17,23} := by decide
      rw [hS19] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (19 : ℚ) ^ (3 + 1) ≤ (19 : ℚ) ^ (M.factorization 19) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hcap23le : M.factorization 23 ≤ 3 := by
      have hcap := w15_cap (q := 29) (M := M) (p := 23) (Sall := w15VB) (Svar := w15VB) (Iinf := (7429/3840 : ℚ)) (δ := w15deltaB29) (γ := (97360874752/88545756056744943 : ℚ)) (vmin := w15vminB) hq hqn hMne (w15_I_betaB hMne hModd hpmax hβ) (w15_Mprod_betaB hMne hModd hpmax hβ) (w15VB_sub_VB) (by decide) (by decide) (by norm_num) (by norm_num [w15deltaB29]) (w15_vmin_betaB hβ) (w15_two_le_betaB) (fun e he => w15capgapB29_23 he) (by norm_num) hIlo hE26
      have hS23 : w15VB.erase 23 = {3,11,17,19} := by decide
      rw [hS23] at hcap
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      norm_num [w15vminB] at hcap
      by_contra hc
      push_neg at hc
      have hpow : (23 : ℚ) ^ (3 + 1) ≤ (23 : ℚ) ^ (M.factorization 23) := pow_le_pow_right₀ (by norm_num) hc
      have hle := le_trans hpow hcap
      norm_num at hle
    have hLB3 : (6 : ℕ) ≤ M.factorization 3 := by
      by_contra hc
      push_neg at hc
      have hsplit3 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 3) (by decide)
      have hPiE13 : w15Pi (w15VB.erase 3) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha3 : (1 : ℚ) / (3 : ℚ) ^ (M.factorization 3 + 1) < w15deltaB29 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (3 : ℚ) ^ (M.factorization 3 + 1) := by
          rw [hsplit3]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (3 : ℚ) ^ (M.factorization 3 + 1) := by have h := w15_a_le_one (show 2 ≤ 3 by norm_num) (M.factorization 3); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE13 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B29_3 (w15_vmin_betaB hβ 3 (by decide)) hc
      linarith [ha3, hcontra]
    have hLB11 : (3 : ℕ) ≤ M.factorization 11 := by
      by_contra hc
      push_neg at hc
      have hsplit11 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 11) (by decide)
      have hPiE111 : w15Pi (w15VB.erase 11) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha11 : (1 : ℚ) / (11 : ℚ) ^ (M.factorization 11 + 1) < w15deltaB29 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by
          rw [hsplit11]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (11 : ℚ) ^ (M.factorization 11 + 1) := by have h := w15_a_le_one (show 2 ≤ 11 by norm_num) (M.factorization 11); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE111 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B29_11 (w15_vmin_betaB hβ 11 (by decide)) hc
      linarith [ha11, hcontra]
    have hLB17 : (2 : ℕ) ≤ M.factorization 17 := by
      by_contra hc
      push_neg at hc
      have hsplit17 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 17) (by decide)
      have hPiE117 : w15Pi (w15VB.erase 17) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha17 : (1 : ℚ) / (17 : ℚ) ^ (M.factorization 17 + 1) < w15deltaB29 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by
          rw [hsplit17]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (17 : ℚ) ^ (M.factorization 17 + 1) := by have h := w15_a_le_one (show 2 ≤ 17 by norm_num) (M.factorization 17); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE117 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B29_17 (w15_vmin_betaB hβ 17 (by decide)) hc
      linarith [ha17, hcontra]
    have hLB19 : (2 : ℕ) ≤ M.factorization 19 := by
      by_contra hc
      push_neg at hc
      have hsplit19 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 19) (by decide)
      have hPiE119 : w15Pi (w15VB.erase 19) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha19 : (1 : ℚ) / (19 : ℚ) ^ (M.factorization 19 + 1) < w15deltaB29 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (19 : ℚ) ^ (M.factorization 19 + 1) := by
          rw [hsplit19]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (19 : ℚ) ^ (M.factorization 19 + 1) := by have h := w15_a_le_one (show 2 ≤ 19 by norm_num) (M.factorization 19); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE119 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B29_19 (w15_vmin_betaB hβ 19 (by decide)) hc
      linarith [ha19, hcontra]
    have hLB23 : (2 : ℕ) ≤ M.factorization 23 := by
      by_contra hc
      push_neg at hc
      have hsplit23 := w15Pi_erase (S := w15VB) (e := M.factorization) (p := 23) (by decide)
      have hPiE123 : w15Pi (w15VB.erase 23) M.factorization ≤ 1 := w15Pi_le_one (fun i hi => w15_two_le_betaB i (w15VB_sub_VB (Finset.mem_of_mem_erase hi)))
      have ha23 : (1 : ℚ) / (23 : ℚ) ^ (M.factorization 23 + 1) < w15deltaB29 := by
        have h1a : w15Pi w15VB M.factorization ≤ 1 - 1 / (23 : ℚ) ^ (M.factorization 23 + 1) := by
          rw [hsplit23]
          have hnn : (0 : ℚ) ≤ 1 - 1 / (23 : ℚ) ^ (M.factorization 23 + 1) := by have h := w15_a_le_one (show 2 ≤ 23 by norm_num) (M.factorization 23); linarith
          have hmul := mul_le_mul_of_nonneg_left hPiE123 hnn
          simpa using hmul
        linarith [hPiAll, h1a]
      have hcontra := w15LB_B29_23 (w15_vmin_betaB hβ 23 (by decide)) hc
      linarith [ha23, hcontra]
    have hmem3 : M.factorization 3 ∈ List.range' 6 1 := List.mem_range'.mpr ⟨M.factorization 3 - 6, by omega, by omega⟩
    have hmem11 : M.factorization 11 ∈ List.range' 3 2 := List.mem_range'.mpr ⟨M.factorization 11 - 3, by omega, by omega⟩
    have hmem17 : M.factorization 17 ∈ List.range' 2 2 := List.mem_range'.mpr ⟨M.factorization 17 - 2, by omega, by omega⟩
    have hmem19 : M.factorization 19 ∈ List.range' 2 2 := List.mem_range'.mpr ⟨M.factorization 19 - 2, by omega, by omega⟩
    have hmem23 : M.factorization 23 ∈ List.range' 2 2 := List.mem_range'.mpr ⟨M.factorization 23 - 2, by omega, by omega⟩
    have hgrid := w15_gridB29 hmem3 hmem11 hmem17 hmem19 hmem23
    rw [w15_MB_eq hMne hModd hpmax hβ, w15_SB_eq hMne hModd hpmax hβ] at hgrid
    have hEposQ : (2 : ℚ) * (29 : ℚ) * (M : ℚ) < ((29 : ℚ) + 1) * (sigma M : ℚ) := by
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0pos
      have hh := hIlo
      unfold I at hh
      have h2 := (div_lt_div_iff₀ (show (0 : ℚ) < (29 : ℚ) + 1 by norm_num) hMpos).mp hh
      push_cast at h2
      linarith [h2]
    rcases hgrid with h | h
    · have h' : ((29 : ℚ) + 1) * (sigma M : ℚ) ≤ 2 * (29 : ℚ) * (M : ℚ) := by exact_mod_cast h
      linarith [hEposQ, h']
    · omega


/-! ## Slack `D>276`: lift case (proved) + residual case (one named prop) -/

/-- μ_q numerics (re-exports of the compiled wave8-07 inputs). -/
theorem w15_mu_q19 : (41 / 20 : ℚ) ≤ 361 / 176 := w807_mu_q19
theorem w15_mu_q23 : (41 / 20 : ℚ) ≤ 529 / 258 := w807_mu_q23
theorem w15_mu_q29 : (41 / 20 : ℚ) ≤ 841 / 410 := w807_mu_q29
theorem w15_mu_q31 : (41 / 20 : ℚ) ≤ 961 / 468 := w807_mu_q31
theorem w15_delta_split_a {D : ℚ} (hD : 2202 ≤ D) :
    (0 : ℚ) ≤ D / 40 - (53 + 41 / 20) := w807_delta_split_a hD
theorem w15_delta_split_b {D : ℚ} (hD : 2122 ≤ D) :
    (0 : ℚ) ≤ D / 40 - (51 + 41 / 20) := w807_delta_split_b hD

/-- **Residual slack case** (the wave8-G assembly remainder): for proper
`D` with `276 < D`, in the case where *no* prime divisor of `Mq` gives a
cofactor lift base at threshold `53/51`, the slack bound still holds.
The complementary lift case is proved below via `w12_slack77/75_of_lift_base`
(the general-`C` lift `w508_Psi_ge_lift_of_ge_add` at `C=−53/−51`, compiled in
`FitExcAlt`); the residual case is exactly where the Δ-split at `2202/2122`
(`w807_delta_split_a/b`), the μ_q bounds (`w807_mu_q19/23/29/31`) and the
Padé endpoints (`w606_phi57_quant` etc.) must be assembled. -/
def w15SlackResidual : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D →
      (∀ p : ℕ, p.Prime → p ∣ M * q →
        ¬ (2 * ((w8Cofactor D p : ℕ) : ℤ) + 53 ≤
          (Psi (w8Cofactor (M * q) p) (w8Cofactor D p + 1) : ℤ))) →
      (77 : ℤ) ≤ slack (M * q) D) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D →
      (∀ p : ℕ, p.Prime → p ∣ M * q →
        ¬ (2 * ((w8Cofactor D p : ℕ) : ℤ) + 51 ≤
          (Psi (w8Cofactor (M * q) p) (w8Cofactor D p + 1) : ℤ))) →
      (75 : ℤ) ≤ slack (M * q) D)

/-- βa `D>276` slack, modulo the residual case: lift prime ⇒
`w12_slack77_of_lift_base`; no lift prime ⇒ `w15SlackResidual`. -/
theorem w15_slack77_all_of_residual (hres : w15SlackResidual) :
    ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
      ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D →
      (77 : ℤ) ≤ slack (M * q) D := by
  intro M q hadm hpmax hβ D hD h47 h276
  have hadm0 := hadm
  obtain ⟨hq, hqn, -, hM0pos, -, -, -, -⟩ := hadm
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
  have hNne : M * q ≠ 0 := mul_ne_zero (by omega) (by have := hq.pos; omega)
  by_cases hEX : ∃ p : ℕ, p.Prime ∧ p ∣ M * q ∧
      2 * ((w8Cofactor D p : ℕ) : ℤ) + 53 ≤
        (Psi (w8Cofactor (M * q) p) (w8Cofactor D p + 1) : ℤ)
  · obtain ⟨p, hp, -, hbase⟩ := hEX
    exact w12_slack77_of_lift_base hNne (by omega) hp hDdvd hbase
  · apply hres.1 M q hadm0 hpmax hβ D hD h47 h276
    intro p hp hpdvd hbase
    exact hEX ⟨p, hp, hpdvd, hbase⟩

/-- βb `D>276` slack, modulo the residual case. -/
theorem w15_slack75_all_of_residual (hres : w15SlackResidual) :
    ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
      ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D →
      (75 : ℤ) ≤ slack (M * q) D := by
  intro M q hadm hpmax hβ D hD h47 h276
  have hadm0 := hadm
  obtain ⟨hq, hqn, -, hM0pos, -, -, -, -⟩ := hadm
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
  have hNne : M * q ≠ 0 := mul_ne_zero (by omega) (by have := hq.pos; omega)
  by_cases hEX : ∃ p : ℕ, p.Prime ∧ p ∣ M * q ∧
      2 * ((w8Cofactor D p : ℕ) : ℤ) + 51 ≤
        (Psi (w8Cofactor (M * q) p) (w8Cofactor D p + 1) : ℤ)
  · obtain ⟨p, hp, -, hbase⟩ := hEX
    exact w12_slack75_of_lift_base hNne (by omega) hp hDdvd hbase
  · apply hres.2 M q hadm0 hpmax hβ D hD h47 h276
    intro p hp hpdvd hbase
    exact hEX ⟨p, hp, hpdvd, hbase⟩

/-- **`w12StepCost53` modulo the one residual slack prop**: slack clauses by
lift/residual split above; sharp excess clauses proved unconditionally in
`w15_excess_betaA/B`. -/
theorem w15_w12StepCost53_of_residual (hres : w15SlackResidual) : w12StepCost53 :=
  ⟨w15_slack77_all_of_residual hres, w15_slack75_all_of_residual hres,
    fun M q hadm hpmax hβ => w15_excess_betaA hadm hpmax hβ,
    fun M q hadm hpmax hβ => w15_excess_betaB hadm hpmax hβ⟩

/-- `w8FitExc` modulo `w15SlackResidual`. -/
theorem w15_w8FitExc_of_residual (hres : w15SlackResidual) : w8FitExc :=
  w12_w8FitExc (w15_w12StepCost53_of_residual hres)

/-! ## Phase 2: exact-sum lift + Δ components (comparison with w14 residual)

`w14StepCostResidual` (wave14_04, scratch-compiled) is the decomposed form:
exact-sum lift clause, mid-range clause, large-`D` StepData clause, `Δ=1`
exclusion, `Δ≤0` slack clause, sharp excess — for the stronger target
`w12StepCostFit`. Our `w15SlackResidual` is the lumped single-cofactor form
for the weaker `w12StepCost53`. The exact-sum lift below (adapted from
`w14_Psi_ge_exact_sum`/`w14_slack_of_exactSum`, wave14_04) is the correct
lift form: the single-cofactor base `Ψ'_{A_p}(d_p) ≥ 2d_p+53` used in
`w15SlackResidual`'s antecedent is false in general, so the w14
decomposition is strictly more tractable. We adopt it as `w15ResidualDecomp`
(with the large clause in slack-conclusion form, i.e. w14's StepData clause
composed with their compiled `w14_residual_of_stepdata_all`), prove the
`Δ≤0` partial bound (`slack ≥ 24 − Δ_G`) and the `Δ=1` parity reduction
(every exponent even), and assemble `w12StepCost53` from the decomposition. -/

/-- Exact-sum decomposition (adapted from `w14_Psi_ge_exact_sum`, wave14_04). -/
theorem w15_Psi_ge_exact_sum {A p a d i : ℕ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hi : i ≤ a) :
    (∑ t ∈ Finset.range (i + 1), p ^ (i - t) * Psi A (d * p ^ t + 1))
      ≤ Psi (A * p ^ a) (d * p ^ i + 1) := by
  classical
  set U : ℕ → Finset ℕ := fun j =>
    (A.divisors.filter (fun e => e ≤ d * p ^ (i - j))).image (fun e => e * p ^ j) with hU
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (i + 1)) : Set ℕ) U := by
    intro j1 _ j2 _ hjne
    show Disjoint (U j1) (U j2)
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [hU, Finset.mem_image, Finset.mem_filter] at hn1 hn2
    obtain ⟨e1, he1, h1⟩ := hn1
    obtain ⟨e2, he2, h2⟩ := hn2
    have hinj := mul_pow_inj hp hpA he1.1 he2.1 (h1.trans h2.symm)
    exact hjne hinj.2
  have hsub : (Finset.range (i + 1)).biUnion U
      ⊆ (A * p ^ a).divisors.filter (fun n => n ≤ d * p ^ i) := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    obtain ⟨j, hj, hn⟩ := hn
    rw [Finset.mem_range] at hj
    simp only [hU, Finset.mem_image, Finset.mem_filter] at hn
    obtain ⟨e, ⟨heA, hed⟩, rfl⟩ := hn
    have hjle : j ≤ i := by omega
    have hdvd : e * p ^ j ∣ A * p ^ a :=
      Nat.mul_dvd_mul (Nat.mem_divisors.mp heA).1
        (pow_dvd_pow p (le_trans hjle hi))
    have hle : e * p ^ j ≤ d * p ^ i := by
      calc e * p ^ j ≤ (d * p ^ (i - j)) * p ^ j :=
            Nat.mul_le_mul_right _ hed
        _ = d * p ^ i := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjle]
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdvd, mul_ne_zero hA (pow_ne_zero a hp.ne_zero)⟩, hle⟩
  have hsumU : ((Finset.range (i + 1)).biUnion U).sum id
      = ∑ t ∈ Finset.range (i + 1), p ^ (i - t) * Psi A (d * p ^ t + 1) := by
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ j ∈ Finset.range (i + 1),
        ∑ n ∈ U j, n = p ^ j * Psi A (d * p ^ (i - j) + 1) := by
      intro j _
      have hinj : Set.InjOn (fun e => e * p ^ j)
          ↑(A.divisors.filter (fun e => e ≤ d * p ^ (i - j))) := by
        intro x _ y _ hxy
        exact Nat.mul_right_cancel (pow_pos hp.pos j) hxy
      simp only [hU, Finset.sum_image hinj, id_eq]
      rw [← Finset.sum_mul, mul_comm, Psi_eq_sum_filter A (d * p ^ (i - j))] <;> rfl
    simp only [id_eq]
    rw [Finset.sum_congr rfl hterm]
    have hrefl := Finset.sum_range_reflect
      (fun t => p ^ (i - t) * Psi A (d * p ^ t + 1)) (i + 1)
    rw [← hrefl]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : i + 1 - 1 - j = i - j := by omega
    have h2 : i - (i - j) = j := by omega
    rw [h1, h2]
  rw [Psi_eq_sum_filter (A * p ^ a) (d * p ^ i), ← hsumU]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => Nat.zero_le n)

theorem w15_decomp_eq {N D p : ℕ} (hN : N ≠ 0) (hD0 : D ≠ 0) (hp : p.Prime)
    (hDN : D ∣ N) :
    w8Cofactor N p ≠ 0 ∧ ¬ p ∣ w8Cofactor N p ∧
      N = w8Cofactor N p * p ^ N.factorization p ∧
      D = w8Cofactor D p * p ^ D.factorization p ∧
      D.factorization p ≤ N.factorization p := by
  have hpowM : p ^ N.factorization p ∣ N :=
    (hp.pow_dvd_iff_le_factorization hN).mpr (le_refl _)
  have hpowD : p ^ D.factorization p ∣ D :=
    (hp.pow_dvd_iff_le_factorization hD0).mpr (le_refl _)
  have hmulM : w8Cofactor N p * p ^ N.factorization p = N :=
    Nat.div_mul_cancel hpowM
  have hmulD : w8Cofactor D p * p ^ D.factorization p = D :=
    Nat.div_mul_cancel hpowD
  refine ⟨?_, ?_, hmulM.symm, hmulD.symm, ?_⟩
  · intro hA; rw [hA] at hmulM; simp at hmulM; exact hN hmulM.symm
  · intro hpA
    obtain ⟨k, hk⟩ := hpA
    have h1 : p ^ (N.factorization p + 1) ∣ N := by
      refine ⟨k, ?_⟩
      calc N = w8Cofactor N p * p ^ N.factorization p := hmulM.symm
        _ = (p * k) * p ^ N.factorization p := by rw [hk]
        _ = p ^ (N.factorization p + 1) * k := by rw [pow_succ]; ring
    have h2 := (hp.pow_dvd_iff_le_factorization hN).mp h1
    omega
  · exact (Nat.factorization_le_iff_dvd hD0 hN).mpr hDN p

/-- Exact-sum lift, cofactor form (adapted from `w14_slack_of_exactSum`). -/
theorem w15_slack_of_exactSum {N D p K : ℕ} (hN : N ≠ 0) (hD0 : D ≠ 0)
    (hp : p.Prime) (hDN : D ∣ N)
    (hsum : 2 * D + K ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
      p ^ (D.factorization p - t)
        * Psi (w8Cofactor N p) (w8Cofactor D p * p ^ t + 1)) :
    (K : ℤ) + 24 ≤ slack N D := by
  obtain ⟨hA, hpA, hNeq, hDeq, hia⟩ := w15_decomp_eq hN hD0 hp hDN
  have hex := w15_Psi_ge_exact_sum hA hp hpA hia
    (A := w8Cofactor N p) (a := N.factorization p)
    (d := w8Cofactor D p) (i := D.factorization p)
  rw [← hNeq, ← hDeq] at hex
  have hexZ : ((∑ t ∈ Finset.range (D.factorization p + 1),
      p ^ (D.factorization p - t)
        * Psi (w8Cofactor N p) (w8Cofactor D p * p ^ t + 1) : ℕ) : ℤ)
      ≤ (Psi N (D + 1) : ℤ) := by exact_mod_cast hex
  have hsumZ : ((2 * D + K : ℕ) : ℤ)
      ≤ ((∑ t ∈ Finset.range (D.factorization p + 1),
      p ^ (D.factorization p - t)
        * Psi (w8Cofactor N p) (w8Cofactor D p * p ^ t + 1) : ℕ) : ℤ) := by
    exact_mod_cast hsum
  unfold slack
  push_cast at hsumZ
  linarith

/-- `Ψ'_N(D) ≥ σ(D)` for `D ∣ N`: the divisors of `D` up to `D` are among
the divisors of `N` up to `D`. Gives the `Δ≤0` partial bound below. -/
theorem w15_Psi_ge_sigma {N D : ℕ} (hN : N ≠ 0) (hD0 : 0 < D) (hDN : D ∣ N) :
    sigma D ≤ Psi N (D + 1) := by
  rw [Psi_eq_sum_filter]
  have hsub : D.divisors ⊆ N.divisors.filter (fun e => e ≤ D) := by
    intro e he
    rw [Nat.mem_divisors] at he
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_trans he.1 hDN, hN⟩, Nat.le_of_dvd hD0 he.1⟩
  unfold sigma
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => Nat.zero_le e)

/-- Slack lower bound in terms of `Δ_G = 2D − σ(D)`: `slack ≥ 24 − Δ_G`. -/
theorem w15_slack_ge_sigma_sub {N D : ℕ} (hN : N ≠ 0) (hD0 : 0 < D) (hDN : D ∣ N) :
    (sigma D : ℤ) - 2 * (D : ℤ) + 24 ≤ slack N D := by
  have h := w15_Psi_ge_sigma hN hD0 hDN
  have hZ : ((sigma D : ℕ) : ℤ) ≤ (Psi N (D + 1) : ℤ) := by exact_mod_cast h
  unfold slack
  linarith

/-- `Δ≤0` partial component: `2D ≤ σ(D)` gives `24 ≤ slack`
(the full `Δ≤0` clause needs `≥77/75`; the gap is the predecessor argument). -/
theorem w15_slack_ge_24_of_delta_le_zero {N D : ℕ} (hN : N ≠ 0) (hD0 : 0 < D)
    (hDN : D ∣ N) (hΔ : 2 * D ≤ sigma D) : (24 : ℤ) ≤ slack N D := by
  have h1 := w15_slack_ge_sigma_sub hN hD0 hDN
  have h2 : ((2 * D : ℕ) : ℤ) ≤ ((sigma D : ℕ) : ℤ) := by exact_mod_cast hΔ
  push_cast at h2
  linarith

/-- Parity of `σ(p^e)` for odd prime `p`: odd iff `e` even. -/
theorem w15_odd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    Odd (sigma (p ^ e)) ↔ Even e := by
  rw [sigma_prime_pow_sum hp, Nat.odd_iff]
  have hmod : (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
    rw [Finset.sum_nat_mod]
    have h1 : ∀ i ∈ Finset.range (e + 1), (p ^ i) % 2 = 1 :=
      fun i _ => Nat.odd_iff.mp hpodd.pow
    rw [Finset.sum_congr rfl h1]
    simp
  rw [hmod, Nat.even_iff]
  omega

/-- `Δ=1` parity reduction: `σ(D)+1 = 2D` with `D` odd forces every
exponent of `D` even (`D` a perfect square). The `Δ=1` exclusion clause
then reduces to ruling out squares in the residual case. -/
theorem w15_delta1_even_factorization {D : ℕ} (hDodd : Odd D)
    (hΔ : sigma D + 1 = 2 * D) : ∀ p : ℕ, Even (D.factorization p) := by
  intro p
  by_cases hpD : p ∈ D.primeFactors
  · have hp := Nat.prime_of_mem_primeFactors hpD
    have hpdvd : p ∣ D := (Nat.mem_primeFactors.mp hpD).2.1
    have hpodd : Odd p := by
      rcases hp.eq_two_or_odd with h2 | h2
      · subst h2
        exact absurd (even_iff_two_dvd.mpr hpdvd) (Nat.not_even_iff_odd.mpr hDodd)
      · exact Nat.odd_iff.mpr h2
    have hDne : D ≠ 0 := by obtain ⟨k, hk⟩ := hDodd; omega
    have hσodd : Odd (sigma D) := by
      obtain ⟨k, hk⟩ := hDodd
      exact ⟨D - 1, by omega⟩
    have hfactor_odd : Odd (sigma (p ^ D.factorization p)) := by
      by_contra hnot
      have heven : Even (sigma (p ^ D.factorization p)) := Nat.not_odd_iff_even.mp hnot
      obtain ⟨k, hk⟩ := heven
      have hdvd : sigma (p ^ D.factorization p) ∣ sigma D := by
        rw [w15_sigma_eq_prod hDne]
        exact Finset.dvd_prod_of_mem _ hpD
      obtain ⟨t, ht⟩ := hdvd
      exact (Nat.not_even_iff_odd.mpr hσodd) ⟨k * t, by rw [ht, hk]; ring⟩
    exact (w15_odd_sigma_prime_pow hp hpodd).mp hfactor_odd
  · have h0 : D.factorization p = 0 := by
      by_contra hne
      apply hpD
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hne
    rw [h0]
    exact ⟨0, rfl⟩

/-- **Decomposed residual** (w14 form, large clause in slack-conclusion form):
exact-sum lift, mid range, large `Δ≥2` slack, `Δ=1` exclusion, `Δ≤0` slack,
sharp excess. Compare `w14StepCostResidual` (wave14_04): identical except
the large clause there is `w14StepData` (StepData existence) rather than its
slack conclusion via `w14_residual_of_stepdata_all`; and `w14` targets the
stronger `w12StepCostFit`. Our lumped `w15SlackResidual` follows from this
decomposition (`w15SlackResidual_of_decomp` below) but not conversely. -/
def w15ResidualDecomp : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    (∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D → w8LiftCase D →
      ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p ∧
        2 * D + 53 ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t)
            * Psi (w8Cofactor (M * q) p) (w8Cofactor D p * p ^ t + 1)) ∧
    (∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D → D ≤ 100000000 →
      w8ResidualCase D → (77 : ℤ) ≤ slack (M * q) D) ∧
    (∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D → (77 : ℤ) ≤ slack (M * q) D) ∧
    (∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 1 = 2 * D → False) ∧
    (∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → (77 : ℤ) ≤ slack (M * q) D) ∧
    27 + 2 * (M * q) ≤ sigma (M * q)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    (∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D → w8LiftCase D →
      ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p ∧
        2 * D + 51 ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t)
            * Psi (w8Cofactor (M * q) p) (w8Cofactor D p * p ^ t + 1)) ∧
    (∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D → D ≤ 100000000 →
      w8ResidualCase D → (75 : ℤ) ≤ slack (M * q) D) ∧
    (∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D → (75 : ℤ) ≤ slack (M * q) D) ∧
    (∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 1 = 2 * D → False) ∧
    (∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → (75 : ℤ) ≤ slack (M * q) D) ∧
    26 + 2 * (M * q) ≤ sigma (M * q))

theorem w15_slack77_of_decomp (hdec : w15ResidualDecomp) :
    ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
      ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D →
      (77 : ℤ) ≤ slack (M * q) D := by
  intro M q hadm hpmax hβ D hD h47 h276
  have hA := hdec.1 M q hadm hpmax hβ
  obtain ⟨hlift, hmid, hlarge, hdelta1, habund, -⟩ := hA
  obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hD
  have hMq0 : M * q ≠ 0 := by
    obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
    exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
  have hD0 : D ≠ 0 := by omega
  rcases w8_lift_or_residual D with hl | hr
  · obtain ⟨p, hp, -, -, hsum⟩ := hlift D hD h47 h276 hl
    have h := w15_slack_of_exactSum hMq0 hD0 hp hDdvd hsum (p := p) (K := 53)
    norm_num at h ⊢
    linarith [h]
  · by_cases hle : D ≤ 100000000
    · exact hmid D hD h47 h276 hle hr
    · have hgt : 100000000 < D := by omega
      by_cases hσ2 : sigma D + 2 ≤ 2 * D
      · exact hlarge D hD hgt hr hσ2
      · by_cases hσ1 : sigma D + 1 = 2 * D
        · exact (hdelta1 D hD hgt hr hσ1).elim
        · have hσge : 2 * D ≤ sigma D := by omega
          exact habund D hD hgt hr hσge

theorem w15_slack75_of_decomp (hdec : w15ResidualDecomp) :
    ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
      ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D →
      (75 : ℤ) ≤ slack (M * q) D := by
  intro M q hadm hpmax hβ D hD h47 h276
  have hB := hdec.2 M q hadm hpmax hβ
  obtain ⟨hlift, hmid, hlarge, hdelta1, habund, -⟩ := hB
  obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hD
  have hMq0 : M * q ≠ 0 := by
    obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
    exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
  have hD0 : D ≠ 0 := by omega
  rcases w8_lift_or_residual D with hl | hr
  · obtain ⟨p, hp, -, -, hsum⟩ := hlift D hD h47 h276 hl
    have h := w15_slack_of_exactSum hMq0 hD0 hp hDdvd hsum (p := p) (K := 51)
    norm_num at h ⊢
    linarith [h]
  · by_cases hle : D ≤ 100000000
    · exact hmid D hD h47 h276 hle hr
    · have hgt : 100000000 < D := by omega
      by_cases hσ2 : sigma D + 2 ≤ 2 * D
      · exact hlarge D hD hgt hr hσ2
      · by_cases hσ1 : sigma D + 1 = 2 * D
        · exact (hdelta1 D hD hgt hr hσ1).elim
        · have hσge : 2 * D ≤ sigma D := by omega
          exact habund D hD hgt hr hσge

/-- Decomposition ⟹ `w12StepCost53` (sharp excess is `w15_excess_*`). -/
theorem w15_w12StepCost53_of_decomp (hdec : w15ResidualDecomp) : w12StepCost53 :=
  ⟨w15_slack77_of_decomp hdec, w15_slack75_of_decomp hdec,
    fun M q hadm hpmax hβ => w15_excess_betaA hadm hpmax hβ,
    fun M q hadm hpmax hβ => w15_excess_betaB hadm hpmax hβ⟩

/-- Decomposition ⟹ lumped residual `w15SlackResidual` (the decomp slack
clauses are unconditional in the cofactor-base antecedent). -/
theorem w15SlackResidual_of_decomp (hdec : w15ResidualDecomp) : w15SlackResidual :=
  ⟨fun M q hadm hpmax hβ D hD h47 h276 _ =>
      w15_slack77_of_decomp hdec M q hadm hpmax hβ D hD h47 h276,
   fun M q hadm hpmax hβ D hD h47 h276 _ =>
      w15_slack75_of_decomp hdec M q hadm hpmax hβ D hD h47 h276⟩

end Erdos470
