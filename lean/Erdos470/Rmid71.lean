import Erdos470.JumpA1
import Mathlib.Tactic

/-!
# Wave-7 W7-A: (Rmid71) components at threshold 71

Imports `Erdos470.JumpA1` (hence `RmidResid`, `RmidBase`, `Rmid`, `Slack`).

Exact T2a form (wave5_07_assembly.md §4, corrected range: the assembly
only invokes the step for `D > 47`, since `D ≤ 47` is in the Base47 batch;
the literal `∀ e, q ≤ e ≤ M` form is false at small `e≤47`, e.g.
`(M,q,e)=(135,7,9)` — see wave7_01_Rmid71.md §0):

  (Rmid71*)  ∀ e ∣ M, q ≤ e ≤ M, 47 < e:
             71 ≤ slack M e + q • Psi M (e/q + 1)   (= slack (M*q) e)

i.e. `Ψ'_{Mq}(e) ≥ 2e + 47` (`Psi_mul_prime_le` / `slack_mul_prime`).

Proved here (all constant-shifted versions of integrated lemmas, constants
cancel in propagation):
* `slack71_mul_prime_ge_step`: propagation at threshold 71
  (`slack_{Mq}(s) ≥ 71` and budget `e ≤ 2s + (slack-71)` give `≥71` at `e`).
* `rmid71_of_margin47_k1` (BASE71, `e < 2q`): margin47 `Psi M q ≥ q+47` gives 71.
* `rmid71_of_a_bound` / `rmid71_of_floor_dvd` (floor ≥ 2 subcase):
  `a ∣ M`, `2 ≤ a ≤ e/q`, `e+47 ≤ Ψ'_M(q-1) + q(a+1)` gives 71;
  in particular `e/q ∣ M` and `Ψ'_M(q-1) ≥ 47` suffice.
* `jump71_iff_psi`: JUMP71 at `(s,e)` ⟺ `Ψ'_M(s) + qΨ'_M(⌊s/q⌋) ≥ e+47`.
* `slack_Mq_M_ge_71_of_bound`: top71 criterion (71-version of
  `slack_Mq_M_nonneg_of_bound`): `d(M)+47 ≤ qΨ'_M(⌊M/q⌋)` gives `71 ≤ slack (M*q) M`.
* `Psi_ge_sigma_add_of_extra`: extra-divisor bound
  `Ψ'_M(⌊M/q⌋) ≥ σ(co) + t` for `co ∣ M`, `co ≤ M/q`, `t ∣ M`, `t ≤ M/q`, `t ∤ co`.
* `slack_Mq_M_ge_71_of_sigma_co_bound`: top71 from `d+47 ≤ q·σ(co)`.
-/

namespace Erdos470

/-- Propagation at threshold 71, from `slack_mul_prime_ge_step` (Rmid.lean):
`slack_{Mq}(e) ≥ slack_{Mq}(s) + 2s − e`; hence `slack_{Mq}(s) ≥ 71` and
`e ≤ 2s + (slack_{Mq}(s) − 71)` imply `slack_{Mq}(e) ≥ 71`. -/
theorem slack71_mul_prime_ge_step {M q s e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (hse : s < e) (he : e ∣ M)
    (hs : 71 ≤ slack (M * q) s)
    (hle : (e : ℤ) ≤ 2 * (s : ℤ) + (slack (M * q) s - 71)) :
    71 ≤ slack (M * q) e := by
  have h := slack_mul_prime_ge_step hq hqM hM hse he
  linarith

/-- **BASE71 (`e < 2q`, i.e. `e/q = 1`) from margin47**: if
`Psi M q ≥ q + 47` (i.e. `Ψ'_M(q-1) ≥ q+47`) and `q ≤ e ∣ M`, `e/q = 1`, then
`slack_{Mq}(e) ≥ 71`. Generalises `rmid_of_margin1` (RmidBase.lean) with
`q+2 ↦ q+47` and threshold `0 ↦ 71`: `Ψ'_M(e) ≥ Ψ'_M(q-1)+e`,
`q·Ψ'_M(1) = q`, so slack ≥ `2q+71−e ≥ 72` since `e ≤ 2q−1`. -/
theorem rmid71_of_margin47_k1 {M q e : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (he : e ∣ M) (hge : q ≤ e) (hk1 : e / q = 1)
    (hmargin : q + 47 ≤ Psi M q) :
    71 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have hq0 : 0 < q := hq.pos
  have hlt : e < 2 * q := by
    have h1 : e / q < 2 := by omega
    have := Nat.div_lt_iff_lt_mul hq0 |>.mp h1
    omega
  have h1 : Psi M q + e ≤ Psi M (e + 1) := Psi_add_le_q hM hq0 hge he
  have hPsi2 : Psi M (e / q + 1) = 1 := by rw [hk1]; exact Psi_two_eq_one hM
  have h1Z : (Psi M q : ℤ) + (e : ℤ) ≤ (Psi M (e + 1) : ℤ) := by exact_mod_cast h1
  have hmZ : ((q + 47 : ℕ) : ℤ) ≤ (Psi M q : ℤ) := by exact_mod_cast hmargin
  have hleZ : (e : ℤ) ≤ 2 * (q : ℤ) - 1 := by
    have h1 : (e : ℤ) < 2 * (q : ℤ) := by exact_mod_cast hlt
    omega
  rw [hPsi2]
  unfold slack
  push_cast at hmZ ⊢
  linarith

/-- **`a`-bound at threshold 71**: divisor `a ∣ M`, `2 ≤ a ≤ ⌊e/q⌋`, and
`e + 47 ≤ Ψ'_M(q-1) + q(a+1)` imply `slack_{Mq}(e) ≥ 71`. -/
theorem rmid71_of_a_bound {M q e a : ℕ} (hM : M ≠ 0) (hq0 : 0 < q)
    (he : e ∣ M) (hge : q ≤ e) (ha : a ∣ M) (ha2 : 2 ≤ a) (hale : a ≤ e / q)
    (hbound : (e : ℤ) + 47 ≤ (Psi M q : ℤ) + (q : ℤ) * ((a : ℤ) + 1)) :
    71 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have h1 : Psi M q + e ≤ Psi M (e + 1) := Psi_add_le_q hM hq0 hge he
  have h2 : a + 1 ≤ Psi M (a + 1) := Psi_ge_add_one_of_dvd hM ha ha2
  have h3 : Psi M (a + 1) ≤ Psi M (e / q + 1) := Psi_mono_succ hale
  have h1Z : (Psi M q : ℤ) + (e : ℤ) ≤ (Psi M (e + 1) : ℤ) := by exact_mod_cast h1
  have h23Z : (a : ℤ) + 1 ≤ (Psi M (e / q + 1) : ℤ) := by
    exact_mod_cast le_trans h2 h3
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have hmul : (q : ℤ) * ((a : ℤ) + 1) ≤ (q : ℤ) * (Psi M (e / q + 1) : ℤ) :=
    mul_le_mul_of_nonneg_left h23Z hqZ
  unfold slack
  linarith

/-- **Floor ≥ 2 subcase at 71**: if `k := ⌊e/q⌋ ≥ 2` divides `M` and
`Ψ'_M(q-1) ≥ 47`, then `slack_{Mq}(e) ≥ 71` (take `a = k` in
`rmid71_of_a_bound`; `q(k+1) > e`). -/
theorem rmid71_of_floor_dvd {M q e : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (he : e ∣ M) (hge : q ≤ e) (hk2 : 2 ≤ e / q) (hk : e / q ∣ M)
    (hS : 47 ≤ Psi M q) :
    71 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have hq0 : 0 < q := hq.pos
  have hmod : e % q < q := Nat.mod_lt e hq0
  have heq : e % q + q * (e / q) = e := Nat.mod_add_div e q
  have hboundZ : (e : ℤ) + 47 ≤ (Psi M q : ℤ) + (q : ℤ) * (((e / q : ℕ) : ℤ) + 1) := by
    have hSZ : (47 : ℤ) ≤ (Psi M q : ℤ) := by exact_mod_cast hS
    have hmodZ : ((e % q : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast hmod
    have heqZ : ((e % q : ℕ) : ℤ) + (q : ℤ) * ((e / q : ℕ) : ℤ) = (e : ℤ) := by
      exact_mod_cast heq
    nlinarith
  exact rmid71_of_a_bound hM hq0 he hge hk hk2 (le_refl _) hboundZ

/-- **JUMP71 reformulation**: `slack_{Mq}(s) ≥ 71 + (e − 2s)` (the hypothesis
needed to propagate 71 from `s` to `e`) iff
`Ψ'_M(s) + q·Ψ'_M(⌊s/q⌋) ≥ e + 47`. (71-version of `jump_iff_psi`:
`e − 24 ↦ e + 47`.) -/
theorem jump71_iff_psi {M q s e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0) :
    (71 ≤ slack (M * q) s + 2 * (s : ℤ) - (e : ℤ)) ↔
      ((e : ℤ) + 47 ≤ (Psi M (s + 1) : ℤ) + (q : ℤ) * (Psi M (s / q + 1) : ℤ)) := by
  rw [slack_mul_prime hq hqM hM s]
  unfold slack
  constructor <;> intro h <;> linarith

/-- **Direct71 criterion at `e`** (decomposition form): `slack_{Mq}(e) ≥ 71`
iff `2e + 47 ≤ Ψ'_M(e) + q·Ψ'_M(⌊e/q⌋)`. -/
theorem direct71_iff_psi {M q e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0) :
    (71 ≤ slack (M * q) e) ↔
      (2 * (e : ℤ) + 47 ≤ (Psi M (e + 1) : ℤ) + (q : ℤ) * (Psi M (e / q + 1) : ℤ)) := by
  rw [slack_mul_prime hq hqM hM e]
  unfold slack
  constructor <;> intro h <;> linarith

/-- **(R2-top71) criterion**: `slack_{Mq}(M) ≥ 71` follows from
`d(M) + 47 ≤ q·Ψ'_M(⌊M/q⌋)`, where `d(M) = 2M − σ(M)`. (71-version of
`slack_Mq_M_nonneg_of_bound`, JumpA1.lean.) -/
theorem slack_Mq_M_ge_71_of_bound {M q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0)
    (hbound : (2 * (M : ℤ) - (sigma M : ℤ)) + 47
      ≤ (q : ℤ) * (Psi M (M / q + 1) : ℤ)) :
    71 ≤ slack (M * q) M := by
  rw [slack_mul_prime hq hqM hM M]
  have hself : (Psi M (M + 1) : ℤ) = (sigma M : ℤ) := by
    exact_mod_cast Psi_self_eq_sigma hM
  unfold slack
  rw [hself]
  linarith

/-- **Extra-divisor bound**: for `co ∣ M` with `co ≤ M/q` and an extra
divisor `t ∣ M`, `t ≤ M/q`, `t ∤ co`: `σ(co) + t ≤ Ψ'_M(⌊M/q⌋)`. -/
theorem Psi_ge_sigma_add_of_extra {M q co t : ℕ} (hM : M ≠ 0)
    (hco : co ∣ M) (ht : t ∣ M) (hco_le : co ≤ M / q) (ht_le : t ≤ M / q)
    (htndiv : ¬ t ∣ co) :
    sigma co + t ≤ Psi M (M / q + 1) := by
  have hco0 : co ≠ 0 := by
    rintro rfl
    exact htndiv (dvd_zero t)
  have htmem : t ∉ co.divisors := by
    intro hmem
    exact htndiv (Nat.dvd_of_mem_divisors hmem)
  set S := insert t co.divisors with hSdef
  have hsum : S.sum id = sigma co + t := by
    rw [hSdef, Finset.sum_insert htmem]
    simp [Nat.add_comm, sigma]
  have hsub : S ⊆ M.divisors := by
    intro x hx
    rw [hSdef, Finset.mem_insert] at hx
    rw [Nat.mem_divisors]
    rcases hx with rfl | hx
    · exact ⟨ht, hM⟩
    · exact ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) hco, hM⟩
  have hlt : ∀ x ∈ S, x < M / q + 1 := by
    intro x hx
    rw [hSdef, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · omega
    · have hxd : x ∣ co := Nat.dvd_of_mem_divisors hx
      have hco_pos : 0 < co := Nat.pos_of_ne_zero hco0
      have hxle : x ≤ co := Nat.le_of_dvd hco_pos hxd
      omega
  have h := Psi_ge_sum hsub hlt
  rw [hsum] at h
  exact h

/-- **Top71 from a `co`-bound**: if `co ∣ M`, `co ≤ M/q`, and
`d(M) + 47 ≤ q·σ(co)`, then `slack_{Mq}(M) ≥ 71`. -/
theorem slack_Mq_M_ge_71_of_sigma_co_bound {M q co : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (hco : co ∣ M) (hco_le : co ≤ M / q)
    (hbound : (2 * (M : ℤ) - (sigma M : ℤ)) + 47 ≤ (q : ℤ) * (sigma co : ℤ)) :
    71 ≤ slack (M * q) M := by
  have hPsi : sigma co ≤ Psi M (M / q + 1) := by
    have h1 : sigma co ≤ Psi M (co + 1) := sigma_le_Psi_of_dvd hM hco
    have h2 : Psi M (co + 1) ≤ Psi M (M / q + 1) := Psi_mono_succ hco_le
    exact le_trans h1 h2
  have hPsiZ : (q : ℤ) * (sigma co : ℤ) ≤ (q : ℤ) * (Psi M (M / q + 1) : ℤ) := by
    have h1 : ((sigma co : ℕ) : ℤ) ≤ (Psi M (M / q + 1) : ℤ) := by exact_mod_cast hPsi
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  exact slack_Mq_M_ge_71_of_bound hq hqM hM (le_trans hbound hPsiZ)

/-- **Top71 from the wave5#04 bound plus an extra divisor**: if
`d(M) ≤ q·σ(co)` (the wave5#04 direct-top conclusion `γδ ≤ I(co)` in
integer form), `co ∣ M`, `co ≤ M/q`, and an extra divisor `t ∣ M`,
`t ≤ M/q`, `t ∤ co` with `q·t ≥ 47`, then `slack_{Mq}(M) ≥ 71`. -/
theorem slack_Mq_M_ge_71_of_wave5_bound_and_extra {M q co t : ℕ}
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0)
    (hco : co ∣ M) (ht : t ∣ M) (hco_le : co ≤ M / q) (ht_le : t ≤ M / q)
    (htndiv : ¬ t ∣ co)
    (hwave5 : (2 * (M : ℤ) - (sigma M : ℤ)) ≤ (q : ℤ) * (sigma co : ℤ))
    (hqt : 47 ≤ (q : ℤ) * (t : ℤ)) :
    71 ≤ slack (M * q) M := by
  have hextra := Psi_ge_sigma_add_of_extra hM hco ht hco_le ht_le htndiv
  have hextraZ : (q : ℤ) * ((sigma co + t : ℕ) : ℤ)
      ≤ (q : ℤ) * (Psi M (M / q + 1) : ℤ) := by
    have h1 : ((sigma co + t : ℕ) : ℤ) ≤ (Psi M (M / q + 1) : ℤ) := by exact_mod_cast hextra
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hbound : (2 * (M : ℤ) - (sigma M : ℤ)) + 47
      ≤ (q : ℤ) * (Psi M (M / q + 1) : ℤ) := by
    push_cast at hextraZ
    nlinarith [hwave5, hqt, hextraZ]
  exact slack_Mq_M_ge_71_of_bound hq hqM hM hbound

end Erdos470
