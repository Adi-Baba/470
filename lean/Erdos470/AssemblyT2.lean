import Erdos470.Rmid
import Erdos470.BatchSeed

/-!
# Wave-5 #07: corrected Regime-I assembly glue (T2)

Scratch only. Imports integrated `Erdos470.Rmid` (`slack_mul_prime`,
`slack_qe_eq`, `margin_eq_slack_sub`, `Psi_succ_dvd_wave2`,
`Psi_mul_prime_le`) and `Erdos470.BatchSeed` (`extend_list`), which in turn
pull `Sumset.extend` (`Regime2`), `cap`/`sum_properDivisors` (`Fringe`).

Content (all proved, no `sorry`):
* `Psi_one_eq_zero`: `Psi M 1 = 0`.
* `slack_mul_prime_of_lt`: for `e < q`, `slack (M*q) e = slack M e`
  (the `D < q` M-branch: no `q`-multiples `≤ e`).
* `slack_ge_iff_Psi_ge`: for `D ∣ N`, `slack N D ≥ 2K+23 ⟺ Psi N D ≥ D+2K-1`
  (strict `Psi`).  This is the correct constant translation: the symmetric
  band induction needs `2K+23`, NOT `0`.  (PROOF_STATUS §1.2's invariant
  `[K, K-1+Ψ_N(D)]` as printed exceeds the total sum `Ψ_N(D)` for `K > 1`;
  see wave5_07_assembly.md §2.)
* `extend_step_of_fit`: one symmetric-band extension step: if
  `[K, T-K] ⊆ Sumset S` with `T = ∑ S`, `d ∉ S` and `d + 2K ≤ T + 1`, then
  `[K, T+d-K] ⊆ Sumset (insert d S)`.  Directly `Sumset.extend`.
* `coverage_list_of_prefix_fit`: list form via integrated `extend_list`:
  prefix-fit in slack form (`d + 2K ≤ W0 + (prefix sum) + 1`) gives
  `[K, W0-K+l.sum] ⊆ Sumset (S0 ∪ l.toFinset)`.
* `pseudoperfect_of_band`: band `[K, cap N - K] ⊆ Sumset N.properDivisors`
  plus `K ≤ N`, `K ≤ E(N) = σ(N)-2N` (with `2N ≤ σ(N)`) gives
  `Pseudoperfect N`, via `N ∈ [K, cap N - K]` and complementation
  (`cap N - N = E(N)`).
* Branch translations: M-branch fit is `slack_mul_prime` rewritten;
  q-branch fit is `margin ≥ 2K-1` via integrated `margin_eq_slack_sub`.
-/

namespace Erdos470

open Finset

/-- `Psi M 1 = 0`: no divisor is `< 1`. -/
theorem Psi_one_eq_zero {M : ℕ} (hM : M ≠ 0) : Psi M 1 = 0 := by
  unfold Psi
  apply Finset.sum_eq_zero
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hM)
  simp [hdpos]

/-- `D < q` M-branch: `slack (M*q) D = slack M D` (no `q`-multiple is `≤ D`). -/
theorem slack_mul_prime_of_lt {M q e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0)
    (he : e < q) :
    slack (M * q) e = slack M e := by
  rw [slack_mul_prime hq hqM hM e]
  have hdiv : e / q = 0 := Nat.div_eq_of_lt he
  rw [hdiv, Psi_one_eq_zero hM]
  simp

/-- Correct constant translation: for `D ∣ N`,
`slack N D ≥ 2K+23 ⟺ Psi N D ≥ D + 2K - 1` (strict `Psi`, in `ℤ`). -/
theorem slack_ge_iff_Psi_ge {N D K : ℕ} (hD : D ∣ N) (hN : N ≠ 0) :
    (2 * (K : ℤ) + 23 ≤ slack N D) ↔ ((D : ℤ) + 2 * (K : ℤ) - 1 ≤ (Psi N D : ℤ)) := by
  have hsucc := Psi_succ_dvd_wave2 hD hN
  have hZ : (Psi N (D + 1) : ℤ) = (Psi N D : ℤ) + (D : ℤ) := by exact_mod_cast hsucc
  unfold slack
  rw [hZ]
  constructor <;> intro h <;> linarith

/-- One symmetric-band extension step.  `T = ∑ S` is the total before `d`;
the fit condition is `d + 2K ≤ T + 1`, i.e. (by `slack_ge_iff_Psi_ge`, when
`S` is the set of divisors `< d`) `slack N d ≥ 2K+23`. -/
theorem extend_step_of_fit {S : Finset ℕ} {K T d : ℕ}
    (hbase : Set.Icc K (T - K) ⊆ Sumset S) (hd : d ∉ S)
    (hT : T = ∑ s ∈ S, s) (hfit : d + 2 * K ≤ T + 1) :
    Set.Icc K (T + d - K) ⊆ Sumset (insert d S) := by
  have hext : Set.Icc K ((T - K) + d) ⊆ Sumset (insert d S) := by
    apply Sumset.extend hbase hd
    omega
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  apply hext
  constructor
  · exact hx1
  · omega

/-- List coverage in slack/prefix-fit form, via integrated `extend_list`.
`hfit` is stated with prefix sums `l₁.sum` (elements added before `d`):
for `l` the increasing list of remaining divisors, `W0 + l₁.sum` is
`Psi N d` (strict sum of divisors `< d`), so `hfit` is exactly
`slack N d ≥ 2K+23` by `slack_ge_iff_Psi_ge`. -/
theorem coverage_list_of_prefix_fit {S0 : Finset ℕ} {K W0 : ℕ}
    (hbase : Set.Icc K (W0 - K) ⊆ Sumset S0)
    (l : List ℕ) (hnd : l.Nodup) (hdisj : ∀ d ∈ l, d ∉ S0)
    (hfit : ∀ (l₁ l₂ : List ℕ) (d : ℕ), l = l₁ ++ d :: l₂ →
      d + 2 * K ≤ W0 + l₁.sum + 1) :
    Set.Icc K (W0 - K + l.sum) ⊆ Sumset (S0 ∪ l.toFinset) := by
  have hfit' : ∀ (l₁ l₂ : List ℕ) (d : ℕ), l = l₁ ++ d :: l₂ →
      K + d ≤ (W0 - K) + l₁.sum + 1 := by
    intro l₁ l₂ d hd
    have h0 := hfit l₁ l₂ d hd
    omega
  exact extend_list hbase l hnd hdisj hfit'

/-- Pseudoperfect from a symmetric band: if `[K, cap N - K] ⊆ Σ(proper)` and
`K ≤ E(N)` (with the genuine `E(N) = σ(N) - 2N ≥ K`, `2N ≤ σ(N)`), and
`K ≤ N`, then `N ∈ [K, cap N - K]`, so `N ∈ Σ(proper)`, i.e. `Pseudoperfect N`. -/
theorem pseudoperfect_of_band {N K : ℕ}
    (hband : Set.Icc K (cap N - K) ⊆ Sumset N.properDivisors)
    (hN : K ≤ N) (hσ : 2 * N ≤ sigma N) (hE : K + 2 * N ≤ sigma N) :
    Pseudoperfect N := by
  have hmem : N ∈ Sumset N.properDivisors := by
    apply hband
    constructor
    · exact hN
    · -- N ≤ cap N - K = σ(N) - N - K, from K + 2N ≤ σ(N) ≤ ... (cap = σ - N)
      have hcap : cap N = sigma N - N := rfl
      omega
  obtain ⟨S, hSsub, hSsum⟩ := hmem
  refine ⟨S, ?_, ?_⟩
  · intro d hd
    have hd' : d ∈ N.properDivisors := hSsub hd
    exact Nat.mem_properDivisors.mp hd'
  · -- ∑ s ∈ S, s = S.sum id
    have hsumid : S.sum id = ∑ s ∈ S, s :=
      Finset.sum_congr rfl (fun x _ => rfl)
    rw [hsumid]
    exact hSsum

/-- M-branch fit translation (restatement of integrated `slack_mul_prime`). -/
theorem fit_Mbranch {M q e K : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0) :
    slack (M * q) e = slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) :=
  slack_mul_prime hq hqM hM e

/-- q-branch fit translation: `slack (M*q) (q*e) ≥ 2K+23 ⟺ margin ≥ 2K-1`,
where `margin = Psi (M*q) (q*e) - q*e` (integrated `margin_eq_slack_sub`). -/
theorem fit_qbranch {M q e K : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0)
    (he : e ∣ M) :
    (2 * (K : ℤ) + 23 ≤ slack (M * q) (q * e)) ↔
      (2 * (K : ℤ) - 1 ≤ (Psi (M * q) (q * e) : ℤ) - ((q * e : ℕ) : ℤ)) := by
  have h := margin_eq_slack_sub hM hq.ne_zero he
  constructor <;> intro hh <;> linarith [h]

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 8 printed theorems standard-3 only. -/
