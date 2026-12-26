import Erdos470.Slack
import Mathlib.Tactic

/-!
# Wave-2 W-B: (Rmid) — decomposition, propagation, proved subcases, §1.2a identity

Scratch only (not part of the project build). Imports `Erdos470.Slack`
(`slack`, `Psi`, `slack_one`, `star_le_25`, `star_of_div_le_eleven`,
`Psi_eq_sum_filter`, `Psi_ge_sum`, `slack_nonneg_iff_star` — all grep/#check-verified).

Notation (paper): `Ψ'_M(x) = Psi M (x+1)`, `slack M D = Ψ'_M(D) − 2D + 24`.
(Rmid) at `e ∣ M`, `q ≤ e < M` is the statement
`0 ≤ slack M e + q • Psi M (e/q + 1)`.

Proved here:
* exact decomposition `Psi (M*q) (e+1) = Psi M (e+1) + q • Psi M (e/q+1)` for
  prime `q ∤ M`, hence `(Rmid) ⟺ slack_{Mq}(e) ≥ 0`;
* **predecessor propagation**: for `s < e`, `e ∣ M`,
  `slack_{Mq}(s) + 2s − e ≤ slack_{Mq}(e)` — so (Rmid) at `e` follows from
  (Rmid) at any smaller divisor `s` with `e ≤ 2s + slack_{Mq}(s)`
  (no consecutiveness needed);
* subcases: `e ≤ 25`; `slack_M(e) ≥ 0` (incl. `M/e ≤ 11`, `d ≤ 24`);
  `q ≤ e < 2q` with `e ≤ q+25`; a `σ`-bound reduction;
* repaired §1.2a identity: `margin_{Mq}(qe) = Ψ'_M(qe) + q•Ψ'_M(e) − 2qe`
  (the printed margin `qM/3` remains false; the remaining inequality is
  `Ψ'_M(qe) + q•Ψ'_M(e) ≥ 2qe + 2`).
-/

namespace Erdos470

/-- A divisor of `M*q` (prime `q ∤ M`) is a divisor of `M` or `q` times one. -/
theorem dvd_mul_prime_split {M q d : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hd : d ∣ M * q) : d ∣ M ∨ ∃ d', d' ∣ M ∧ d = q * d' := by
  by_cases hqd : q ∣ d
  · obtain ⟨d', rfl⟩ := hqd
    refine Or.inr ⟨d', ?_, rfl⟩
    have hd' : d' ∣ M * q := dvd_trans (dvd_mul_left d' q) hd
    have hqnd' : ¬ q ∣ d' := by
      intro h
      obtain ⟨k, rfl⟩ := h
      obtain ⟨t, ht⟩ := hd
      apply hqM
      have h2 : M * q = (q * (k * t)) * q := by
        rw [ht]; ring
      have h3 := Nat.mul_right_cancel hq.pos h2
      exact ⟨k * t, h3⟩
    have hcop : Nat.Coprime d' q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqnd').symm
    exact hcop.dvd_of_dvd_mul_right hd'
  · have hcop : Nat.Coprime d q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
    exact Or.inl (hcop.dvd_of_dvd_mul_right hd)

/-- **Exact decomposition** (the rationale of (Rmid)): for prime `q ∤ M`,
divisors of `Mq` up to `e` split as `M`-divisors `≤ e` and `q × M`-divisors
`≤ e`, i.e. `d ≤ e/q`. Holds for every `e` (no `e < M` needed). -/
theorem Psi_mul_prime_le {M q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0)
    (e : ℕ) :
    Psi (M * q) (e + 1) = Psi M (e + 1) + q * Psi M (e / q + 1) := by
  have hq0 : 0 < q := hq.pos
  have hMq : M * q ≠ 0 := mul_ne_zero hM hq.ne_zero
  simp only [Psi_eq_sum_filter]
  have hset : (M * q).divisors.filter (fun d => d ≤ e)
      = (M.divisors.filter (fun d => d ≤ e))
        ∪ (M.divisors.filter (fun d => d ≤ e / q)).image (fun d => q * d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      rcases dvd_mul_prime_split hq hqM hdvd with h | ⟨d', hd', rfl⟩
      · exact Or.inl ⟨⟨h, hM⟩, hle⟩
      · refine Or.inr ⟨d', ⟨⟨hd', hM⟩, ?_⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le hq0, Nat.mul_comm d' q]
        exact hle
    · rintro (⟨⟨hdvd, _⟩, hle⟩ | ⟨d', ⟨⟨hd', _⟩, hdle⟩, rfl⟩)
      · exact ⟨⟨dvd_trans hdvd (dvd_mul_right M q), hMq⟩, hle⟩
      · refine ⟨⟨?_, hMq⟩, ?_⟩
        · rw [Nat.mul_comm q d']
          exact Nat.mul_dvd_mul hd' (dvd_refl q)
        · have h2 : d' * q ≤ e := (Nat.le_div_iff_mul_le hq0).mp hdle
          rw [Nat.mul_comm q d']
          exact h2
  have hdisj : Disjoint (M.divisors.filter (fun d => d ≤ e))
      ((M.divisors.filter (fun d => d ≤ e / q)).image (fun d => q * d)) := by
    rw [Finset.disjoint_left]
    intro d hdA hdB
    obtain ⟨hdvd, _⟩ := (Finset.mem_filter.mp hdA)
    have hdM : d ∣ M := (Nat.mem_divisors.mp hdvd).1
    obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hdB
    exact hqM (dvd_trans (dvd_mul_right q d') hdM)
  have hinj : Set.InjOn (fun d => q * d)
      ↑(M.divisors.filter (fun d => d ≤ e / q)) := by
    intro a _ b _ h
    exact Nat.mul_left_cancel hq0 h
  rw [hset, Finset.sum_union hdisj, Finset.sum_image hinj]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun d _ => by simp)

/-- **Slack decomposition**: `(Rmid)` at `e` is literally `slack_{Mq}(e) ≥ 0`. -/
theorem slack_mul_prime {M q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0)
    (e : ℕ) :
    slack (M * q) e = slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  unfold slack
  rw [Psi_mul_prime_le hq hqM hM e]
  push_cast
  ring

/-- `Ψ'_M(1) = 1` for `M ≠ 0` (only divisor `≤ 1` is `1`). -/
theorem Psi_two_eq_one {M : ℕ} (hM : M ≠ 0) : Psi M (1 + 1) = 1 := by
  rw [Psi_eq_sum_filter M 1]
  have hset : M.divisors.filter (fun e => e ≤ 1) = {1} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hele⟩
      have hepos : 0 < e :=
        Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) (Nat.pos_of_ne_zero hM)
      omega
    · rintro rfl
      exact ⟨Nat.mem_divisors.mpr ⟨one_dvd M, hM⟩, le_refl 1⟩
  rw [hset, Finset.sum_singleton]
  simp

/-- `Psi` (in `Ψ'` form) is monotone in the cutoff. -/
theorem Psi_mono_succ {M a b : ℕ} (h : a ≤ b) :
    Psi M (a + 1) ≤ Psi M (b + 1) := by
  unfold Psi
  apply Finset.sum_le_sum
  intro d _
  split_ifs <;> omega

/-- For `s < e`, `e ∣ M`: `Ψ'_M(s) + e ≤ Ψ'_M(e)` (the term `e` is new). -/
theorem Psi_add_le_of_lt_dvd {M s e : ℕ} (hM : M ≠ 0) (hse : s < e) (he : e ∣ M) :
    Psi M (s + 1) + e ≤ Psi M (e + 1) := by
  have hnot : e ∉ M.divisors.filter (fun d => d ≤ s) := by
    simp only [Finset.mem_filter]
    omega
  have hsub : insert e (M.divisors.filter (fun d => d ≤ s)) ⊆ M.divisors := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Nat.mem_divisors.mpr ⟨he, hM⟩
    · exact (Finset.mem_filter.mp hx).1
  have hlt : ∀ x ∈ insert e (M.divisors.filter (fun d => d ≤ s)), x < e + 1 := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · omega
    · have hxle := (Finset.mem_filter.mp hx).2
      omega
  have h := Psi_ge_sum hsub hlt
  rw [Finset.sum_insert hnot, ← Psi_eq_sum_filter M s] at h
  simp only [id_eq] at h
  omega

/-- Any-divisor slack step (no consecutiveness needed):
`slack_M(s) + 2s − e ≤ slack_M(e)` for `s < e`, `e ∣ M`. -/
theorem slack_le_of_lt_dvd {M s e : ℕ} (hM : M ≠ 0) (hse : s < e) (he : e ∣ M) :
    slack M s + 2 * (s : ℤ) - (e : ℤ) ≤ slack M e := by
  have h := Psi_add_le_of_lt_dvd hM hse he
  have hZ : (Psi M (s + 1) : ℤ) + (e : ℤ) ≤ (Psi M (e + 1) : ℤ) := by
    exact_mod_cast h
  unfold slack
  linarith

/-- **Predecessor propagation for (Rmid)**: for `s < e`, `e ∣ M` (prime `q ∤ M`),
`slack_{Mq}(s) + 2s − e ≤ slack_{Mq}(e)`. The extra slack comes from
monotonicity of `Ψ'_M(⌊·/q⌋)`. Hence (Rmid) at `e` follows from (Rmid)/slack
at any smaller divisor `s` whose slack budget covers the jump `e − 2s`. -/
theorem slack_mul_prime_ge_step {M q s e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (hse : s < e) (he : e ∣ M) :
    slack (M * q) s + 2 * (s : ℤ) - (e : ℤ) ≤ slack (M * q) e := by
  have hstep := slack_le_of_lt_dvd hM hse he
  have hmono : (Psi M (s / q + 1) : ℤ) ≤ (Psi M (e / q + 1) : ℤ) := by
    exact_mod_cast Psi_mono_succ (Nat.div_le_div_right (le_of_lt hse))
  have hqterm : (q : ℤ) * (Psi M (s / q + 1) : ℤ)
      ≤ (q : ℤ) * (Psi M (e / q + 1) : ℤ) :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  rw [slack_mul_prime hq hqM hM s, slack_mul_prime hq hqM hM e]
  linarith

/-- (Rmid) at `e` from nonneg slack at a smaller divisor `s` with `e ≤ 2s`. -/
theorem rmid_of_predecessor {M q s e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (hse : s < e) (he : e ∣ M)
    (hs : 0 ≤ slack (M * q) s) (hle : (e : ℤ) ≤ 2 * (s : ℤ)) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have h := slack_mul_prime_ge_step hq hqM hM hse he
  rw [slack_mul_prime hq hqM hM e] at h
  linarith

/-- (Rmid) is implied by `slack_M(e) ≥ 0` (the `q`-term is nonnegative). -/
theorem rmid_of_slack_nonneg {M q e : ℕ}
    (h : 0 ≤ slack M e) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have hnn : (0 : ℤ) ≤ (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by positivity
  linarith

/-- **Subcase `e ≤ 25`**: (Rmid) unconditionally (via `star_le_25`). -/
theorem rmid_of_le_25 {M q e : ℕ} (hM : M ≠ 0) (he : e ∣ M) (h1 : 1 ≤ e)
    (h25 : e ≤ 25) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) :=
  rmid_of_slack_nonneg ((slack_nonneg_iff_star M e).mpr (star_le_25 hM he h1 h25))

/-- **Subcase `M/e ≤ 11`, `d(M) ≤ 24`** (via `star_of_div_le_eleven`, needs `M` odd). -/
theorem rmid_of_div_le_eleven {M q e : ℕ} (hM : 0 < M) (hodd : Odd M)
    (he0 : 0 < e) (he : e ∣ M) (hy : M / e ≤ 11) (hd : deficiency M ≤ 24) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) :=
  rmid_of_slack_nonneg ((slack_nonneg_iff_star M e).mpr
    (star_of_div_le_eleven hM hodd he0 he hy hd))

/-- **Subcase `q ≤ e < 2q` with `e ≤ q + 25`**: here `⌊e/q⌋ = 1`, so the
`q`-term is exactly `q`, and `Ψ'_M(e) ≥ e + 1` (divisors `1, e`) gives
`slack_M(e) + q ≥ 25 − e + q ≥ 0`. This covers the tested minimiser
`(M,q,e) = (135,7,9)` (value `31`). -/
theorem rmid_lt_two_q_of_le {M q e : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (he : e ∣ M) (hge : q ≤ e) (hlt : e < 2 * q) (hle : e ≤ q + 25) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have hqe : e / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hPsi2 : Psi M (e / q + 1) = 1 := by
    rw [hqe]; exact Psi_two_eq_one hM
  have h2q : 2 ≤ q := hq.two_le
  have h1e : 1 < e := by omega
  have hge' : Psi M (1 + 1) + e ≤ Psi M (e + 1) :=
    Psi_add_le_of_lt_dvd hM h1e he
  rw [Psi_two_eq_one hM] at hge'
  have hgeZ : (1 : ℤ) + (e : ℤ) ≤ (Psi M (e + 1) : ℤ) := by exact_mod_cast hge'
  have hleZ : (e : ℤ) ≤ (q : ℤ) + 25 := by exact_mod_cast hle
  rw [hPsi2]
  unfold slack
  push_cast
  linarith

/-- `σ(d) ≤ Ψ'_M(d)` for `d ∣ M` (divisors of `d` are divisors of `M`).
Used for the `σ`-bound reduction below. -/
theorem sigma_le_Psi_of_dvd {M d : ℕ} (hM : M ≠ 0) (hd : d ∣ M) :
    sigma d ≤ Psi M (d + 1) := by
  rw [Psi_eq_sum_filter M d]
  unfold sigma
  refine Finset.sum_le_sum_of_subset_of_nonneg (f := id) ?_ ?_
  · intro x hx
    have hxd : x ∣ d := (Nat.mem_divisors.mp hx).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hM)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans hxd hd, hM⟩, Nat.le_of_dvd hdpos hxd⟩
  · intro x _ _
    exact Nat.zero_le x

/-- **σ-bound reduction**: if `2e − 24 ≤ σ(e) + q•σ(a)` for some divisor
`a ∣ M` with `a ≤ e/q`, then (Rmid) at `e` holds. (Computation in the
accompanying note shows this hypothesis *fails* in 5,917 of 81,993 tested
instances, so a purely `σ`-local proof cannot work in general; the full
`Ψ'_M(e)` is needed.) -/
theorem rmid_of_sigma_bound {M q e a : ℕ} (hM : M ≠ 0) (he : e ∣ M)
    (ha : a ∣ M) (hale : a ≤ e / q)
    (h : (2 : ℤ) * (e : ℤ) - 24 ≤ (sigma e : ℤ) + (q : ℤ) * (sigma a : ℤ)) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have h1 : (sigma e : ℤ) ≤ (Psi M (e + 1) : ℤ) := by
    exact_mod_cast sigma_le_Psi_of_dvd hM he
  have h2 : (sigma a : ℤ) ≤ (Psi M (e / q + 1) : ℤ) := by
    have ha1 : (sigma a : ℤ) ≤ (Psi M (a + 1) : ℤ) := by
      exact_mod_cast sigma_le_Psi_of_dvd hM ha
    have ha2 : Psi M (a + 1) ≤ Psi M (e / q + 1) := Psi_mono_succ hale
    exact le_trans ha1 (by exact_mod_cast ha2)
  have h3 : (q : ℤ) * (sigma a : ℤ) ≤ (q : ℤ) * (Psi M (e / q + 1) : ℤ) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold slack
  linarith

/-! ### Repaired §1.2a (q-multiples): exact identity, no false margin -/

/-- `Ψ'_M(D) = Ψ_M(D) + D` for `D ∣ M` (adapted from `Contradiction.lean`
`Psi_succ_dvd`, re-proved here to keep this scratch import-light). -/
theorem Psi_succ_dvd_wave2 {M D : ℕ} (hD : D ∣ M) (hM : M ≠ 0) :
    Psi M (D + 1) = Psi M D + D := by
  unfold Psi
  have key : (∑ d ∈ M.divisors, if d < D + 1 then d else 0)
      = ∑ d ∈ M.divisors, ((if d < D then d else 0) + if d = D then d else 0) := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rcases lt_trichotomy d D with h | h | h
    · rw [if_pos (by omega), if_pos h, if_neg (by omega)]; omega
    · rw [h, if_pos (by omega), if_neg (by omega), if_pos rfl]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [key, Finset.sum_add_distrib]
  have hs : (∑ d ∈ M.divisors, if d = D then d else 0) = D := by
    rw [Finset.sum_ite_eq']
    rw [if_pos (Nat.mem_divisors.mpr ⟨hD, hM⟩)]
  rw [hs]

/-- `Ψ'_M(x) = Ψ_M(x)` (strict) when `x ∤ M`: the extra term `x` is absent. -/
theorem Psi_succ_eq_of_not_dvd {M x : ℕ} (hx : ¬ x ∣ M) :
    Psi M (x + 1) = Psi M x := by
  unfold Psi
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdne : d ≠ x := fun h => hx (h ▸ (Nat.mem_divisors.mp hd).1)
  by_cases h : d < x
  · rw [if_pos (by omega), if_pos h]
  · have h2 : ¬ d < x + 1 := by omega
    rw [if_neg h2, if_neg h]

/-- **Repaired §1.2a identity** (strict `Psi` = paper `Ψ`):
for prime `q ∤ M`, `e ∣ M`, `1 ≤ e`,
`margin_{Mq}(qe) := Ψ_{Mq}(qe) − qe = Ψ'_M(qe) + q•Ψ'_M(e) − 2qe`.
Hence `margin(qe) ≥ 2 ⟺ Ψ'_M(qe) + q•Ψ'_M(e) ≥ 2qe + 2` — the exact
remaining inequality replacing the printed (false) margin `qM/3`. -/
theorem margin_qe_eq {M q e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0)
    (he : e ∣ M) (he1 : 1 ≤ e) :
    (Psi (M * q) (q * e) : ℤ) - (q * e : ℤ)
      = (Psi M (q * e + 1) : ℤ) + (q : ℤ) * (Psi M (e + 1) : ℤ) - 2 * (q * e : ℤ) := by
  have hq0 : 0 < q := hq.pos
  have hqe1 : q * e - 1 + 1 = q * e := by
    have : 0 < q * e := Nat.mul_pos hq0 (by omega)
    omega
  have hdiv : (q * e - 1) / q + 1 = e := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have h1 : q * (e' + 1) - 1 = q * e' + (q - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h1]
    have h2 : (q * e' + (q - 1)) / q = e' := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm e' q]
        exact Nat.le_add_right _ _
      · have h4 : q * e' + (q - 1) < q * e' + q := by omega
        have h5 : (e' + 1) * q = q * e' + q := by ring
        omega
    rw [h2]
  have hdecomp := Psi_mul_prime_le hq hqM hM (q * e - 1)
  rw [hqe1, hdiv] at hdecomp
  -- hdecomp : Psi (M*q) (q*e) = Psi M (q*e) + q * Psi M e   (strict forms)
  have hnot : ¬ (q * e ∣ M) := fun h => hqM (dvd_trans (dvd_mul_right q e) h)
  have hsucc1 : Psi M (q * e + 1) = Psi M (q * e) :=
    Psi_succ_eq_of_not_dvd hnot
  have hsucc2 : Psi M (e + 1) = Psi M e + e := Psi_succ_dvd_wave2 he hM
  have hZ : (Psi (M * q) (q * e) : ℤ)
      = (Psi M (q * e) : ℤ) + (q : ℤ) * (Psi M e : ℤ) := by
    exact_mod_cast hdecomp
  have h1Z : (Psi M (q * e + 1) : ℤ) = (Psi M (q * e) : ℤ) := by exact_mod_cast hsucc1
  have h2Z : (Psi M (e + 1) : ℤ) = (Psi M e : ℤ) + (e : ℤ) := by exact_mod_cast hsucc2
  rw [h1Z, h2Z, hZ]
  push_cast
  ring

/-- Slack form of the §1.2a identity: `slack_{Mq}(qe) = Ψ'_M(qe) + q•Ψ'_M(e) − 2qe + 24`,
directly from `slack_mul_prime` at `qe` (no strict/non-strict conversion). -/
theorem slack_qe_eq {M q e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0) (e : ℕ) :
    slack (M * q) (q * e)
      = (Psi M (q * e + 1) : ℤ) + (q : ℤ) * (Psi M (e + 1) : ℤ)
        - 2 * ((q * e : ℕ) : ℤ) + 24 := by
  have hdiv : q * e / q = e := by
    rw [Nat.mul_comm q e]
    exact Nat.mul_div_cancel e hq.pos
  rw [slack_mul_prime hq hqM hM (q * e), hdiv]
  unfold slack
  push_cast
  ring

/-- `margin_{Mq}(qe) = slack_{Mq}(qe) − 24` (since `qe ∣ Mq` when `e ∣ M`). -/
theorem margin_eq_slack_sub {M q e : ℕ} (hM : M ≠ 0) (hq0 : q ≠ 0) (he : e ∣ M) :
    (Psi (M * q) (q * e) : ℤ) - ((q * e : ℕ) : ℤ) = slack (M * q) (q * e) - 24 := by
  have hMq : M * q ≠ 0 := mul_ne_zero hM hq0
  have hdvd : q * e ∣ M * q := by
    rw [Nat.mul_comm M q]
    exact Nat.mul_dvd_mul (dvd_refl q) he
  have hsucc := Psi_succ_dvd_wave2 hdvd hMq
  have hZ : (Psi (M * q) (q * e + 1) : ℤ)
      = (Psi (M * q) (q * e) : ℤ) + ((q * e : ℕ) : ℤ) := by exact_mod_cast hsucc
  unfold slack
  linarith

end Erdos470

/- Axiom audit (coordinator, pre-transplant): Psi_mul_prime_le, slack_mul_prime_ge_step,
   margin_qe_eq, slack_qe_eq all depend only on [propext, Classical.choice, Quot.sound]. -/
