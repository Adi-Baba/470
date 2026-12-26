import Erdos470.Rmid
import Mathlib.Tactic

/-!
# Wave-3 W3-D: (Rmid) BASE + JUMP components

Scratch only. Imports integrated `Erdos470.Rmid` (which imports `Erdos470.Slack`).

New proved components:
* `Psi_add_le_q`: `Ψ'_M(q-1) + e ≤ Ψ'_M(e)` for `q ≤ e ∣ M` (here `Psi M q`
  is the strict sum `< q`, i.e. paper `Ψ'_M(q-1)`).
* `rmid_of_margin1`: **BASE/JUMP-step from margin at 1**: if the margin
  inequality `Ψ'_M(q-1) ≥ q + 2` holds (`Psi M q ≥ q + 2` in Lean form), then
  (Rmid) holds at every `e ∣ M` with `q ≤ e ≤ 2q + 26`. In particular this
  closes BASE subcase `e₀ < 2q` *modulo margin1* (strictly weaker needed
  bound is `Ψ'_M(q-1) ≥ e₀ - q - 24`; see `base_rmid_iff`).
* `rmid_of_floor_dvd`: **unconditional BASE-type step** when `k := ⌊e/q⌋ ≥ 2`
  and `k ∣ M` (then `Ψ'_M(k) ≥ k+1` and `q(k+1) > e`).
* `rmid_of_a_bound` / `jump_of_a_bound`: explicit `a`-bound sufficient
  conditions with any divisor `a ∣ M`, `2 ≤ a ≤ ⌊e/q⌋` (resp. `⌊s/q⌋`).
* `base_rmid_iff`: exact reformulation of BASE at the first divisor:
  for consecutive `s₀ < e₀` with `s₀ < q ≤ e₀`, (Rmid) at `e₀` iff
  `Ψ'_M(q-1) + q·Ψ'_M(⌊e₀/q⌋) ≥ e₀ - 24`.
* `jump_iff_psi`: JUMP `slack_{Mq}(s) ≥ e - 2s` iff
  `Ψ'_M(s) + q·Ψ'_M(⌊s/q⌋) ≥ e - 24` (i.e. `Ψ'_{Mq}(s) ≥ e - 24`).
* `Psi_ge_mul_Psi_div`: gcd scaling `g·Ψ'_{M/g}(a) ≤ Ψ'_M(g·a)` for `g ∣ M`,
  and the divided variant; `jump_gcd_scaling`: JUMP at `(ga, gb)` follows
  from the explicit scaled inequality in modulus `M/g` at `(a, b)`.
-/

namespace Erdos470

/-- `Ψ'_M(q-1) + e ≤ Ψ'_M(e)` for `q ≤ e`, `e ∣ M` (`Psi M q` = sum `< q`). -/
theorem Psi_add_le_q {M q e : ℕ} (hM : M ≠ 0) (hq : 0 < q) (hqe : q ≤ e)
    (he : e ∣ M) :
    Psi M q + e ≤ Psi M (e + 1) := by
  have h := Psi_add_le_of_lt_dvd (M := M) (s := q - 1) (e := e) hM (by omega) he
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
  rwa [hq1] at h

/-- `a + 1 ≤ Ψ'_M(a)` for `2 ≤ a ∣ M` (divisors `1, a`). -/
theorem Psi_ge_add_one_of_dvd {M a : ℕ} (hM : M ≠ 0) (ha : a ∣ M) (h2 : 2 ≤ a) :
    a + 1 ≤ Psi M (a + 1) := by
  have h := Psi_add_le_of_lt_dvd (M := M) (s := 1) (e := a) hM (by omega) ha
  rw [Psi_two_eq_one hM] at h
  omega

/-- `1 ≤ Ψ'_M(k)` for `1 ≤ k` (monotonicity from `Ψ'_M(1) = 1`). -/
theorem one_le_Psi_succ {M k : ℕ} (hM : M ≠ 0) (hk : 1 ≤ k) :
    1 ≤ Psi M (k + 1) := by
  have h := Psi_mono_succ (M := M) (a := 1) (b := k) hk
  rwa [Psi_two_eq_one hM] at h

/-- **Margin1 implies (Rmid) for `q ≤ e ≤ 2q + 26`** (covers BASE subcase
`e₀ < 2q`, and more): `Ψ'_M(e) ≥ Ψ'_M(q-1) + e ≥ (q+2) + e` and
`Ψ'_M(⌊e/q⌋) ≥ 1`, so `slack_M(e) + q·Ψ'_M(⌊e/q⌋) ≥ 2q + 26 - e ≥ 0`. -/
theorem rmid_of_margin1 {M q e : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (he : e ∣ M) (hge : q ≤ e) (hle : e ≤ 2 * q + 26)
    (hmargin : q + 2 ≤ Psi M q) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have hq0 : 0 < q := hq.pos
  have h1 : Psi M q + e ≤ Psi M (e + 1) := Psi_add_le_q hM hq0 hge he
  have hk1 : 1 ≤ e / q := Nat.div_pos hge hq0
  have h2 : 1 ≤ Psi M (e / q + 1) := one_le_Psi_succ hM hk1
  have h1Z : (Psi M q : ℤ) + (e : ℤ) ≤ (Psi M (e + 1) : ℤ) := by exact_mod_cast h1
  have hmZ : ((q + 2 : ℕ) : ℤ) ≤ (Psi M q : ℤ) := by exact_mod_cast hmargin
  have h2Z : (1 : ℤ) ≤ (Psi M (e / q + 1) : ℤ) := by exact_mod_cast h2
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have hleZ : (e : ℤ) ≤ 2 * (q : ℤ) + 26 := by exact_mod_cast hle
  unfold slack
  push_cast at hmZ ⊢
  nlinarith [mul_le_mul_of_nonneg_left h2Z hqZ]

/-- **Unconditional step when `k := ⌊e/q⌋ ≥ 2` divides `M`**:
`Ψ'_M(k) ≥ k + 1` and `q(k+1) > e`, hence (Rmid) at `e`. -/
theorem rmid_of_floor_dvd {M q e : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (he : e ∣ M) (hge : q ≤ e) (hk2 : 2 ≤ e / q) (hk : e / q ∣ M) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have hq0 : 0 < q := hq.pos
  have h1 : Psi M q + e ≤ Psi M (e + 1) := Psi_add_le_q hM hq0 hge he
  have h2 : e / q + 1 ≤ Psi M (e / q + 1) := Psi_ge_add_one_of_dvd hM hk hk2
  have hmod : e % q < q := Nat.mod_lt e hq0
  have heq : e % q + q * (e / q) = e := Nat.mod_add_div e q
  have h1Z : (e : ℤ) ≤ (Psi M (e + 1) : ℤ) := by
    have : (e : ℤ) ≤ (Psi M q : ℤ) + (e : ℤ) := by
      have hnn : (0 : ℤ) ≤ (Psi M q : ℤ) := by positivity
      linarith
    exact_mod_cast le_trans (Nat.le_add_left e (Psi M q)) h1
  have h2Z : ((e / q : ℕ) : ℤ) + 1 ≤ (Psi M (e / q + 1) : ℤ) := by exact_mod_cast h2
  have hmodZ : ((e % q : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast hmod
  have heqZ : ((e % q : ℕ) : ℤ) + (q : ℤ) * ((e / q : ℕ) : ℤ) = (e : ℤ) := by
    exact_mod_cast heq
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := by positivity
  unfold slack
  nlinarith [mul_le_mul_of_nonneg_left h2Z hqZ]

/-- **`a`-bound sufficient condition for (Rmid) at `e`**: any divisor
`a ∣ M` with `2 ≤ a ≤ ⌊e/q⌋` and `Ψ'_M(q-1) + q(a+1) ≥ e - 24` gives (Rmid).
With `a` the largest divisor `≤ ⌊e/q⌋` this is the sharp form of the
crude bound; it suffices that `Ψ'_M(q-1) ≥ q(⌊e/q⌋ - a) - 24`. -/
theorem rmid_of_a_bound {M q e a : ℕ} (hM : M ≠ 0) (hq0 : 0 < q)
    (he : e ∣ M) (hge : q ≤ e) (ha : a ∣ M) (ha2 : 2 ≤ a) (hale : a ≤ e / q)
    (hbound : (e : ℤ) - 24 ≤ (Psi M q : ℤ) + (q : ℤ) * ((a : ℤ) + 1)) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have h1 : Psi M q + e ≤ Psi M (e + 1) := Psi_add_le_q hM hq0 hge he
  have h2 : a + 1 ≤ Psi M (a + 1) := Psi_ge_add_one_of_dvd hM ha ha2
  have h3 : Psi M (a + 1) ≤ Psi M (e / q + 1) := Psi_mono_succ hale
  have h1Z : (Psi M q : ℤ) + (e : ℤ) ≤ (Psi M (e + 1) : ℤ) := by exact_mod_cast h1
  have h23Z : (a : ℤ) + 1 ≤ (Psi M (e / q + 1) : ℤ) := by
    have h23 : a + 1 ≤ Psi M (e / q + 1) := le_trans h2 h3
    exact_mod_cast h23
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have hmul : (q : ℤ) * ((a : ℤ) + 1) ≤ (q : ℤ) * (Psi M (e / q + 1) : ℤ) :=
    mul_le_mul_of_nonneg_left h23Z hqZ
  unfold slack
  linarith

/-- **Exact BASE reformulation**: for consecutive divisors `s₀ < e₀` of `M`
with `s₀ < q ≤ e₀`, (Rmid) at `e₀` iff
`Ψ'_M(q-1) + q·Ψ'_M(⌊e₀/q⌋) ≥ e₀ - 24` (in Lean: `Psi M q` is `Ψ'_M(q-1)`). -/
theorem base_rmid_iff {M q s₀ e₀ : ℕ} (hM : M ≠ 0)
    (hcons : ConsecutiveDivisors M s₀ e₀) (hsq : s₀ < q) (hqe : q ≤ e₀) :
    (0 ≤ slack M e₀ + (q : ℤ) * (Psi M (e₀ / q + 1) : ℤ)) ↔
      ((e₀ : ℤ) - 24 ≤ (Psi M q : ℤ) + (q : ℤ) * (Psi M (e₀ / q + 1) : ℤ)) := by
  obtain ⟨hs₀mem, he₀mem, hlt, hbetween⟩ := hcons
  have hPsiq : Psi M q = Psi M (s₀ + 1) := by
    have key : ∀ x : ℕ, Psi M (x + 1) = (M.divisors.filter (fun d => d ≤ x)).sum id :=
      fun x => Psi_eq_sum_filter M x
    have hqeq : q = (q - 1) + 1 := by
      have : 0 < q := by omega
      omega
    conv_lhs => rw [hqeq]
    rw [key (q - 1), key s₀]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hdle⟩
      refine ⟨hd, ?_⟩
      by_contra hgt
      push Not at hgt
      have hdmem : d ∈ M.divisors := hd
      exact hbetween d hdmem ⟨hgt, by omega⟩
    · rintro ⟨hd, hdle⟩
      exact ⟨hd, by omega⟩
  have hstep : Psi M (e₀ + 1) = Psi M (s₀ + 1) + e₀ :=
    Psi_succ_of_consecutive ⟨hs₀mem, he₀mem, hlt, hbetween⟩
  have hstepZ : (Psi M (e₀ + 1) : ℤ) = (Psi M q : ℤ) + (e₀ : ℤ) := by
    rw [hPsiq]; exact_mod_cast hstep
  unfold slack
  constructor <;> intro h <;> linarith

/-- **Exact JUMP reformulation**: `slack_{Mq}(s) + 2s - e ≥ 0` iff
`Ψ'_M(s) + q·Ψ'_M(⌊s/q⌋) ≥ e - 24`. -/
theorem jump_iff_psi {M q s e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : M ≠ 0) :
    (0 ≤ slack (M * q) s + 2 * (s : ℤ) - (e : ℤ)) ↔
      ((e : ℤ) - 24 ≤ (Psi M (s + 1) : ℤ) + (q : ℤ) * (Psi M (s / q + 1) : ℤ)) := by
  rw [slack_mul_prime hq hqM hM s]
  unfold slack
  constructor <;> intro h <;> linarith

/-- **`a`-bound sufficient condition for JUMP at `(s, e)`**. -/
theorem jump_of_a_bound {M q s e a : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (ha : a ∣ M) (ha2 : 2 ≤ a) (hale : a ≤ s / q)
    (hbound : (e : ℤ) - 24 ≤ (Psi M (s + 1) : ℤ) + (q : ℤ) * ((a : ℤ) + 1)) :
    0 ≤ slack (M * q) s + 2 * (s : ℤ) - (e : ℤ) := by
  rw [jump_iff_psi hq hqM hM]
  have h2 : a + 1 ≤ Psi M (a + 1) := Psi_ge_add_one_of_dvd hM ha ha2
  have h3 : Psi M (a + 1) ≤ Psi M (s / q + 1) := Psi_mono_succ hale
  have h23Z : (a : ℤ) + 1 ≤ (Psi M (s / q + 1) : ℤ) := by
    exact_mod_cast le_trans h2 h3
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have hmul : (q : ℤ) * ((a : ℤ) + 1) ≤ (q : ℤ) * (Psi M (s / q + 1) : ℤ) :=
    mul_le_mul_of_nonneg_left h23Z hqZ
  linarith

/-- **GCD scaling (generic cutoff)**: for `g ∣ M`, `g > 0`, if every
`d ≤ a` satisfies `g·d ≤ x`, then `g·Ψ'_{M/g}(a) ≤ Ψ'_M(x)`.
(Subset `{g·d : d ∣ M/g, d ≤ a} ⊆ {d' ∣ M : d' ≤ x}`.) -/
theorem Psi_ge_mul_Psi_div_of_le {M g x a : ℕ} (hg : 0 < g) (hgM : g ∣ M)
    (hM : M ≠ 0) (hx : ∀ d : ℕ, d ≤ a → g * d ≤ x) :
    g * Psi (M / g) (a + 1) ≤ Psi M (x + 1) := by
  set N := M / g with hNdef
  have hgN : g * N = M := by
    have h : M / g * g = M := Nat.div_mul_cancel hgM
    rw [← hNdef] at h
    rw [Nat.mul_comm]
    exact h
  have hN0 : N ≠ 0 := by
    intro h0
    apply hM
    rw [← hgN, h0, mul_zero]
  set S := (N.divisors.filter (fun d => d ≤ a)).image (fun d => g * d) with hSdef
  have hsumS : S.sum id = g * Psi N (a + 1) := by
    have hinj : Set.InjOn (fun d => g * d)
        ↑(N.divisors.filter (fun d => d ≤ a)) := by
      intro u _ v _ huv
      exact Nat.mul_left_cancel hg huv
    rw [hSdef, Finset.sum_image hinj]
    rw [Psi_eq_sum_filter N a, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by simp [mul_comm])
  have hsub : S ⊆ M.divisors := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    have hdN : d ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    rw [Nat.mem_divisors]
    exact ⟨hgN ▸ Nat.mul_dvd_mul (dvd_refl g) hdN, hM⟩
  have hlt : ∀ y ∈ S, y < x + 1 := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    have hdle : d ≤ a := (Finset.mem_filter.mp hd).2
    have := hx d hdle
    omega
  have h := Psi_ge_sum hsub hlt
  rw [hsumS] at h
  exact h

/-- **GCD scaling at `x = g·a`**: `g·Ψ'_{M/g}(a) ≤ Ψ'_M(g·a)`. -/
theorem Psi_ge_mul_Psi_div {M g a : ℕ} (hg : 0 < g) (hgM : g ∣ M) (hM : M ≠ 0) :
    g * Psi (M / g) (a + 1) ≤ Psi M (g * a + 1) :=
  Psi_ge_mul_Psi_div_of_le hg hgM hM (fun d hd => Nat.mul_le_mul_left g hd)

/-- **GCD scaling at divided cutoff**: `g·Ψ'_{M/g}(a/q) ≤ Ψ'_M(⌊g·a/q⌋)`. -/
theorem Psi_ge_mul_Psi_div_div {M g a q : ℕ} (hg : 0 < g) (hgM : g ∣ M)
    (hM : M ≠ 0) (hq0 : 0 < q) :
    g * Psi (M / g) (a / q + 1) ≤ Psi M (g * a / q + 1) := by
  refine Psi_ge_mul_Psi_div_of_le hg hgM hM (fun d hd => ?_)
  rw [Nat.le_div_iff_mul_le hq0]
  have hdq : d * q ≤ a := (Nat.le_div_iff_mul_le hq0).mp hd
  calc g * d * q = g * (d * q) := by ring
    _ ≤ g * a := Nat.mul_le_mul_left g hdq

/-- **JUMP by gcd scaling**: let `g ∣ M`, `s = g·a`, `e = g·b`. If the
scaled inequality in the smaller modulus `M/g`,
`g·(Ψ'_{M/g}(a) + q·Ψ'_{M/g}(⌊a/q⌋)) ≥ g·b - 24`, holds, then JUMP holds
at `(s, e)` in `M`. (Note the `24` is not scaled: the needed hypothesis is
`Ψ'_{M/g}(a) + q·Ψ'_{M/g}(⌊a/q⌋) ≥ b - 24/g`, i.e. up to `24` stronger
than the `M/g`-JUMP statement `≥ b - 24` when `g > 1`.) -/
theorem jump_gcd_scaling {M q g a b : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (hg : 0 < g) (hgM : g ∣ M)
    (hbound : ((g * b : ℕ) : ℤ) - 24
      ≤ (g : ℤ) * ((Psi (M / g) (a + 1) : ℤ)
          + (q : ℤ) * (Psi (M / g) (a / q + 1) : ℤ))) :
    0 ≤ slack (M * q) (g * a) + 2 * ((g * a : ℕ) : ℤ) - ((g * b : ℕ) : ℤ) := by
  have hq0 : 0 < q := hq.pos
  rw [jump_iff_psi hq hqM hM]
  have hdiv1 : (g * a) / q + 1 = (g * a / q) + 1 := rfl
  have h1 : g * Psi (M / g) (a + 1) ≤ Psi M (g * a + 1) :=
    Psi_ge_mul_Psi_div hg hgM hM
  have h2 : g * Psi (M / g) (a / q + 1) ≤ Psi M (g * a / q + 1) :=
    Psi_ge_mul_Psi_div_div hg hgM hM hq0
  have h1Z : (g : ℤ) * (Psi (M / g) (a + 1) : ℤ) ≤ (Psi M (g * a + 1) : ℤ) := by
    exact_mod_cast h1
  have h2Z : (g : ℤ) * (Psi (M / g) (a / q + 1) : ℤ)
      ≤ (Psi M ((g * a) / q + 1) : ℤ) := by
    have h2' : g * Psi (M / g) (a / q + 1) ≤ Psi M ((g * a) / q + 1) := h2
    exact_mod_cast h2'
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have hmul : (q : ℤ) * ((g : ℤ) * (Psi (M / g) (a / q + 1) : ℤ))
      ≤ (q : ℤ) * (Psi M ((g * a) / q + 1) : ℤ) :=
    mul_le_mul_of_nonneg_left h2Z hqZ
  have hcast : ((g * b : ℕ) : ℤ) = (g : ℤ) * (b : ℤ) := by push_cast; ring
  simp only [hcast] at hbound ⊢
  -- goal after jump_iff: g*b - 24 ≤ Psi M (g*a+1) + q * Psi M (g*a/q+1)
  have hgoal : (g : ℤ) * (b : ℤ) - 24
      ≤ (Psi M (g * a + 1) : ℤ) + (q : ℤ) * (Psi M ((g * a) / q + 1) : ℤ) := by
    have hdist : (g : ℤ) * ((Psi (M / g) (a + 1) : ℤ)
        + (q : ℤ) * (Psi (M / g) (a / q + 1) : ℤ))
        = (g : ℤ) * (Psi (M / g) (a + 1) : ℤ)
          + (q : ℤ) * ((g : ℤ) * (Psi (M / g) (a / q + 1) : ℤ)) := by ring
    rw [hdist] at hbound
    linarith
  exact hgoal

end Erdos470

/- Axiom audit (coordinator, pre-transplant): rmid_of_margin1, rmid_of_floor_dvd,
   base_rmid_iff, jump_iff_psi, jump_gcd_scaling all standard-3 only. -/
