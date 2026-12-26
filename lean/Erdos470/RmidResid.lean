import Erdos470.RmidBase
import Erdos470.BatchSeed
import Mathlib.Tactic

/-!
# Wave-4 W4-D: (Rmid) residuals (R1)(R2)(R3) — proved reductions

Imports integrated `Erdos470.RmidBase` (+ `Erdos470.BatchSeed` for
`psi_ge_one_add_prime_sum`).

Components:
* (R1) `rmid_of_le_Psi_add_q_add_24`: (Rmid) at `e` from the single
  inequality `e ≤ Ψ'_M(q-1) + q + 24` (no margin1 hypothesis).
* (R1) `primeFactors_sum_le_of_margin_fail`: margin1 failure ⇒
  `Σ_{p∣M} p ≤ q`.
* (R2) `Psi_ge_sigma_add_of_dvd_not_dvd` + `jump_A1_of_extra_bound`.
* (R2/R3) Canonical block pair `(M/p, M/A)`: `consecutive_canonical_block`,
  `Psi_canonical_eq` (`Ψ'_M(M/p) = σ(A)·(σ(R)-R)`), `jump_canonical_of_bound`,
  `jump_canonical_of_sigma_cap`. Top jump `(M/b,M)` is the case `A=1`.
* (R3) `Psi_block_ge` + `jump_block_of_ineq` (self-similarity in `Rq`).
-/

namespace Erdos470

/-! ## (R1) BASE in the margin1-failure case -/

/-- **(R1) unconditional form**: if `e ≤ Ψ'_M(q-1) + q + 24` then (Rmid)
holds at `e`. Uses `Ψ'_M(e) ≥ Ψ'_M(q-1) + e` and `Ψ'_M(⌊e/q⌋) ≥ 1`. -/
theorem rmid_of_le_Psi_add_q_add_24 {M q e : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (he : e ∣ M) (hge : q ≤ e) (hle : e ≤ Psi M q + q + 24) :
    0 ≤ slack M e + (q : ℤ) * (Psi M (e / q + 1) : ℤ) := by
  have hq0 : 0 < q := hq.pos
  have h1 : Psi M q + e ≤ Psi M (e + 1) := Psi_add_le_q hM hq0 hge he
  have hk1 : 1 ≤ e / q := Nat.div_pos hge hq0
  have h2 : 1 ≤ Psi M (e / q + 1) := one_le_Psi_succ hM hk1
  have h1Z : (Psi M q : ℤ) + (e : ℤ) ≤ (Psi M (e + 1) : ℤ) := by exact_mod_cast h1
  have hleZ : (e : ℤ) ≤ (Psi M q : ℤ) + (q : ℤ) + 24 := by exact_mod_cast hle
  have h2Z : (1 : ℤ) ≤ (Psi M (e / q + 1) : ℤ) := by exact_mod_cast h2
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := by positivity
  unfold slack
  nlinarith [mul_le_mul_of_nonneg_left h2Z hqZ]

/-- **(R1) prime-sum consequence of margin1 failure**. -/
theorem primeFactors_sum_le_of_margin_fail {M q : ℕ} (hM : M ≠ 0) (hq : 1 < q)
    (hpf : ∀ p ∈ M.primeFactors, p < q) (hfail : Psi M q ≤ q + 1) :
    ∑ p ∈ M.primeFactors, p ≤ q := by
  have h := psi_ge_one_add_prime_sum (M := M) (D := q) hM hq
  have hfilter : M.primeFactors.filter (· < q) = M.primeFactors :=
    Finset.filter_true_of_mem hpf
  rw [hfilter] at h
  omega

/-! ## (R2) extra divisors beyond `σ(g)` -/

/-- **Extra-divisor upgrade**: if `d ∣ M`, `d ≤ g`, `d ∤ g`, then
`σ(g) + d ≤ Ψ'_M(g)`. -/
theorem Psi_ge_sigma_add_of_dvd_not_dvd {M g d : ℕ} (hM : M ≠ 0) (hgM : g ∣ M)
    (hdM : d ∣ M) (hdle : d ≤ g) (hdg : ¬ d ∣ g) :
    sigma g + d ≤ Psi M (g + 1) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgM hMpos
  have hdnot : d ∉ g.divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, -⟩
    exact hdg hdvd
  have hsub : insert d g.divisors ⊆ M.divisors := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rw [Nat.mem_divisors]
    rcases hx with rfl | hx
    · exact ⟨hdM, hM⟩
    · exact ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) hgM, hM⟩
  have hlt : ∀ x ∈ insert d g.divisors, x < g + 1 := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · omega
    · have hxle : x ≤ g :=
        Nat.le_of_dvd hgpos (Nat.dvd_of_mem_divisors hx)
      omega
  have h := Psi_ge_sum hsub hlt
  rw [Finset.sum_insert hdnot] at h
  simp only [id_eq] at h
  have hsig : (∑ x ∈ g.divisors, x) = sigma g := rfl
  rw [hsig] at h
  omega

/-- **JUMP-A1 from the extra-divisor bound**. -/
theorem jump_A1_of_extra_bound {M q g b d : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (hgM : g ∣ M) (hdM : d ∣ M) (hdle : d ≤ g) (hdg : ¬ d ∣ g)
    (hbound : ((g * b : ℕ) : ℤ) - 24
      ≤ (sigma g : ℤ) + (d : ℤ) + (q : ℤ) * (Psi M (g / q + 1) : ℤ)) :
    0 ≤ slack (M * q) g + 2 * (g : ℤ) - ((g * b : ℕ) : ℤ) := by
  rw [jump_iff_psi hq hqM hM]
  have h1 : sigma g + d ≤ Psi M (g + 1) :=
    Psi_ge_sigma_add_of_dvd_not_dvd hM hgM hdM hdle hdg
  have h1Z : (sigma g : ℤ) + (d : ℤ) ≤ (Psi M (g + 1) : ℤ) := by exact_mod_cast h1
  linarith

/-! ## (R3) coprime block decomposition -/

/-- **Block decomposition lower bound**: for `1 < A` coprime to `R`,
`Ψ'_R(x) + A·Ψ'_R(⌊x/A⌋) ≤ Ψ'_{A·R}(x)`. -/
theorem Psi_block_ge {A R x : ℕ} (hA : 1 < A) (hcop : Nat.Coprime A R)
    (hR : R ≠ 0) (hA0 : A ≠ 0) :
    Psi R (x + 1) + A * Psi R (x / A + 1) ≤ Psi (A * R) (x + 1) := by
  have hM : A * R ≠ 0 := mul_ne_zero hA0 hR
  set S1 := R.divisors.filter (fun d => d ≤ x) with hS1
  set S2 := (R.divisors.filter (fun d => d ≤ x / A)).image (fun d => A * d) with hS2
  have hsum1 : S1.sum id = Psi R (x + 1) := by
    rw [hS1]
    exact (Psi_eq_sum_filter R x).symm
  have hsum2 : S2.sum id = A * Psi R (x / A + 1) := by
    have hinj : Set.InjOn (fun d => A * d) ↑(R.divisors.filter (fun d => d ≤ x / A)) := by
      intro u _ v _ huv
      exact Nat.mul_left_cancel (by omega) huv
    rw [hS2, Finset.sum_image hinj, Psi_eq_sum_filter R (x / A), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => rfl)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨hyd, -⟩ := Finset.mem_filter.mp hy1
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy2
    have hyR : A * d ∣ R := (Nat.mem_divisors.mp hyd).1
    have hAR : A ∣ R := dvd_trans (dvd_mul_right A d) hyR
    have hgcd : Nat.gcd A R = 1 := hcop
    have hA1 : A ∣ 1 := hgcd ▸ Nat.dvd_gcd (dvd_refl A) hAR
    have : A = 1 := Nat.dvd_one.mp hA1
    omega
  have hsub : S1 ∪ S2 ⊆ (A * R).divisors := by
    intro y hy
    rw [Finset.mem_union] at hy
    rw [Nat.mem_divisors]
    rcases hy with hy | hy
    · exact ⟨dvd_trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hy).1)
        (dvd_mul_left R A), hM⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      have hdR : d ∣ R := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      refine ⟨?_, hM⟩
      exact Nat.mul_dvd_mul (dvd_refl A) hdR
  have hlt : ∀ y ∈ S1 ∪ S2, y < x + 1 := by
    intro y hy
    rw [Finset.mem_union] at hy
    rcases hy with hy | hy
    · have := (Finset.mem_filter.mp hy).2; omega
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      have hdle : d ≤ x / A := (Finset.mem_filter.mp hd).2
      have hAd : A * d ≤ x := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le (show (0:ℕ) < A by omega)).mp hdle
      omega
  have h := Psi_ge_sum hsub hlt
  rw [Finset.sum_union hdisj, hsum1, hsum2] at h
  simpa using h

/-- **(R3) self-similarity reduction**: `M = A·R`, `1 < A`, coprime,
`q ∤ M`, `q ∤ A`. The inequality in modulus `Rq` implies JUMP at
`(C·A, C·p)`. -/
theorem jump_block_of_ineq {M q A R C p : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (hMA : M = A * R) (hA : 1 < A) (hcop : Nat.Coprime A R)
    (hqA : ¬ q ∣ A)
    (hbound : ((C * p : ℕ) : ℤ) - 24
      ≤ (Psi (R * q) (C * A + 1) : ℤ) + (A : ℤ) * (Psi (R * q) (C + 1) : ℤ)) :
    0 ≤ slack (M * q) (C * A) + 2 * ((C * A : ℕ) : ℤ) - ((C * p : ℕ) : ℤ) := by
  have hcopq : Nat.Coprime A q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm
  have hcopAq : Nat.Coprime A (R * q) := hcop.mul_right hcopq
  have hRq : R * q ≠ 0 := by
    have hR0 : R ≠ 0 := by
      intro hR
      apply hM
      rw [hMA, hR, mul_zero]
    exact mul_ne_zero hR0 hq.ne_zero
  have hblock : Psi (R * q) (C * A + 1) + A * Psi (R * q) (C * A / A + 1)
      ≤ Psi (A * (R * q)) (C * A + 1) :=
    Psi_block_ge hA hcopAq hRq (by omega)
  have hdivCA : C * A / A = C := Nat.mul_div_cancel C (by omega)
  rw [hdivCA] at hblock
  have hN : A * (R * q) = M * q := by rw [hMA]; ring
  rw [hN, Psi_mul_prime_le hq hqM hM (C * A)] at hblock
  rw [jump_iff_psi hq hqM hM]
  have hblockZ : ((Psi (R * q) (C * A + 1) + A * Psi (R * q) (C + 1) : ℕ) : ℤ)
      ≤ ((Psi M (C * A + 1) + q * Psi M (C * A / q + 1) : ℕ) : ℤ) := by
    exact_mod_cast hblock
  push_cast at hblockZ
  linarith

/-! ## Canonical block pair `(M/p, M/A)` -/

/-- Helper: `e < p`, `e,p ∣ M` positive, `M ≠ 0` ⟹ `M/p < M/e`. -/
theorem div_lt_div_of_lt_dvd {M e p : ℕ} (he : e ∣ M) (hp : p ∣ M)
    (he0 : 0 < e) (_hp0 : 0 < p) (hM : M ≠ 0) (hlt : e < p) : M / p < M / e := by
  have h1 : p * (M / p) = M := Nat.mul_div_cancel' hp
  have h2 : e * (M / e) = M := Nat.mul_div_cancel' he
  have hpos : 0 < M / e :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) he) he0
  by_contra hge
  push Not at hge
  have hle : p * (M / e) ≤ M := by
    have hmul := Nat.mul_le_mul_left p hge
    rwa [h1] at hmul
  have hle2 : p * (M / e) ≤ e * (M / e) := le_trans hle (le_of_eq h2.symm)
  have hpe : p ≤ e := Nat.le_of_mul_le_mul_right hle2 hpos
  omega

/-- **Canonical pair is consecutive**: `(M/p, R)` with `R = M/A` are
consecutive divisors of `M`. Case `A = 1` is the top pair `(M/p, M)`. -/
theorem consecutive_canonical_block {M A R p : ℕ} (hMA : M = A * R)
    (hM : M ≠ 0) (hA0 : 0 < A) (hp : p.Prime) (hpR : p ∣ R)
    (hAp : A < p) (hsmall : ∀ e : ℕ, e ∣ M → e < p → e ∣ A) :
    ConsecutiveDivisors M (M / p) R := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have hpM : p ∣ M := hMA ▸ dvd_trans hpR (dvd_mul_left R A)
  have hAM : A ∣ M := hMA ▸ dvd_mul_right A R
  have hRM : R ∣ M := hMA ▸ dvd_mul_left R A
  have hReq : R = M / A := by
    rw [hMA]
    exact (Nat.mul_div_cancel_left R hA0).symm
  have hlt : M / p < R := by
    rw [hReq]
    exact div_lt_div_of_lt_dvd hAM hpM hA0 hp.pos hM hAp
  refine ⟨?_, ?_, hlt, ?_⟩
  · rw [Nat.mem_divisors]
    exact ⟨Nat.div_dvd_of_dvd hpM, hM⟩
  · rw [Nat.mem_divisors]
    exact ⟨hRM, hM⟩
  · intro t ht htbetween
    obtain ⟨htlt1, htlt2⟩ := htbetween
    have htM : t ∣ M := (Nat.mem_divisors.mp ht).1
    have htpos : 0 < t := Nat.pos_of_dvd_of_pos htM hMpos
    set e := M / t with hedef
    have heM : e ∣ M := Nat.div_dvd_of_dvd htM
    have hepos : 0 < e := Nat.div_pos (Nat.le_of_dvd hMpos htM) htpos
    have hAe : A < e := by
      have hiff := lt_div_iff_div_lt (a := A) (b := t) hA0 hAM htpos htM
      have htR : t < M / A := hReq ▸ htlt2
      exact hiff.mpr htR
    have hele : e ≤ p := by
      by_contra hgt
      push Not at hgt
      have hple : p < e := hgt
      have hiff := lt_div_iff_div_lt (a := p) (b := t) hp.pos hpM htpos htM
      have htlt : t < M / p := hiff.mp hple
      omega
    have hene : e ≠ p := by
      intro heq
      have hteq : t = M / p := by
        have h1 : M / e = t := div_div_of_dvd hMpos htM
        rw [heq] at h1
        exact h1.symm
      omega
    have helt : e < p := lt_of_le_of_ne hele hene
    have heA : e ∣ A := hsmall e heM helt
    have heleA : e ≤ A := Nat.le_of_dvd hA0 heA
    omega

/-- **Canonical Ψ′ identity**: `Ψ'_M(M/p) = σ(A)·(σ(R) - R)` for
`M = A·R` coprime, `p ∣ R` prime, `A < p`, `hsmall` as above.
Proof: divisors `> M/p` correspond bijectively (via `d ↦ M/d`) to
divisors of `A`, contributing `R·σ(A)`; and `σ(M) = σ(A)σ(R)`. -/
theorem Psi_canonical_eq {M A R p : ℕ} (hMA : M = A * R)
    (hcop : Nat.Coprime A R) (hM : M ≠ 0) (hA0 : A ≠ 0) (_hR0 : R ≠ 0)
    (hp : p.Prime) (hpR : p ∣ R) (hAp : A < p)
    (hsmall : ∀ e : ℕ, e ∣ M → e < p → e ∣ A) :
    Psi M (M / p + 1) = sigma A * (sigma R - R) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have hApos : 0 < A := Nat.pos_of_ne_zero hA0
  have hpM : p ∣ M := hMA ▸ dvd_trans hpR (dvd_mul_left R A)
  have hAM : A ∣ M := hMA ▸ dvd_mul_right A R
  have hsigmaM : sigma M = sigma A * sigma R := by
    rw [hMA]
    exact sigma_mul_of_coprime hcop
  -- sum over divisors > M/p equals R * sigma A
  have hsumAdiv : (∑ e ∈ A.divisors, A / e) = sigma A := by
    have hbij : ∀ e ∈ A.divisors, A / e ∈ A.divisors := by
      intro e he
      have heA : e ∣ A := (Nat.mem_divisors.mp he).1
      rw [Nat.mem_divisors]
      exact ⟨Nat.div_dvd_of_dvd heA, hA0⟩
    have hinj : Set.InjOn (fun e => A / e) ↑A.divisors := by
      intro u hu v hv huv
      have huA : u ∣ A := (Nat.mem_divisors.mp hu).1
      have hvA : v ∣ A := (Nat.mem_divisors.mp hv).1
      have h1 : A / (A / u) = u := div_div_of_dvd hApos huA
      have h2 : A / (A / v) = v := div_div_of_dvd hApos hvA
      have huv' : A / u = A / v := huv
      rw [huv'] at h1
      exact h1.symm.trans h2
    have hsurj : ∀ f ∈ A.divisors, ∃ e, ∃ _ : e ∈ A.divisors, A / e = f := by
      intro f hf
      refine ⟨A / f, hbij f hf, div_div_of_dvd hApos (Nat.dvd_of_mem_divisors hf)⟩
    have hsum : (∑ e ∈ A.divisors, A / e) = ∑ f ∈ A.divisors, f :=
      Finset.sum_bij (fun e _ => A / e) hbij hinj hsurj (fun e _ => rfl)
    -- hsum : ∑ e, A/e = ∑ f, f
    have hsig : (∑ f ∈ A.divisors, f) = sigma A := rfl
    rw [hsig] at hsum
    exact hsum
  have hsumgt : (∑ d ∈ M.divisors.filter (fun d => ¬ d ≤ M / p), d) = R * sigma A := by
    have hbij : ∀ d ∈ M.divisors.filter (fun d => ¬ d ≤ M / p), M / d ∈ A.divisors := by
      intro d hd
      obtain ⟨hdmem, hdnot⟩ := Finset.mem_filter.mp hd
      have hdM : d ∣ M := (Nat.mem_divisors.mp hdmem).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM hMpos
      have heM : M / d ∣ M := Nat.div_dvd_of_dvd hdM
      have hepos : 0 < M / d := Nat.div_pos (Nat.le_of_dvd hMpos hdM) hdpos
      have hple : M / d ≤ p := by
        by_contra hgt
        push Not at hgt
        have hiff := lt_div_iff_div_lt (a := p) (b := d) hp.pos hpM hdpos hdM
        exact hdnot (le_of_lt (hiff.mp hgt))
      have hene : M / d ≠ p := by
        intro heq
        have hdeq : d = M / p := by
          have h1 : M / (M / d) = d := div_div_of_dvd hMpos hdM
          rw [heq] at h1
          exact h1.symm
        exact hdnot (le_of_eq hdeq)
      have helt : M / d < p := lt_of_le_of_ne hple hene
      have heA : M / d ∣ A := hsmall _ heM helt
      rw [Nat.mem_divisors]
      exact ⟨heA, hA0⟩
    have hinj : Set.InjOn (fun d => M / d) ↑(M.divisors.filter (fun d => ¬ d ≤ M / p)) := by
      intro u hu v hv huv
      have huM : u ∣ M := (Nat.mem_divisors.mp (Finset.mem_filter.mp hu).1).1
      have hvM : v ∣ M := (Nat.mem_divisors.mp (Finset.mem_filter.mp hv).1).1
      have h1 : M / (M / u) = u := div_div_of_dvd hMpos huM
      have h2 : M / (M / v) = v := div_div_of_dvd hMpos hvM
      have huv' : M / u = M / v := huv
      rw [huv'] at h1
      exact h1.symm.trans h2
    have hsurj : ∀ e ∈ A.divisors, ∃ d, ∃ _ : d ∈ M.divisors.filter (fun d => ¬ d ≤ M / p), M / d = e := by
      intro e he
      have heA : e ∣ A := (Nat.mem_divisors.mp he).1
      have heM : e ∣ M := dvd_trans heA hAM
      have hepos : 0 < e := Nat.pos_of_dvd_of_pos heA hApos
      have heleA : e ≤ A := Nat.le_of_dvd hApos heA
      have helt : e < p := lt_of_le_of_lt heleA hAp
      refine ⟨M / e, ?_, div_div_of_dvd hMpos heM⟩
      rw [Finset.mem_filter]
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd heM, hM⟩, ?_⟩
      have hlt : M / p < M / e :=
        div_lt_div_of_lt_dvd heM hpM hepos hp.pos hM helt
      omega
    have hterm : ∀ d ∈ M.divisors.filter (fun d => ¬ d ≤ M / p),
        d = R * (A / (M / d)) := by
      intro d hd
      obtain ⟨hdmem, hdnot⟩ := Finset.mem_filter.mp hd
      have hdM : d ∣ M := (Nat.mem_divisors.mp hdmem).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM hMpos
      have heM : M / d ∣ M := Nat.div_dvd_of_dvd hdM
      have hepos : 0 < M / d := Nat.div_pos (Nat.le_of_dvd hMpos hdM) hdpos
      -- M/d ∣ A via hbij membership
      have heA : M / d ∣ A := by
        have hmem := hbij d hd
        exact (Nat.mem_divisors.mp hmem).1
      obtain ⟨k, hk⟩ := heA
      have hdeq : d = M / (M / d) := (div_div_of_dvd hMpos hdM).symm
      have hAe : A / (M / d) = k := by
        rw [hk]
        exact Nat.mul_div_cancel_left k hepos
      have hMe : M / (M / d) = k * R := by
        have hMdeq : M = (M / d) * (k * R) := by
          calc M = A * R := hMA
            _ = ((M / d) * k) * R := by rw [hk]
            _ = (M / d) * (k * R) := by ring
        nth_rewrite 1 [hMdeq]
        exact Nat.mul_div_cancel_left (k * R) hepos
      calc d = M / (M / d) := hdeq
        _ = k * R := hMe
        _ = R * (A / (M / d)) := by rw [hAe]; exact Nat.mul_comm k R
    have hsum : (∑ d ∈ M.divisors.filter (fun d => ¬ d ≤ M / p), d)
        = ∑ e ∈ A.divisors, R * (A / e) :=
      Finset.sum_bij (fun d _ => M / d) hbij hinj hsurj hterm
    rw [← Finset.mul_sum, hsumAdiv] at hsum
    exact hsum
  -- partition sigma M at M/p
  have hpart : Psi M (M / p + 1)
      + (∑ d ∈ M.divisors.filter (fun d => ¬ d ≤ M / p), d) = sigma A * sigma R := by
    have h := Finset.sum_filter_add_sum_filter_not M.divisors (fun d => d ≤ M / p) id
    rw [← Psi_eq_sum_filter M (M / p)] at h
    simp only [id_eq] at h
    have hsig : (∑ d ∈ M.divisors, d) = sigma M := rfl
    rw [hsig, hsigmaM] at h
    exact h
  rw [hsumgt] at hpart
  have hge : R ≤ sigma R := sigma_ge_self R
  have hcomm : R * sigma A = sigma A * R := Nat.mul_comm _ _
  rw [Nat.mul_sub_left_distrib]
  omega

/-- **JUMP at the canonical pair from the `σ(A)·cap(R)` bound alone**
(the `q`-term is nonnegative). -/
theorem jump_canonical_of_sigma_cap {M A R p q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMA : M = A * R) (hcop : Nat.Coprime A R) (hM : M ≠ 0) (hA0 : A ≠ 0) (hR0 : R ≠ 0)
    (hp : p.Prime) (hpR : p ∣ R) (hAp : A < p)
    (hsmall : ∀ e : ℕ, e ∣ M → e < p → e ∣ A)
    (hcap : (R : ℤ) - 24 ≤ (sigma A : ℤ) * ((sigma R : ℤ) - (R : ℤ))) :
    0 ≤ slack (M * q) (M / p) + 2 * ((M / p : ℕ) : ℤ) - (R : ℤ) := by
  rw [jump_iff_psi hq hqM hM]
  have hid := Psi_canonical_eq hMA hcop hM hA0 hR0 hp hpR hAp hsmall
  have hge : R ≤ sigma R := sigma_ge_self R
  have hidZ : ((sigma A * (sigma R - R) : ℕ) : ℤ)
      = (sigma A : ℤ) * ((sigma R : ℤ) - (R : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hge]
  have hqnn : (0 : ℤ) ≤ (q : ℤ) * (Psi M (M / p / q + 1) : ℤ) := by positivity
  have hcast : ((Psi M (M / p + 1) : ℕ) : ℤ)
      = (sigma A : ℤ) * ((sigma R : ℤ) - (R : ℤ)) := by
    rw [hid]; exact hidZ
  rw [hcast]
  linarith

/-- **JUMP at the canonical pair from `σ(A)·cap(R) + q·Ψ′ ≥ R - 24`**. -/
theorem jump_canonical_of_bound {M A R p q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMA : M = A * R) (hcop : Nat.Coprime A R) (hM : M ≠ 0) (hA0 : A ≠ 0) (hR0 : R ≠ 0)
    (hp : p.Prime) (hpR : p ∣ R) (hAp : A < p)
    (hsmall : ∀ e : ℕ, e ∣ M → e < p → e ∣ A)
    (hbound : (R : ℤ) - 24 ≤ (sigma A : ℤ) * ((sigma R : ℤ) - (R : ℤ))
      + (q : ℤ) * (Psi M (M / p / q + 1) : ℤ)) :
    0 ≤ slack (M * q) (M / p) + 2 * ((M / p : ℕ) : ℤ) - (R : ℤ) := by
  rw [jump_iff_psi hq hqM hM]
  have hid := Psi_canonical_eq hMA hcop hM hA0 hR0 hp hpR hAp hsmall
  have hge : R ≤ sigma R := sigma_ge_self R
  have hcast : ((Psi M (M / p + 1) : ℕ) : ℤ)
      = (sigma A : ℤ) * ((sigma R : ℤ) - (R : ℤ)) := by
    rw [hid, Nat.cast_mul, Nat.cast_sub hge]
  rw [hcast]
  linarith


/-- **(R1) BASE when the crossing ratio is ≤ 2**: if `s₀ < q ≤ e₀` are
consecutive divisors of `M` and `e₀ ≤ 2·s₀`, then (Rmid) holds at `e₀`
(unconditionally, no margin1). Hence margin1-failure BASE reduces to
the crossing case `e₀ > 2·s₀`. -/
theorem rmid_of_cross_le_two {M q s₀ e₀ : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (hcons : ConsecutiveDivisors M s₀ e₀) (hsq : s₀ < q) (hqe : q ≤ e₀)
    (hratio : e₀ ≤ 2 * s₀) :
    0 ≤ slack M e₀ + (q : ℤ) * (Psi M (e₀ / q + 1) : ℤ) := by
  obtain ⟨hs₀mem, he₀mem, hlt, hbetween⟩ := hcons
  have he₀M : e₀ ∣ M := (Nat.mem_divisors.mp he₀mem).1
  have hs₀pos : 0 < s₀ :=
    Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hs₀mem) (Nat.pos_of_ne_zero hM)
  have hPsiq : Psi M q = Psi M (s₀ + 1) := by
    have key : ∀ x : ℕ, Psi M (x + 1) = (M.divisors.filter (fun d => d ≤ x)).sum id :=
      fun x => Psi_eq_sum_filter M x
    have hqeq : q = (q - 1) + 1 := by omega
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
      exact hbetween d hd ⟨hgt, by omega⟩
    · rintro ⟨hd, hdle⟩
      exact ⟨hd, by omega⟩
  have hPsi_ge : s₀ ≤ Psi M (s₀ + 1) := by
    by_cases hs1 : s₀ = 1
    · subst hs1
      have h2 : Psi M (1 + 1) = 1 := Psi_two_eq_one hM
      omega
    · have hs2 : 2 ≤ s₀ := by omega
      have hs₀M : s₀ ∣ M := (Nat.mem_divisors.mp hs₀mem).1
      have h2 : s₀ + 1 ≤ Psi M (s₀ + 1) :=
        Psi_ge_add_one_of_dvd hM hs₀M hs2
      omega
  apply rmid_of_le_Psi_add_q_add_24 hM hq he₀M hqe
  rw [hPsiq]
  omega

/-- **(R2) Top jump corollary** (`A = 1` canonical case): if `b` is the
least prime factor (every divisor of `M` below `b` equals `1`) and
`σ(M) - M + q·Ψ'_M(⌊(M/b)/q⌋) ≥ M - 24`, then JUMP holds at `(M/b, M)`.
Equivalently the single inequality `q·Ψ'_M(⌊M/(bq)⌋) ≥ d(M) - 24`. -/
theorem jump_top_of_bound {M b q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hM : M ≠ 0) (hb : b.Prime) (hbM : b ∣ M)
    (hsmall : ∀ e : ℕ, e ∣ M → e < b → e = 1)
    (hbound : (M : ℤ) - 24 ≤ ((sigma M : ℤ) - (M : ℤ))
      + (q : ℤ) * (Psi M (M / b / q + 1) : ℤ)) :
    0 ≤ slack (M * q) (M / b) + 2 * ((M / b : ℕ) : ℤ) - (M : ℤ) := by
  have hsmall1 : ∀ e : ℕ, e ∣ M → e < b → e ∣ 1 := by
    intro e heM heb
    rw [hsmall e heM heb]
  have h := jump_canonical_of_bound (A := 1) (R := M) (p := b) hq hqM
    (by rw [one_mul]) (by simp) hM (by simp) hM hb hbM hb.one_lt hsmall1
  have hbound' : (M : ℤ) - 24 ≤ (sigma 1 : ℤ) * ((sigma M : ℤ) - (M : ℤ))
      + (q : ℤ) * (Psi M (M / b / q + 1) : ℤ) := by
    rw [sigma_one]
    simpa using hbound
  exact h hbound'

end Erdos470

/- Axiom audit (coordinator, pre-transplant): all 13 theorems standard-3 only. -/
