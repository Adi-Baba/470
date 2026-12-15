import Erdos470.Regime1Base
import Mathlib.Tactic

/-!
# Regime I, `ω(M) = 3` — classification and the `(★)` target

Assembly of the `ω(M) = 3` branch of Regime I.  From the forcing lemmas
(`three_prime_pmin`, `three_prime_second`, `three_five_r_le_29`, `three_seven_r_le_13`)
an admissible `M` with exactly three prime factors has prime set `{3,5,r}` (`r ≤ 29`) or
`{3,7,r}` (`r ≤ 13`).  The shapes are then closed per-shape:

* `{3,5,r}`, `r ≥ 17`: **closed entirely**, including all `v₃`-profiles.  `a = 1`
  is inadmissible (`85/48 < 19/10`, `v3_ge2_of_three_five17`).  `a = 2`: `I ≤ 1105/576`
  gives `q' ≤ 23` (`q23_of_three_five17_a2`), covered by `star_3_5`
  (`star_three_five17_a2`).  `a = 3`: **exact** `σ(27)/27 = 40/27` gives
  `I ≤ 425/216`, hence `7q' < 425` and `q' ≤ 60` (`q60_of_three_five17_a3`), so
  `D ≤ 59` and `star_3_5_27` closes it (`star_three_five17_a3`).  `a ≥ 4`: the crude
  bound `I ≤ 255/128` gives `q' ≤ 254`, so `D ≤ 253`; since `a ≥ 4 ∧ b ≥ 1` force
  `81, 135 ∣ M`, the grace lemma `star_3_5_81_135` (guaranteed `{1,3,5,9,15,27,45,81,135}`
  plus `D` itself, bands `33 / 60+D / 105+D / 186+D / 321+D`, valid to `D ≤ 345`)
  closes it (`star_three_five17_ge4`).  The assembly is
  `three_five17_star`: `(★)` for every divisor `D ∣ M`, `D < q'`, every `a ≥ 1`,
  every `b, c ≥ 0`.
* `{3,7,13}`: uniform bound `I ≤ 91/48` gives `q' ≤ 17` (`q17_of_three_seven13`),
  covered by `omega3_star_7` (`D ≤ 17`).
* `{3,7,11}`: uniform `I ≤ 77/40` gives `q' ≤ 23` (`q23_of_three_seven11`); the profile
  `a = 1` is inadmissible (`77/45 < 13/7`, `v3_ge2_of_three_seven11`), so `9 ∣ M` is
  forced and `star_3_7_11` gives `(★)` for `D ≤ 22`.
* `{3,5,7}`: **σ-route in progress** (first principles, no new hypotheses).  Since
  `sup I = 35/16 > 2`, admissibility is vacuous on abundant sub-profiles and `q'` cannot
  be capped; instead `(★)` is attacked D-side for every divisor.  Landed so far:
  * `cop_split2` + `seven_decompose`: every divisor of `3^a·5^b·7^c` is
    `3^x·5^y·7^z` with `x ≤ a, y ≤ b, z ≤ c` (via gcd product identity
    `Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime` and `Nat.dvd_prime_pow`);
  * `geom_sum_prime`, `sigma_three_pow/five/seven_pow`: exact closed forms
    `2·σ(3^x)+1 = 3^{x+1}`, `4·σ(5^y)+1 = 5^{y+1}`, `6·σ(7^z)+1 = 7^{z+1}`;
  * `sigma_split_357`: `σ(3^x·5^y·7^z) = σ(3^x)σ(5^y)σ(7^z)`;
  * `psi_ge_sigma_dvd`: `Ψ'_M(D+1) ≥ σ(D)` whenever `D ∣ M` (divisors of `D` are
    divisors of `M` below `D+1`);
  * `def_coupling` + `def_le_one`: admissibility with `D < q'` forces
    `(2M−σM)(D+1) ≤ 2M`, so at the fully saturated point `D = M` one gets `2M ≤ σM+1`
    — and `star_M_corner` finishes the (★)-conversion, closing this corner.
  * `five_not_dvd_three_pow`, `sigma_ge_succ`, `psi_ge_split`, `star_small_357`:
    `5 ∤ 3^k`; `σ(D) ≥ D+1` for `D ≥ 2`; the split bridge
    `Ψ'_M(D+1) ≥ σ(D) + Σ(family)` for any family of `M`-divisors `≤ D` avoiding the
    divisors of `D`; and the trivial band `D ≤ 25 ⟹ (★)` unconditionally.
  * `star_357_pure3`: **support-`{3}` band landed** — for `D = 3^{t+2}` (`t+2 ≤ a`),
    the lifted 5-family `5·3^j`, `j ≤ t` (`5·3^j ∣ M`, `≤ D`, `∤ D`) gives
    `σ(3^{t+2}) + Σ = 21·3^t − 3 ≥ 18·3^t − 24 = 2D − 24`, hence `(★)` on this band
    with no `q'`-cap at all.
  * `star_357_pure5`: **support-`{5}` band landed** — for `D = 5^y` (`y ≥ 1`, `y ≤ b`),
    the lifted 3-family `3·5^j`, `j < y` gives
    `σ(5^y) + Σ = 2·5^y − 1 ≥ 2·5^y − 24` unconditionally (`pow_split_le`,
    `cop_not_dvd_pow` (generic not-dvd helper), `geom_sum_prime` machinery reused).
  * `star_357_pure7`: **support-`{7}` band landed** — for `D = 7^z` (`2 ≤ z ≤ c`),
    the two lifted families `{3·7^j}`, `{5·7^j}` (`j < z`, disjoint via
    `three_seven_ne_five_seven`) give `σ(7^z) + Σ = (15·7^z − 9)/6 ≥ 2·7^z − 24 ⟺
    7^z ≥ 45`, exactly the band `z ≥ 2` (`z = 1` is `D = 7 ≤ 25`, in `star_small_357`).
  * `star_M_corner`: **`D = M` corner closed** — `def_le_one` gives `2M ≤ σM + 1`, and
    `psi_ge_sigma_dvd` converts it into `(★)` at `D = M`.
  Remaining: the two-prime support classes (`{3,5}`, `{3,7}`, `{5,7}` — σ-sufficient only
  below the threshold `D ≤ 24/(2 − ∏p/(p−1))` (60 / 50 / 35 resp.); above it lift
  families close when a lift exists, and the fully-saturated cells `x = a ∧ y = b`
  (D = 3^a·5^b-part of M, all three primes saturated on the D-part) need mixed-7-lift
  families; hardest corner `a = 1` both-saturated `D = 3·5^b` where the `m ∣ M₀ ≤ D/7`
  layer census is exhausted by the simple families), then the full-support `{3,5,7}`
  class, then shape assembly `three_five_seven_star` (hypotheses `a,b,c ≥ 1`, `hadm`,
  `D ∣ M`, `1 ≤ D`, `D < q'`).
* `{3,5,11}`, `{3,5,13}`: **open** — same two regimes as `{3,5,7}`: whenever
  `I(M) < 2` the cap `q' < I/(2−I)` applies, and whenever `I(M) ≥ 2` the σ(D)-of-M
  route must carry `(★)` without any `q'`-cap.

Note: `star_3_5` / `star_3_7` only cover `D ≤ 31` / `D ≤ 17`; the shapes `{3,5,r ≥ 17}`,
`{3,5,11}`, `{3,5,13}` need star lemmas valid up to `D ≤ 253` / `141` / `87`
respectively (see `PROOF_STATUS.md` §1.1 for the correction of Theorem D).
-/
namespace Erdos470

/-- Distinct primes are coprime. -/
lemma prime_cop_of_lt {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hlt : p < q) :
    p.Coprime q := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hdv
  rcases hq.eq_one_or_self_of_dvd p hdv with h | h
  · exact hp.ne_one h
  · -- p = q contradicts p < q
    exact absurd h.symm (Nat.ne_of_lt hlt).symm

/-- `I(p₁^a₁ p₂^a₂ p₃^a₃) ≤ (p₁/(p₁−1))(p₂/(p₂−1))(p₃/(p₃−1))` for distinct primes
    with the smallest one odd. -/
lemma I_le_prod3 {p1 p2 p3 a1 a2 a3 : ℕ}
    (hp1 : Nat.Prime p1) (hp2 : Nat.Prime p2) (hp3 : Nat.Prime p3)
    (h12 : p1 < p2) (h23 : p2 < p3) (hp13 : 3 ≤ p1) :
    (sigma (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) : ℚ) / ((p1 ^ a1 * p2 ^ a2 * p3 ^ a3 : ℕ) : ℚ)
      ≤ ((p1 : ℚ) / (p1 - 1)) * ((p2 : ℚ) / (p2 - 1)) * ((p3 : ℚ) / (p3 - 1)) := by
  have h13 : p1 < p3 := Nat.lt_trans h12 h23
  have h13cop : p1.Coprime p3 := prime_cop_of_lt hp1 hp3 h13
  have h12cop : p1.Coprime p2 := prime_cop_of_lt hp1 hp2 h12
  have h23cop : p2.Coprime p3 := prime_cop_of_lt hp2 hp3 h23
  have hcop1 : (p1 ^ a1).Coprime (p2 ^ a2) := Nat.Coprime.pow a1 a2 h12cop
  have hcop2 : (p1 ^ a1 * p2 ^ a2).Coprime (p3 ^ a3) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a1 a3 h13cop, Nat.Coprime.pow a2 a3 h23cop⟩
  have heq : (sigma (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) : ℚ) / ((p1 ^ a1 * p2 ^ a2 * p3 ^ a3 : ℕ) : ℚ)
      = ((sigma (p1 ^ a1) : ℚ) / ((p1 : ℚ) ^ a1))
        * ((sigma (p2 ^ a2) : ℚ) / ((p2 : ℚ) ^ a2))
        * ((sigma (p3 ^ a3) : ℚ) / ((p3 : ℚ) ^ a3)) := by
    rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
    push_cast
    have h1 : ((p1 : ℚ)) ^ a1 ≠ 0 := pow_ne_zero a1 (by exact_mod_cast hp1.ne_zero)
    have h2 : ((p2 : ℚ)) ^ a2 ≠ 0 := pow_ne_zero a2 (by exact_mod_cast hp2.ne_zero)
    have h3 : ((p3 : ℚ)) ^ a3 ≠ 0 := pow_ne_zero a3 (by exact_mod_cast hp3.ne_zero)
    field_simp
  rw [heq]
  have f1 : (sigma (p1 ^ a1) : ℚ) / ((p1 : ℚ) ^ a1) ≤ (p1 : ℚ) / (p1 - 1) :=
    sigma_prime_pow_div_le p1 a1 hp1 (by omega)
  have f2 : (sigma (p2 ^ a2) : ℚ) / ((p2 : ℚ) ^ a2) ≤ (p2 : ℚ) / (p2 - 1) :=
    sigma_prime_pow_div_le p2 a2 hp2 (by omega)
  have f3 : (sigma (p3 ^ a3) : ℚ) / ((p3 : ℚ) ^ a3) ≤ (p3 : ℚ) / (p3 - 1) :=
    sigma_prime_pow_div_le p3 a3 hp3 (by omega)
  have hp1c : (0 : ℚ) ≤ (p1 : ℚ) := by positivity
  have hp2c : (0 : ℚ) ≤ (p2 : ℚ) := by positivity
  have hp3c : (0 : ℚ) ≤ (p3 : ℚ) := by positivity
  have hp1m : (0 : ℚ) < (p1 : ℚ) - 1 := by
    have h3 : (3 : ℚ) ≤ p1 := by exact_mod_cast hp13
    linarith
  have hp23 : 3 ≤ p2 := by omega
  have hp33 : 3 ≤ p3 := by omega
  have hp2m : (0 : ℚ) < (p2 : ℚ) - 1 := by
    have h3 : (3 : ℚ) ≤ p2 := by exact_mod_cast hp23
    linarith
  have hp3m : (0 : ℚ) < (p3 : ℚ) - 1 := by
    have h3 : (3 : ℚ) ≤ p3 := by exact_mod_cast hp33
    linarith
  have c1 : (0 : ℚ) ≤ (p1 : ℚ) / (p1 - 1) := div_nonneg hp1c (le_of_lt hp1m)
  have c2 : (0 : ℚ) ≤ (p2 : ℚ) / (p2 - 1) := div_nonneg hp2c (le_of_lt hp2m)
  have c3 : (0 : ℚ) ≤ (p3 : ℚ) / (p3 - 1) := div_nonneg hp3c (le_of_lt hp3m)
  have h20 : (0 : ℚ) ≤ (sigma (p2 ^ a2) : ℚ) / ((p2 : ℚ) ^ a2) := by positivity
  have h30 : (0 : ℚ) ≤ (sigma (p3 ^ a3) : ℚ) / ((p3 : ℚ) ^ a3) := by positivity
  have h12le : ((sigma (p1 ^ a1) : ℚ) / ((p1 : ℚ) ^ a1))
        * ((sigma (p2 ^ a2) : ℚ) / ((p2 : ℚ) ^ a2))
      ≤ ((p1 : ℚ) / (p1 - 1)) * ((p2 : ℚ) / (p2 - 1)) :=
    mul_le_mul f1 f2 h20 (by positivity)
  calc ((sigma (p1 ^ a1) : ℚ) / ((p1 : ℚ) ^ a1))
        * ((sigma (p2 ^ a2) : ℚ) / ((p2 : ℚ) ^ a2))
        * ((sigma (p3 ^ a3) : ℚ) / ((p3 : ℚ) ^ a3))
      = (((sigma (p1 ^ a1) : ℚ) / ((p1 : ℚ) ^ a1))
        * ((sigma (p2 ^ a2) : ℚ) / ((p2 : ℚ) ^ a2)))
        * ((sigma (p3 ^ a3) : ℚ) / ((p3 : ℚ) ^ a3)) := by ring
    _ ≤ ((p1 : ℚ) / (p1 - 1)) * ((p2 : ℚ) / (p2 - 1)) * ((p3 : ℚ) / (p3 - 1)) :=
      mul_le_mul h12le f3 h30 (by positivity)

/-! ### Correction note

The previously drafted claim "`r ≤ 29` forces `q' ≤ 31`" is **false**.  Counterexample:
`M = 315 = 3²·5·7` has `I(M) = σ(315)/315 = (13·6·8)/315 = 208/105 ≈ 1.98095`, and with the
prime `q' = 103` one has `2·103/104 = 206/104 = 1.98077 < 208/105`, so `M = 315` satisfies
the admissibility hypothesis at `q' = 103` while `q' > 31` (and `D = 63 < q'` lies outside
the range of `star_3_5`).  The step `r/(r−1) ≤ 29/28` used there has the monotonicity of
`p/(p−1)` reversed: `p/(p−1)` is *decreasing* in `p`, so for `7 ≤ r ≤ 29` one only gets
`r/(r−1) ≤ 7/6`, whose product with `(3/2)(5/4)` is the useless sup `35/16 > 2`.

The corrected attack is per-shape.  For `{3,5,r}` with `r ≥ 17`: the crude uniform bound
`I ≤ (3/2)(5/4)(17/16) = 255/128 < 2` already gives `q' ≤ 254` (`2 − I < 2/(q'+1)` and
`q' < 255`), and the exponent profile `a = 1` is inadmissible
(`I ≤ (4/3)(5/4)(17/16) = 85/48 < 19/10 ≤ 2 − 2/(q'+1)` for `q' ≥ 19`), so `9 ∣ M` is
forced.  The shapes `{3,5,7}`, `{3,5,11}`, `{3,5,13}`, `{3,7,11}`, `{3,7,13}` are treated
separately below.
-/

/-- **`{3,5,r}`, `r ≥ 17` (all exponent profiles).**  Admissible `M = 3^a·5^b·r^c` with
    `r ≥ 17` prime and `q' > r` forces `q' ≤ 254`: `I(M) ≤ (3/2)(5/4)(17/16) = 255/128`
    and `2 − I(M) < 2/(q'+1)` give `q' + 1 < 256`. -/
lemma q254_of_three_five17 (a b r c q' : ℕ) (hr : Nat.Prime r) (hr17 : 17 ≤ r)
    (_hq'gt : r < q')
    (hadm : 2 - (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1)) :
    q' ≤ 254 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h35_cop : (3 : ℕ).Coprime 5 := by decide
  have h3r_cop : (3 : ℕ).Coprime r := h3.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega)
  have h5r_cop : (5 : ℕ).Coprime r := h5.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 5 hdvd with h | h <;> omega)
  have hcop1 : (3 ^ a).Coprime (5 ^ b) := Nat.Coprime.pow a b h35_cop
  have hcop2 : (3 ^ a * 5 ^ b).Coprime (r ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c h3r_cop, Nat.Coprime.pow b c h5r_cop⟩
  have hI_le : (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ) ≤ 255 / 128 := by
    have heq : (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ)
        = ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
          * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
      push_cast
      have h1 : (3 : ℚ) ^ a ≠ 0 := by positivity
      have h2 : (5 : ℚ) ^ b ≠ 0 := by positivity
      have h3c : (r : ℚ) ^ c ≠ 0 := by positivity
      field_simp
    rw [heq]
    have f1 : (sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ) ≤ (3 : ℚ) / (3 - 1) :=
      sigma_prime_pow_div_le 3 a h3 (by norm_num)
    have f2 : (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) ≤ (5 : ℚ) / (5 - 1) :=
      sigma_prime_pow_div_le 5 b h5 (by norm_num)
    have f3 : (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) ≤ (r : ℚ) / (r - 1) :=
      sigma_prime_pow_div_le r c hr (by omega)
    have h32 : (3 : ℚ) / (3 - 1) ≤ 3 / 2 := by norm_num
    have h54 : (5 : ℚ) / (5 - 1) ≤ 5 / 4 := by norm_num
    have hr1716 : (r : ℚ) / (r - 1) ≤ 17 / 16 := by
      have h := ratio_le (p := r) (n := 17) (by norm_num) hr17
      norm_num at h; exact h
    have h50 : (0:ℚ) ≤ (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) := by positivity
    have hr0 : (0:ℚ) ≤ (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) := by positivity
    have h12 : ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
        ≤ (3 / 2) * (5 / 4) :=
      mul_le_mul (le_trans f1 h32) (le_trans f2 h54) h50 (by norm_num)
    calc ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ))
        = (((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ)))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by ring
      _ ≤ ((3 / 2) * (5 / 4)) * (17 / 16) :=
          mul_le_mul h12 (le_trans f3 hr1716) hr0 (by norm_num)
      _ = 255 / 128 := by norm_num
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hIgt : 2 - 2 / ((q' : ℚ) + 1)
      < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ) := by
    linarith [hadm, hcast]
  have hgt : ((2 : ℚ) * (q' : ℚ)) / ((q' : ℚ) + 1) < 255 / 128 := by
    rw [adm_iff]
    linarith [hIgt, hI_le]
  have hcross : 2 * (q' : ℚ) < (255 / 128) * ((q' : ℚ) + 1) := (div_lt_iff₀ hq'1).mp hgt
  have hq'255 : (q' : ℚ) < 255 := by nlinarith [hcross]
  have hlt255 : q' < 255 := by exact_mod_cast hq'255
  omega

/-- `{3,5,r}`, `r ≥ 17`: the `v₃ = 1` profile is inadmissible, so admissibility forces
    `a ≥ 2`, i.e. `9 ∣ 3^a * 5^b * r^c`.  Indeed for `a = 1`,
    `I(M) ≤ (σ 3 / 3)(5/4)(17/16) = (4/3)(5/4)(17/16) = 85/48 < 19/10 ≤ 2 − 2/(q'+1)`
    (the last since `q' > r ≥ 17` is a prime `≥ 19`) contradicts admissibility. -/
lemma v3_ge2_of_three_five17 (a b r c q' : ℕ) (hr : Nat.Prime r) (hr17 : 17 ≤ r)
    (hq' : Nat.Prime q') (hq'gt : r < q') (ha1 : 1 ≤ a)
    (hadm : 2 - (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1)) :
    2 ≤ a := by
  have hp3 : Nat.Prime 3 := by norm_num
  have h18 : 18 ≤ q' := by omega
  have hne : q' ≠ 18 := by rintro rfl; norm_num at hq'
  have hq'19 : 19 ≤ q' := by omega
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hlow : (19 : ℚ) / 10 ≤ 2 - 2 / ((q' : ℚ) + 1) := by
    have hdiv : 2 / ((q' : ℚ) + 1) ≤ 1 / 10 := by
      rw [div_le_iff₀ hq'1]
      have : (20:ℚ) ≤ (q':ℚ) + 1 := by exact_mod_cast (by omega : 20 ≤ q' + 1)
      linarith
    linarith
  rcases Nat.lt_or_ge a 2 with hlt | hge
  · have ha : a = 1 := by omega
    subst ha
    simp only [Nat.pow_one] at hadm
    have h5p : Nat.Prime 5 := by norm_num
    have h35_cop : (3 : ℕ).Coprime 5 := by decide
    have h3r : (3 : ℕ).Coprime r := hp3.coprime_iff_not_dvd.mpr (by
      intro hdvd; rcases hr.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega)
    have h5r : (5 : ℕ).Coprime r := h5p.coprime_iff_not_dvd.mpr (by
      intro hdvd; rcases hr.eq_one_or_self_of_dvd 5 hdvd with h | h <;> omega)
    have hcop1 : (3 : ℕ).Coprime (5 ^ b) := by
      have h := Nat.Coprime.pow 1 b h35_cop
      simpa using h
    have hcop2 : (3 * 5 ^ b).Coprime (r ^ c) := by
      rw [Nat.coprime_mul_iff_left]
      exact ⟨by simpa using Nat.Coprime.pow 1 c h3r, Nat.Coprime.pow b c h5r⟩
    have hσ3 : sigma 3 = 4 := by decide
    have hI_le : (sigma (3 * 5 ^ b * r ^ c) : ℚ) / (3 * 5 ^ b * r ^ c : ℚ) ≤ 85 / 48 := by
      have heq : (sigma (3 * 5 ^ b * r ^ c) : ℚ) / (3 * 5 ^ b * r ^ c : ℚ)
          = ((sigma 3 : ℚ) / (3 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by
        rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
        push_cast
        have h1 : ((3 : ℚ)) ≠ 0 := by norm_num
        have h2 : ((5 : ℚ) ^ b) ≠ 0 := by positivity
        have h3c : ((r : ℚ) ^ c) ≠ 0 := by positivity
        field_simp
      rw [heq]
      have hsg : (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) ≤ 5 / 4 :=
        le_trans (sigma_prime_pow_div_le 5 b h5p (by norm_num)) (by norm_num)
      have hsr : (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) ≤ (r : ℚ) / (r - 1) :=
        sigma_prime_pow_div_le r c hr (by omega)
      have hr1716 : (r : ℚ) / (r - 1) ≤ 17 / 16 := by
        have h := ratio_le (p := r) (n := 17) (by norm_num) hr17
        norm_num at h; exact h
      have h5z : (0:ℚ) ≤ (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) := by positivity
      have hrz : (0:ℚ) ≤ (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) := by positivity
      have h12 : ((sigma 3 : ℚ) / (3 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
          ≤ (4 / 3) * (5 / 4) := by
        rw [hσ3]
        exact mul_le_mul (by norm_num) hsg h5z (by norm_num)
      calc ((sigma 3 : ℚ) / (3 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
              * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ))
          = (((sigma 3 : ℚ) / (3 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ)))
              * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by ring
        _ ≤ ((4 / 3) * (5 / 4)) * (17 / 16) := mul_le_mul h12 (le_trans hsr hr1716) hrz (by norm_num)
        _ = 85 / 48 := by norm_num
    have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
    have hIgt : (19 : ℚ) / 10
        < (sigma (3 * 5 ^ b * r ^ c) : ℚ) / (3 * 5 ^ b * r ^ c : ℚ) := by
      linarith [hadm, hcast, hlow]
    have hcon : (85 : ℚ) / 48 < 19 / 10 := by norm_num
    linarith [hIgt, hI_le, hcon]
  · exact hge

/-- **`{3,7,13}` bound.**  Admissible `M = 3^a·7^b·13^c` forces `q' ≤ 17`: the uniform
    `I(M) ≤ (3/2)(7/6)(13/12) = 91/48` and `2 − I(M) < 2/(q'+1)` give `5q' < 91`, i.e.
    `q' ≤ 18`, and `18` is not prime. -/
lemma q17_of_three_seven13 (a b c q' : ℕ) (hq' : Nat.Prime q')
    (hadm : 2 - (sigma (3 ^ a * 7 ^ b * 13 ^ c) : ℚ) / (3 ^ a * 7 ^ b * 13 ^ c : ℚ)
              < 2 / (q' + 1)) :
    q' ≤ 17 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h37_cop : (3 : ℕ).Coprime 7 := by decide
  have h3r_cop : (3 : ℕ).Coprime 13 := by decide
  have h7r_cop : (7 : ℕ).Coprime 13 := by decide
  have hcop1 : (3 ^ a).Coprime (7 ^ b) := Nat.Coprime.pow a b h37_cop
  have hcop2 : (3 ^ a * 7 ^ b).Coprime (13 ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c h3r_cop, Nat.Coprime.pow b c h7r_cop⟩
  have hI_le : (sigma (3 ^ a * 7 ^ b * 13 ^ c) : ℚ) / (3 ^ a * 7 ^ b * 13 ^ c : ℚ) ≤ 91 / 48 := by
    have heq : (sigma (3 ^ a * 7 ^ b * 13 ^ c) : ℚ) / (3 ^ a * 7 ^ b * 13 ^ c : ℚ)
        = ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
          * ((sigma (13 ^ c) : ℚ) / (13 ^ c : ℚ)) := by
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
      push_cast
      have h1 : (3 : ℚ) ^ a ≠ 0 := by positivity
      have h2 : (7 : ℚ) ^ b ≠ 0 := by positivity
      have h3c : (13 : ℚ) ^ c ≠ 0 := by positivity
      field_simp
    rw [heq]
    have f1 : (sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ) ≤ (3 : ℚ) / (3 - 1) :=
      sigma_prime_pow_div_le 3 a h3 (by norm_num)
    have f2 : (sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ) ≤ (7 : ℚ) / (7 - 1) :=
      sigma_prime_pow_div_le 7 b h7 (by norm_num)
    have f3 : (sigma (13 ^ c) : ℚ) / (13 ^ c : ℚ) ≤ (13 : ℚ) / (13 - 1) :=
      sigma_prime_pow_div_le 13 c h13 (by norm_num)
    have h32 : (3 : ℚ) / (3 - 1) ≤ 3 / 2 := by norm_num
    have h76 : (7 : ℚ) / (7 - 1) ≤ 7 / 6 := by norm_num
    have hr1312 : (13 : ℚ) / (13 - 1) ≤ 13 / 12 := by norm_num
    have h70 : (0:ℚ) ≤ (sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ) := by positivity
    have hr0 : (0:ℚ) ≤ (sigma (13 ^ c) : ℚ) / (13 ^ c : ℚ) := by positivity
    have h12 : ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
        ≤ (3 / 2) * (7 / 6) :=
      mul_le_mul (le_trans f1 h32) (le_trans f2 h76) h70 (by norm_num)
    calc ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
            * ((sigma (13 ^ c) : ℚ) / (13 ^ c : ℚ))
        = (((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ)))
            * ((sigma (13 ^ c) : ℚ) / (13 ^ c : ℚ)) := by ring
      _ ≤ ((3 / 2) * (7 / 6)) * (13 / 12) :=
          mul_le_mul h12 (le_trans f3 hr1312) hr0 (by norm_num)
      _ = 91 / 48 := by norm_num
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hIgt : 2 - 2 / ((q' : ℚ) + 1)
      < (sigma (3 ^ a * 7 ^ b * 13 ^ c) : ℚ) / (3 ^ a * 7 ^ b * 13 ^ c : ℚ) := by
    linarith [hadm, hcast]
  have hgt : ((2 : ℚ) * (q' : ℚ)) / ((q' : ℚ) + 1) < 91 / 48 := by
    rw [adm_iff]
    linarith [hIgt, hI_le]
  have hcross : 2 * (q' : ℚ) < (91 / 48) * ((q' : ℚ) + 1) := (div_lt_iff₀ hq'1).mp hgt
  have hbound : (q' : ℚ) < 91 / 5 := by nlinarith [hcross]
  have h19 : (91 : ℚ) / 5 < 19 := by norm_num
  have hlt19 : (q' : ℚ) < 19 := lt_of_lt_of_le hbound (le_of_lt h19)
  have hlt19n : q' < 19 := by exact_mod_cast hlt19
  have hne : q' ≠ 18 := by rintro rfl; norm_num at hq'
  omega

/-- **`{3,7,11}` bound.**  Admissible `M = 3^a·7^b·11^c` forces `q' ≤ 23`: the uniform
    `I(M) ≤ (3/2)(7/6)(11/10) = 77/40` and `2 − I(M) < 2/(q'+1)` give `3q' < 77`, i.e.
    `q' ≤ 25`, and `24, 25` are not prime. -/
lemma q23_of_three_seven11 (a b c q' : ℕ) (hq' : Nat.Prime q')
    (hadm : 2 - (sigma (3 ^ a * 7 ^ b * 11 ^ c) : ℚ) / (3 ^ a * 7 ^ b * 11 ^ c : ℚ)
              < 2 / (q' + 1)) :
    q' ≤ 23 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h37_cop : (3 : ℕ).Coprime 7 := by decide
  have h3r_cop : (3 : ℕ).Coprime 11 := by decide
  have h7r_cop : (7 : ℕ).Coprime 11 := by decide
  have hcop1 : (3 ^ a).Coprime (7 ^ b) := Nat.Coprime.pow a b h37_cop
  have hcop2 : (3 ^ a * 7 ^ b).Coprime (11 ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c h3r_cop, Nat.Coprime.pow b c h7r_cop⟩
  have hI_le : (sigma (3 ^ a * 7 ^ b * 11 ^ c) : ℚ) / (3 ^ a * 7 ^ b * 11 ^ c : ℚ) ≤ 77 / 40 := by
    have heq : (sigma (3 ^ a * 7 ^ b * 11 ^ c) : ℚ) / (3 ^ a * 7 ^ b * 11 ^ c : ℚ)
        = ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
          * ((sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ)) := by
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
      push_cast
      have h1 : (3 : ℚ) ^ a ≠ 0 := by positivity
      have h2 : (7 : ℚ) ^ b ≠ 0 := by positivity
      have h3c : (11 : ℚ) ^ c ≠ 0 := by positivity
      field_simp
    rw [heq]
    have f1 : (sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ) ≤ (3 : ℚ) / (3 - 1) :=
      sigma_prime_pow_div_le 3 a h3 (by norm_num)
    have f2 : (sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ) ≤ (7 : ℚ) / (7 - 1) :=
      sigma_prime_pow_div_le 7 b h7 (by norm_num)
    have f3 : (sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ) ≤ (11 : ℚ) / (11 - 1) :=
      sigma_prime_pow_div_le 11 c h11 (by norm_num)
    have h32 : (3 : ℚ) / (3 - 1) ≤ 3 / 2 := by norm_num
    have h76 : (7 : ℚ) / (7 - 1) ≤ 7 / 6 := by norm_num
    have hr1110 : (11 : ℚ) / (11 - 1) ≤ 11 / 10 := by norm_num
    have h70 : (0:ℚ) ≤ (sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ) := by positivity
    have hr0 : (0:ℚ) ≤ (sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ) := by positivity
    have h12 : ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
        ≤ (3 / 2) * (7 / 6) :=
      mul_le_mul (le_trans f1 h32) (le_trans f2 h76) h70 (by norm_num)
    calc ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
            * ((sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ))
        = (((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ)))
            * ((sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ)) := by ring
      _ ≤ ((3 / 2) * (7 / 6)) * (11 / 10) :=
          mul_le_mul h12 (le_trans f3 hr1110) hr0 (by norm_num)
      _ = 77 / 40 := by norm_num
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hIgt : 2 - 2 / ((q' : ℚ) + 1)
      < (sigma (3 ^ a * 7 ^ b * 11 ^ c) : ℚ) / (3 ^ a * 7 ^ b * 11 ^ c : ℚ) := by
    linarith [hadm, hcast]
  have hgt : ((2 : ℚ) * (q' : ℚ)) / ((q' : ℚ) + 1) < 77 / 40 := by
    rw [adm_iff]
    linarith [hIgt, hI_le]
  have hcross : 2 * (q' : ℚ) < (77 / 40) * ((q' : ℚ) + 1) := (div_lt_iff₀ hq'1).mp hgt
  have hbound : (q' : ℚ) < 77 / 3 := by nlinarith [hcross]
  have h26 : (77 : ℚ) / 3 < 26 := by norm_num
  have hlt26 : (q' : ℚ) < 26 := lt_of_lt_of_le hbound (le_of_lt h26)
  have h25 : q' ≤ 25 := by
    have hlt25 : q' < 26 := by exact_mod_cast hlt26
    omega
  have hne24 : q' ≠ 24 := by rintro rfl; norm_num at hq'
  have hne25 : q' ≠ 25 := by rintro rfl; norm_num at hq'
  omega

/-- **`{3,7,11}`: `9 ∣ M` forced.**  The `v₃ = 1` profile is inadmissible: for `a = 1`,
    `I(M) ≤ (σ3/3)(7/6)(11/10) = (4/3)(7/6)(11/10) = 77/45 < 13/7 ≤ 2 − 2/(q'+1)` (as
    `q' > 11` is a prime, so `q' ≥ 13`), contradicting admissibility.  Hence `a ≥ 2`. -/
lemma v3_ge2_of_three_seven11 (a b c q' : ℕ) (hq' : Nat.Prime q') (hq'11 : 11 < q')
    (ha1 : 1 ≤ a)
    (hadm : 2 - (sigma (3 ^ a * 7 ^ b * 11 ^ c) : ℚ) / (3 ^ a * 7 ^ b * 11 ^ c : ℚ)
              < 2 / (q' + 1)) :
    2 ≤ a := by
  have hp3 : Nat.Prime 3 := by norm_num
  have h12 : 12 ≤ q' := by omega
  have hne : q' ≠ 12 := by rintro rfl; norm_num at hq'
  have hq'13 : 13 ≤ q' := by omega
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hlow : (13 : ℚ) / 7 ≤ 2 - 2 / ((q' : ℚ) + 1) := by
    have hdiv : 2 / ((q' : ℚ) + 1) ≤ 1 / 7 := by
      rw [div_le_iff₀ hq'1]
      have : (14 : ℚ) ≤ (q' : ℚ) + 1 := by exact_mod_cast (by omega : 14 ≤ q' + 1)
      linarith
    linarith
  rcases Nat.lt_or_ge a 2 with hlt | hge
  · have ha : a = 1 := by omega
    subst ha
    simp only [Nat.pow_one] at hadm
    have h7p : Nat.Prime 7 := by norm_num
    have h11p : Nat.Prime 11 := by norm_num
    have h37_cop : (3 : ℕ).Coprime 7 := by decide
    have h3r : (3 : ℕ).Coprime 11 := hp3.coprime_iff_not_dvd.mpr (by
      intro hdvd; rcases h11p.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega)
    have h7r : (7 : ℕ).Coprime 11 := h7p.coprime_iff_not_dvd.mpr (by
      intro hdvd; rcases h11p.eq_one_or_self_of_dvd 7 hdvd with h | h <;> omega)
    have hcop1 : (3 : ℕ).Coprime (7 ^ b) := by
      have h := Nat.Coprime.pow 1 b h37_cop
      simpa using h
    have hcop2 : (3 * 7 ^ b).Coprime (11 ^ c) := by
      rw [Nat.coprime_mul_iff_left]
      exact ⟨by simpa using Nat.Coprime.pow 1 c h3r, Nat.Coprime.pow b c h7r⟩
    have hσ3 : sigma 3 = 4 := by decide
    have hI_le : (sigma (3 * 7 ^ b * 11 ^ c) : ℚ) / (3 * 7 ^ b * 11 ^ c : ℚ) ≤ 77 / 45 := by
      have heq : (sigma (3 * 7 ^ b * 11 ^ c) : ℚ) / (3 * 7 ^ b * 11 ^ c : ℚ)
          = ((sigma 3 : ℚ) / (3 : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
            * ((sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ)) := by
        rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
        push_cast
        have h1 : ((3 : ℚ)) ≠ 0 := by norm_num
        have h2 : ((7 : ℚ) ^ b) ≠ 0 := by positivity
        have h3c : ((11 : ℚ) ^ c) ≠ 0 := by positivity
        field_simp
      rw [heq]
      have hsg : (sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ) ≤ 7 / 6 :=
        le_trans (sigma_prime_pow_div_le 7 b h7p (by norm_num)) (by norm_num)
      have hsr : (sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ) ≤ (11 : ℚ) / (11 - 1) :=
        sigma_prime_pow_div_le 11 c h11p (by norm_num)
      have hr1110 : (11 : ℚ) / (11 - 1) ≤ 11 / 10 := by norm_num
      have h7z : (0:ℚ) ≤ (sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ) := by positivity
      have hrz : (0:ℚ) ≤ (sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ) := by positivity
      have h12' : ((sigma 3 : ℚ) / (3 : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
          ≤ (4 / 3) * (7 / 6) := by
        rw [hσ3]
        exact mul_le_mul (by norm_num) hsg h7z (by norm_num)
      calc ((sigma 3 : ℚ) / (3 : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
              * ((sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ))
          = (((sigma 3 : ℚ) / (3 : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ)))
              * ((sigma (11 ^ c) : ℚ) / (11 ^ c : ℚ)) := by ring
        _ ≤ ((4 / 3) * (7 / 6)) * (11 / 10) :=
            mul_le_mul h12' (le_trans hsr hr1110) hrz (by norm_num)
        _ = 77 / 45 := by norm_num
    have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
    have hIgt : (13 : ℚ) / 7
        < (sigma (3 * 7 ^ b * 11 ^ c) : ℚ) / (3 * 7 ^ b * 11 ^ c : ℚ) := by
      linarith [hadm, hcast, hlow]
    have hcon : (77 : ℚ) / 45 < 13 / 7 := by norm_num
    linarith [hIgt, hI_le, hcon]
  · exact hge

/-- **Grace with `9 | M`, `7 | M`, `11 | M`.**  For every `1 ≤ D ≤ 22`,
    `Ψ'_M(D) ≥ 2D − 24`: for `D ≤ 14` this is `star_3`; for `15 ≤ D ≤ 20` the divisors
    `{1,3,7,9,11}` sum to `31 ≥ 2D−24`; for `D ∈ {21,22}` the divisors `{1,3,7,9,11,21}`
    sum to `52 ≥ 2D−24`. -/
theorem star_3_7_11 {M : ℕ} (hM : M ≠ 0) (h9 : 9 ∣ M) (h7 : 7 ∣ M) (h11 : 11 ∣ M)
    (D : ℕ) (hD1 : 1 ≤ D) (hD22 : D ≤ 22) :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  have h3 : 3 ∣ M := dvd_trans (by norm_num : (3 : ℕ) ∣ 9) h9
  by_cases hD14 : D ≤ 14
  · exact star_3 hM h3 D hD1 hD14
  · push Not at hD14
    by_cases hD20 : D ≤ 20
    · -- 15 ≤ D ≤ 20 : {1,3,7,9,11} gives 31 ≥ 2D−24
      have hsub : ({1, 3, 7, 9, 11} : Finset ℕ) ⊆ M.divisors := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [Nat.mem_divisors]
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨one_dvd M, hM⟩
        · exact ⟨h3, hM⟩
        · exact ⟨h7, hM⟩
        · exact ⟨h9, hM⟩
        · exact ⟨h11, hM⟩
      have hlt : ∀ e ∈ ({1, 3, 7, 9, 11} : Finset ℕ), e < D + 1 := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> omega
      have hsum : ({1, 3, 7, 9, 11} : Finset ℕ).sum id = 31 := by decide
      have := Psi_ge_sum hsub hlt
      rw [hsum] at this
      have : (31 : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
      omega
    · push Not at hD20
      -- D = 21 or 22 : {1,3,7,9,11,21} gives 52 ≥ 2D−24
      have h21 : 21 ∣ M := twentyone_dvd h3 h7
      have hsub : ({1, 3, 7, 9, 11, 21} : Finset ℕ) ⊆ M.divisors := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [Nat.mem_divisors]
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨one_dvd M, hM⟩
        · exact ⟨h3, hM⟩
        · exact ⟨h7, hM⟩
        · exact ⟨h9, hM⟩
        · exact ⟨h11, hM⟩
        · exact ⟨h21, hM⟩
      have hlt : ∀ e ∈ ({1, 3, 7, 9, 11, 21} : Finset ℕ), e < D + 1 := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hsum : ({1, 3, 7, 9, 11, 21} : Finset ℕ).sum id = 52 := by decide
      have := Psi_ge_sum hsub hlt
      rw [hsum] at this
      have : (52 : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
      omega

/-- **`{3,5,r}`, `r ≥ 17`, `v₃ = 2` bound.**  Admissible `M = 3²·5^b·r^c` forces `q' ≤ 23`:
    `I(M) ≤ (σ9/9)(5/4)(17/16) = (13/9)(5/4)(17/16) = 1105/576` and
    `2 − I(M) < 2/(q'+1)` give `47/576 < 2/(q'+1)`, i.e. `47q' < 1105`, so `q' ≤ 23`
    (`q' < 1105/47 < 24`). -/
lemma q23_of_three_five17_a2 {b r c q' : ℕ} (hr : Nat.Prime r) (hr17 : 17 ≤ r)
    (_hq'gt : r < q')
    (hadm : 2 - (sigma (3 ^ 2 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 2 * 5 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1)) :
    q' ≤ 23 := by
  have h5 : Nat.Prime 5 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have h35_cop : ((3:ℕ) ^ 2).Coprime (5 ^ b) := Nat.Coprime.pow 2 b (by decide)
  have h5r_cop : (5 : ℕ).Coprime r := h5.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 5 hdvd with h | h <;> omega)
  have h3r : (3 : ℕ).Coprime r := hp3.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega)
  have h9r_cop : ((3:ℕ) ^ 2).Coprime (r ^ c) := Nat.Coprime.pow 2 c h3r
  have hcop2 : ((3:ℕ) ^ 2 * 5 ^ b).Coprime (r ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨h9r_cop, Nat.Coprime.pow b c h5r_cop⟩
  have hI_le : (sigma (3 ^ 2 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 2 * 5 ^ b * r ^ c : ℚ)
      ≤ 1105 / 576 := by
    have heq : (sigma (3 ^ 2 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 2 * 5 ^ b * r ^ c : ℚ)
        = ((sigma (3 ^ 2) : ℚ) / (3 ^ 2 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
          * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime h35_cop]
      push_cast
      have h1 : ((3 : ℚ) ^ 2) ≠ 0 := by positivity
      have h2 : ((5 : ℚ) ^ b) ≠ 0 := by positivity
      have h3c : ((r : ℚ) ^ c) ≠ 0 := by positivity
      field_simp
    rw [heq]
    have h9f : sigma (3 ^ 2) = 13 := by decide
    have h9b : ((sigma (3 ^ 2) : ℚ) / (3 ^ 2 : ℚ)) ≤ 13 / 9 := by
      rw [h9f]; norm_num
    have f2 : (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) ≤ (5 : ℚ) / (5 - 1) :=
      sigma_prime_pow_div_le 5 b h5 (by norm_num)
    have f3 : (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) ≤ (r : ℚ) / (r - 1) :=
      sigma_prime_pow_div_le r c hr (by omega)
    have h54 : (5 : ℚ) / (5 - 1) ≤ 5 / 4 := by norm_num
    have hr1716 : (r : ℚ) / (r - 1) ≤ 17 / 16 := by
      have h := ratio_le (p := r) (n := 17) (by norm_num) hr17
      norm_num at h; exact h
    have h50 : (0:ℚ) ≤ (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) := by positivity
    have hr0 : (0:ℚ) ≤ (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) := by positivity
    have h12 : ((sigma (3 ^ 2) : ℚ) / (3 ^ 2 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
        ≤ (13 / 9) * (5 / 4) :=
      mul_le_mul h9b (le_trans f2 h54) h50 (by norm_num)
    calc ((sigma (3 ^ 2) : ℚ) / (3 ^ 2 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ))
        = (((sigma (3 ^ 2) : ℚ) / (3 ^ 2 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ)))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by ring
      _ ≤ ((13 / 9) * (5 / 4)) * (17 / 16) :=
          mul_le_mul h12 (le_trans f3 hr1716) hr0 (by norm_num)
      _ = 1105 / 576 := by norm_num
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hIgt : 2 - 2 / ((q' : ℚ) + 1)
      < (sigma (3 ^ 2 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 2 * 5 ^ b * r ^ c : ℚ) := by
    linarith [hadm, hcast]
  have hgt : ((2 : ℚ) * (q' : ℚ)) / ((q' : ℚ) + 1) < 1105 / 576 := by
    rw [adm_iff]
    linarith [hIgt, hI_le]
  have hcross : 2 * (q' : ℚ) < (1105 / 576) * ((q' : ℚ) + 1) := (div_lt_iff₀ hq'1).mp hgt
  have hbound : (q' : ℚ) < 1105 / 47 := by nlinarith [hcross]
  have h24 : (1105 : ℚ) / 47 < 24 := by norm_num
  have hlt24 : (q' : ℚ) < 24 := lt_of_lt_of_le hbound (le_of_lt h24)
  have hlt24n : q' < 24 := by exact_mod_cast hlt24
  omega

/-- **Grace with `27 | M`, `5 | M` (shape `a ≥ 3` of `{3,5,r}`).**  For every divisor
    `D | M` with `1 ≤ D ≤ 59`, `Ψ'_M(D) ≥ 2D − 24`.  Guaranteed divisors are
    `{1,3,5,9,15,27,45}` (from `27|5|M`, `15|9·5|M`, `45|9·5|M`) plus `D` itself; the
    regions `(≤14)`, `(15–28)`, `(29–45)`, `(46–59)` use the graduated sets
    `{1,3,5,9,15}`, `…+27`, `…+45`, each plus `D`, and `sum + D ≥ 2D − 24` in each
    (thresholds `33 + D`, `60 + D`, `105 + D`). -/
theorem star_3_5_27 {M : ℕ} (hM : M ≠ 0) (h27 : 27 ∣ M) (h5 : 5 ∣ M) (hD : D ∣ M)
    (hD1 : 1 ≤ D) (hD59 : D ≤ 59) :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  have h9 : 9 ∣ M := dvd_trans (by norm_num : (9 : ℕ) ∣ 27) h27
  have h3 : 3 ∣ M := dvd_trans (by norm_num : (3 : ℕ) ∣ 9) h9
  have h15 : 15 ∣ M := fifteen_dvd h3 h5
  by_cases hD14 : D ≤ 14
  · exact star_3 hM h3 D hD1 hD14
  · push Not at hD14
    by_cases hD28 : D ≤ 28
    · -- {1,3,5,9,15} gives 33 ≥ 2D−24
      have hsub : ({1, 3, 5, 9, 15} : Finset ℕ) ⊆ M.divisors := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [Nat.mem_divisors]
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨one_dvd M, hM⟩
        · exact ⟨h3, hM⟩
        · exact ⟨h5, hM⟩
        · exact ⟨h9, hM⟩
        · exact ⟨h15, hM⟩
      have hlt : ∀ e ∈ ({1, 3, 5, 9, 15} : Finset ℕ), e < D + 1 := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> omega
      have hsum : ({1, 3, 5, 9, 15} : Finset ℕ).sum id = 33 := by decide
      have := Psi_ge_sum hsub hlt
      rw [hsum] at this
      have : (33 : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
      omega
    · push Not at hD28
      by_cases hD45 : D ≤ 45
      · -- {1,3,5,9,15,27,D} gives 60 + D ≥ 2D−24 (covers D ≤ 45)
        have hset : ({1, 3, 5, 9, 15, 27, D} : Finset ℕ) ⊆ M.divisors := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rw [Nat.mem_divisors]
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨one_dvd M, hM⟩
          · exact ⟨h3, hM⟩
          · exact ⟨h5, hM⟩
          · exact ⟨h9, hM⟩
          · exact ⟨h15, hM⟩
          · exact ⟨h27, hM⟩
          · exact ⟨hD, hM⟩
        have hne : D ∉ ({1, 3, 5, 9, 15, 27} : Finset ℕ) := by
          intro hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with h | h | h | h | h | h <;> omega
        have hlt : ∀ e ∈ ({1, 3, 5, 9, 15, 27, D} : Finset ℕ), e < D + 1 := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hsum : ({1, 3, 5, 9, 15, 27, D} : Finset ℕ).sum id = 60 + D := by
          have hset' : ({1, 3, 5, 9, 15, 27, D} : Finset ℕ)
              = insert D ({1, 3, 5, 9, 15, 27} : Finset ℕ) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [hset', Finset.sum_insert hne,
            show ({1, 3, 5, 9, 15, 27} : Finset ℕ).sum id = 60 by decide]
          simp only [id_eq]
          ring
        have := Psi_ge_sum hset hlt
        rw [hsum] at this
        have : ((60 + D : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
        push_cast at this
        omega
      · push Not at hD45
        -- D ≥ 46: {1,3,5,9,15,27,45,D} gives 105 + D ≥ 2D−24
        have h45 : 45 ∣ M :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 9 5 by decide) h9 h5
        have hset : ({1, 3, 5, 9, 15, 27, 45, D} : Finset ℕ) ⊆ M.divisors := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rw [Nat.mem_divisors]
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨one_dvd M, hM⟩
          · exact ⟨h3, hM⟩
          · exact ⟨h5, hM⟩
          · exact ⟨h9, hM⟩
          · exact ⟨h15, hM⟩
          · exact ⟨h27, hM⟩
          · exact ⟨h45, hM⟩
          · exact ⟨hD, hM⟩
        have hne : D ∉ ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ) := by
          intro hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with h | h | h | h | h | h | h <;> omega
        have hlt : ∀ e ∈ ({1, 3, 5, 9, 15, 27, 45, D} : Finset ℕ), e < D + 1 := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hsum : ({1, 3, 5, 9, 15, 27, 45, D} : Finset ℕ).sum id = 105 + D := by
          have hset' : ({1, 3, 5, 9, 15, 27, 45, D} : Finset ℕ)
              = insert D ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [hset', Finset.sum_insert hne,
            show ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ).sum id = 105 by decide]
          simp only [id_eq]
          ring
        have := Psi_ge_sum hset hlt
        rw [hsum] at this
        have : ((105 + D : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
        push_cast at this
        omega

/-- **`(★)` for the `a = 2` profile of `{3,5,r}`, `r ≥ 17`.**  With `v₃(M) = 2`,
    admissibility forces `q' ≤ 23` (`q23_of_three_five17_a2`), so every divisor
    `D < q'` satisfies `D ≤ 22` and `star_3_5` (valid to `D ≤ 31`) closes the
    profile.  This completes the `{3,5,r≥17}` shape when `a = 2` (and `a = 1` is
    excluded by `v3_ge2_of_three_five17`); the branch `a ≥ 3`, where only
    `q' ≤ 254` is currently known, remains open. -/
theorem star_three_five17_a2 (b r c q' D : ℕ) (hr : Nat.Prime r) (hr17 : 17 ≤ r)
    (hq'gt : r < q') (hb : 1 ≤ b)
    (hadm : 2 - (sigma (3 ^ 2 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 2 * 5 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1))
    (hD : D ∣ (3 ^ 2 * 5 ^ b * r ^ c)) (hD1 : 1 ≤ D) (hDlt : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (3 ^ 2 * 5 ^ b * r ^ c) (D + 1) : ℤ) := by
  have hq23 := q23_of_three_five17_a2 hr hr17 hq'gt hadm
  have hD22 : D ≤ 22 := by omega
  have hM : 3 ^ 2 * 5 ^ b * r ^ c ≠ 0 := by positivity
  have h5b : (5 : ℕ) ∣ 5 ^ b := dvd_pow_self 5 (by omega)
  have h3 : (3 : ℕ) ∣ 3 ^ 2 * 5 ^ b * r ^ c := by
    have hself : (3 : ℕ) ∣ 3 ^ 2 * (5 ^ b * r ^ c) :=
      (dvd_pow_self 3 (by norm_num)).mul_right (5 ^ b * r ^ c)
    rwa [show 3 ^ 2 * (5 ^ b * r ^ c) = 3 ^ 2 * 5 ^ b * r ^ c from by ring] at hself
  have h5 : (5 : ℕ) ∣ 3 ^ 2 * 5 ^ b * r ^ c := by
    have h51 := h5b.mul_right (3 ^ 2)
    have h52 := h51.mul_right (r ^ c)
    rwa [show (5 ^ b * 3 ^ 2) * r ^ c = 3 ^ 2 * 5 ^ b * r ^ c from by ring] at h52
  exact star_3_5 hM h3 h5 hD hD1 (by omega)

/-- **`{3,5,r}`, `r ≥ 17`, `v₃ = 3` bound.**  Admissible `M = 3³·5^b·r^c` forces `q' ≤ 60`:
    `I(M) ≤ (σ27/27)(5/4)(17/16) = (40/27)(5/4)(17/16) = 425/216`; with the window
    `2 − I(M) < 2/(q'+1)` this gives `7q' < 425`, i.e. `q' < 425/7 < 61`. -/
lemma q60_of_three_five17_a3 {b r c q' : ℕ} (hr : Nat.Prime r) (hr17 : 17 ≤ r)
    (_hq'gt : r < q')
    (hadm : 2 - (sigma (3 ^ 3 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 3 * 5 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1)) :
    q' ≤ 60 := by
  have h5 : Nat.Prime 5 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have h35_cop : ((3:ℕ) ^ 3).Coprime (5 ^ b) := Nat.Coprime.pow 3 b (by decide)
  have h5r_cop : (5 : ℕ).Coprime r := h5.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 5 hdvd with h | h <;> omega)
  have h3r : (3 : ℕ).Coprime r := hp3.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega)
  have h27r_cop : ((3:ℕ) ^ 3).Coprime (r ^ c) := Nat.Coprime.pow 3 c h3r
  have hcop2 : ((3:ℕ) ^ 3 * 5 ^ b).Coprime (r ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨h27r_cop, Nat.Coprime.pow b c h5r_cop⟩
  have hI_le : (sigma (3 ^ 3 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 3 * 5 ^ b * r ^ c : ℚ)
      ≤ 425 / 216 := by
    have heq : (sigma (3 ^ 3 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 3 * 5 ^ b * r ^ c : ℚ)
        = ((sigma (3 ^ 3) : ℚ) / (3 ^ 3 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
          * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime h35_cop]
      push_cast
      have h1 : ((3 : ℚ) ^ 3) ≠ 0 := by positivity
      have h2 : ((5 : ℚ) ^ b) ≠ 0 := by positivity
      have h3c : ((r : ℚ) ^ c) ≠ 0 := by positivity
      field_simp
    rw [heq]
    have h27f : sigma (3 ^ 3) = 40 := by decide
    have h27b : ((sigma (3 ^ 3) : ℚ) / (3 ^ 3 : ℚ)) ≤ 40 / 27 := by
      rw [h27f]; norm_num
    have f2 : (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) ≤ (5 : ℚ) / (5 - 1) :=
      sigma_prime_pow_div_le 5 b h5 (by norm_num)
    have f3 : (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) ≤ (r : ℚ) / (r - 1) :=
      sigma_prime_pow_div_le r c hr (by omega)
    have h54 : (5 : ℚ) / (5 - 1) ≤ 5 / 4 := by norm_num
    have hr1716 : (r : ℚ) / (r - 1) ≤ 17 / 16 := by
      have h := ratio_le (p := r) (n := 17) (by norm_num) hr17
      norm_num at h; exact h
    have h50 : (0:ℚ) ≤ (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) := by positivity
    have hr0 : (0:ℚ) ≤ (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) := by positivity
    have h12b : ((sigma (3 ^ 3) : ℚ) / (3 ^ 3 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
        ≤ (40 / 27) * (5 / 4) :=
      mul_le_mul h27b (le_trans f2 h54) h50 (by norm_num)
    calc ((sigma (3 ^ 3) : ℚ) / (3 ^ 3 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ))
        = (((sigma (3 ^ 3) : ℚ) / (3 ^ 3 : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ)))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by ring
      _ ≤ ((40 / 27) * (5 / 4)) * (17 / 16) :=
          mul_le_mul h12b (le_trans f3 hr1716) hr0 (by norm_num)
      _ = 425 / 216 := by norm_num
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hIgt : 2 - 2 / ((q' : ℚ) + 1)
      < (sigma (3 ^ 3 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 3 * 5 ^ b * r ^ c : ℚ) := by
    linarith [hadm, hcast]
  have hgt : ((2 : ℚ) * (q' : ℚ)) / ((q' : ℚ) + 1) < 425 / 216 := by
    rw [adm_iff]
    linarith [hIgt, hI_le]
  have hcross : 2 * (q' : ℚ) < (425 / 216) * ((q' : ℚ) + 1) := (div_lt_iff₀ hq'1).mp hgt
  have hbound : (q' : ℚ) < 425 / 7 := by nlinarith [hcross]
  have h61 : (425 : ℚ) / 7 < 61 := by norm_num
  have hlt61 : (q' : ℚ) < 61 := lt_trans hbound h61
  have hlt61n : q' < 61 := by exact_mod_cast hlt61
  omega

/-- **`(★)` for the `a = 3` profile of `{3,5,r}`, `r ≥ 17`.**  With `v₃(M) = 3`,
    admissibility forces `q' ≤ 60` (`q60_of_three_five17_a3`), so every divisor
    `D < q'` satisfies `D ≤ 59` and `star_3_5_27` (valid to `D ≤ 59`) closes the
    profile. -/
theorem star_three_five17_a3 (b r c q' D : ℕ) (hr : Nat.Prime r) (hr17 : 17 ≤ r)
    (hq'gt : r < q') (hb : 1 ≤ b)
    (hadm : 2 - (sigma (3 ^ 3 * 5 ^ b * r ^ c) : ℚ) / (3 ^ 3 * 5 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1))
    (hD : D ∣ (3 ^ 3 * 5 ^ b * r ^ c)) (hD1 : 1 ≤ D) (hDlt : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (3 ^ 3 * 5 ^ b * r ^ c) (D + 1) : ℤ) := by
  have hq60 := q60_of_three_five17_a3 hr hr17 hq'gt hadm
  have hD59 : D ≤ 59 := by omega
  have hM : 3 ^ 3 * 5 ^ b * r ^ c ≠ 0 := by positivity
  have h27pow : (27 : ℕ) ∣ 3 ^ 3 := by
    rw [show (27:ℕ) = 3 ^ 3 by norm_num]
  have h27 : 27 ∣ 3 ^ 3 * 5 ^ b * r ^ c := by
    have hs := h27pow.mul_right (5 ^ b * r ^ c)
    rwa [show 3 ^ 3 * (5 ^ b * r ^ c) = 3 ^ 3 * 5 ^ b * r ^ c from by ring] at hs
  have h5b : (5 : ℕ) ∣ 5 ^ b := dvd_pow_self 5 (by omega)
  have h5 : (5 : ℕ) ∣ 3 ^ 3 * 5 ^ b * r ^ c := by
    have h51 := h5b.mul_right (3 ^ 3)
    have h52 := h51.mul_right (r ^ c)
    rwa [show (5 ^ b * 3 ^ 3) * r ^ c = 3 ^ 3 * 5 ^ b * r ^ c from by ring] at h52
  exact star_3_5_27 hM h27 h5 hD hD1 hD59

set_option maxHeartbeats 1000000 in
/-- **Grace with `81, 135 ∣ M` (shape `a ≥ 4` of `{3,5,r}`).**  For any `M` with
    `81, 135 ∣ M`, every divisor `D ∣ M` with `1 ≤ D ≤ 345` satisfies `(★)`.
    Guaranteed divisors `{1,3,5,9,15,27,45,81,135}` (from `81 ∣ M` and
    `9·5 ∣ M`, `27·5 ∣ M`) plus `D` itself; bands `(≤14)`, `(15–28)`, `(29–45)`,
    `(46–81)`, `(82–135)`, `(136–345)` use `33`, `60+D`, `105+D`, `186+D`, `321+D`,
    each ≥ `2D − 24`.  With `q' ≤ 254` this covers `a ≥ 4`: `D < q' ⟹ D ≤ 253 ≤ 345`. -/
theorem star_3_5_81_135 {M D : ℕ} (hM : M ≠ 0) (h81 : 81 ∣ M) (h135 : 135 ∣ M)
    (hD : D ∣ M) (hD1 : 1 ≤ D) (hD345 : D ≤ 345) :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  have h3 : 3 ∣ M := dvd_trans (by norm_num : (3 : ℕ) ∣ 81) h81
  have h5 : 5 ∣ M := dvd_trans (by norm_num : (5 : ℕ) ∣ 135) h135
  have h9 : 9 ∣ M := dvd_trans (by norm_num : (9 : ℕ) ∣ 81) h81
  have h15 : 15 ∣ M := fifteen_dvd h3 h5
  have h27 : 27 ∣ M := dvd_trans (by norm_num : (27 : ℕ) ∣ 81) h81
  have h45 : 45 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 9 5 by decide) h9 h5
  have s5 : ({1, 3, 5, 9, 15} : Finset ℕ).sum id = 33 := rfl
  have s6 : ({1, 3, 5, 9, 15, 27} : Finset ℕ).sum id = 60 := rfl
  have s7 : ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ).sum id = 105 := rfl
  have s8 : ({1, 3, 5, 9, 15, 27, 45, 81} : Finset ℕ).sum id = 186 := rfl
  have s9 : ({1, 3, 5, 9, 15, 27, 45, 81, 135} : Finset ℕ).sum id = 321 := rfl
  by_cases hD14 : D ≤ 14
  · exact star_3 hM h3 D hD1 hD14
  · push Not at hD14
    by_cases hD28 : D ≤ 28
    · -- {1,3,5,9,15} gives 33 ≥ 2D−24
      have hsub : ({1, 3, 5, 9, 15} : Finset ℕ) ⊆ M.divisors := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [Nat.mem_divisors]
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨one_dvd M, hM⟩
        · exact ⟨h3, hM⟩
        · exact ⟨h5, hM⟩
        · exact ⟨h9, hM⟩
        · exact ⟨h15, hM⟩
      have hlt : ∀ e ∈ ({1, 3, 5, 9, 15} : Finset ℕ), e < D + 1 := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> omega
      have hsum : ({1, 3, 5, 9, 15} : Finset ℕ).sum id = 33 := by decide
      have := Psi_ge_sum hsub hlt
      rw [hsum] at this
      have : (33 : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
      omega
    · push Not at hD28
      by_cases hD45 : D ≤ 45
      · -- {1,3,5,9,15,27,D} gives 60 + D ≥ 2D−24 (⟺ D ≤ 84)
        have hset : (insert D ({1, 3, 5, 9, 15, 27} : Finset ℕ)) ⊆ M.divisors := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rw [Nat.mem_divisors]
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hD, hM⟩
          · exact ⟨one_dvd M, hM⟩
          · exact ⟨h3, hM⟩
          · exact ⟨h5, hM⟩
          · exact ⟨h9, hM⟩
          · exact ⟨h15, hM⟩
          · exact ⟨h27, hM⟩
        have hne : D ∉ ({1, 3, 5, 9, 15, 27} : Finset ℕ) := by
          intro hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with h | h | h | h | h | h <;> omega
        have hlt : ∀ e ∈ (insert D ({1, 3, 5, 9, 15, 27} : Finset ℕ)), e < D + 1 := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hsum : (insert D ({1, 3, 5, 9, 15, 27} : Finset ℕ)).sum id = 60 + D := by
          rw [Finset.sum_insert hne, s6]
          simp only [id_eq]
          ring
        have := Psi_ge_sum hset hlt
        rw [hsum] at this
        have : ((60 + D : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
        push_cast at this
        omega
      · push Not at hD45
        by_cases hD81 : D ≤ 81
        · -- {1,3,5,9,15,27,45,D} gives 105 + D ≥ 2D−24 (⟺ D ≤ 129)
          have hset : (insert D ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ)) ⊆ M.divisors := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rw [Nat.mem_divisors]
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨hD, hM⟩
            · exact ⟨one_dvd M, hM⟩
            · exact ⟨h3, hM⟩
            · exact ⟨h5, hM⟩
            · exact ⟨h9, hM⟩
            · exact ⟨h15, hM⟩
            · exact ⟨h27, hM⟩
            · exact ⟨h45, hM⟩
          have hne : D ∉ ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ) := by
            intro hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with h | h | h | h | h | h | h <;> omega
          have hlt : ∀ e ∈ (insert D ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ)), e < D + 1 := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hsum : (insert D ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ)).sum id = 105 + D := by
            rw [Finset.sum_insert hne, s7]
            simp only [id_eq]
            ring
          have := Psi_ge_sum hset hlt
          rw [hsum] at this
          have : ((105 + D : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
          push_cast at this
          omega
        · push Not at hD81
          by_cases hD135 : D ≤ 135
          · -- {1,3,5,9,15,27,45,81,D} gives 186 + D ≥ 2D−24 (⟺ D ≤ 210)
            have hset : (insert D ({1, 3, 5, 9, 15, 27, 45, 81} : Finset ℕ))
                ⊆ M.divisors := by
              intro e he
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rw [Nat.mem_divisors]
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨hD, hM⟩
              · exact ⟨one_dvd M, hM⟩
              · exact ⟨h3, hM⟩
              · exact ⟨h5, hM⟩
              · exact ⟨h9, hM⟩
              · exact ⟨h15, hM⟩
              · exact ⟨h27, hM⟩
              · exact ⟨h45, hM⟩
              · exact ⟨h81, hM⟩
            have hne : D ∉ ({1, 3, 5, 9, 15, 27, 45, 81} : Finset ℕ) := by
              intro hc
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with h | h | h | h | h | h | h | h <;> omega
            have hlt : ∀ e ∈ (insert D ({1, 3, 5, 9, 15, 27, 45, 81} : Finset ℕ)),
                e < D + 1 := by
              intro e he
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hsum : (insert D ({1, 3, 5, 9, 15, 27, 45, 81} : Finset ℕ)).sum id
                = 186 + D := by
              rw [Finset.sum_insert hne, s8]
              simp only [id_eq]
              ring
            have := Psi_ge_sum hset hlt
            rw [hsum] at this
            have : ((186 + D : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
            push_cast at this
            omega
          · push Not at hD135
            -- D ≥ 136: {1,3,5,9,15,27,45,81,135,D} gives 321 + D ≥ 2D−24 (⟺ D ≤ 345)
            have hset : (insert D ({1, 3, 5, 9, 15, 27, 45, 81, 135} : Finset ℕ))
                ⊆ M.divisors := by
              intro e he
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rw [Nat.mem_divisors]
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨hD, hM⟩
              · exact ⟨one_dvd M, hM⟩
              · exact ⟨h3, hM⟩
              · exact ⟨h5, hM⟩
              · exact ⟨h9, hM⟩
              · exact ⟨h15, hM⟩
              · exact ⟨h27, hM⟩
              · exact ⟨h45, hM⟩
              · exact ⟨h81, hM⟩
              · exact ⟨h135, hM⟩
            have hne : D ∉ ({1, 3, 5, 9, 15, 27, 45, 81, 135} : Finset ℕ) := by
              intro hc
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with h | h | h | h | h | h | h | h | h <;> omega
            have hlt : ∀ e ∈ (insert D ({1, 3, 5, 9, 15, 27, 45, 81, 135} : Finset ℕ)),
                e < D + 1 := by
              intro e he
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hsum : (insert D ({1, 3, 5, 9, 15, 27, 45, 81, 135} : Finset ℕ)).sum id
                = 321 + D := by
              rw [Finset.sum_insert hne, s9]
              simp only [id_eq]
              ring
            have := Psi_ge_sum hset hlt
            rw [hsum] at this
            have : ((321 + D : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
            push_cast at this
            omega

/-- **`(★)` for the `a ≥ 4` profiles of `{3,5,r}`, `r ≥ 17`.**  For `M = 3^a·5^b·r^c`
    with `a ≥ 4` and `b ≥ 1`, the crude window `I(M) ≤ 255/128` (`q254_of_three_five17`)
    forces `q' ≤ 254`, so every divisor `D < q'` has `D ≤ 253 ≤ 345`; `a ≥ 4 ∧ b ≥ 1`
    give `81 ∣ M` and `135 ∣ M`, and `star_3_5_81_135` closes the profile. -/
theorem star_three_five17_ge4 (a b r c q' D : ℕ) (hr : Nat.Prime r) (hr17 : 17 ≤ r)
    (hq'gt : r < q') (hb : 1 ≤ b) (hge : 4 ≤ a)
    (hadm : 2 - (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1))
    (hD : D ∣ (3 ^ a * 5 ^ b * r ^ c)) (hD1 : 1 ≤ D) (hDlt : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (3 ^ a * 5 ^ b * r ^ c) (D + 1) : ℤ) := by
  have hq254 := q254_of_three_five17 a b r c q' hr hr17 hq'gt hadm
  have hD345 : D ≤ 345 := by omega
  have hM : 3 ^ a * 5 ^ b * r ^ c ≠ 0 := by positivity
  have h5b : (5 : ℕ) ∣ 5 ^ b := dvd_pow_self 5 (by omega)
  have h81a : (81 : ℕ) ∣ 3 ^ a := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num]
    exact Nat.pow_dvd_pow 3 hge
  have h81M : 81 ∣ 3 ^ a * 5 ^ b * r ^ c := by
    have hs := h81a.mul_right (5 ^ b * r ^ c)
    rwa [show 3 ^ a * (5 ^ b * r ^ c) = 3 ^ a * 5 ^ b * r ^ c from by ring] at hs
  have h27a : (27 : ℕ) ∣ 3 ^ a := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
    exact Nat.pow_dvd_pow 3 (show 3 ≤ a by omega)
  have h275cop : Nat.Coprime 27 5 := by decide
  have h27n : 27 ∣ 3 ^ a * 5 ^ b := h27a.mul_right (5 ^ b)
  have h5n : 5 ∣ 3 ^ a * 5 ^ b := by
    have h51 := h5b.mul_right (3 ^ a)
    rwa [show 5 ^ b * 3 ^ a = 3 ^ a * 5 ^ b from by ring] at h51
  have h135b : (135 : ℕ) ∣ 3 ^ a * 5 ^ b := by
    have hb2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd h275cop h27n h5n
    rwa [show (27 : ℕ) * 5 = 135 by norm_num] at hb2
  have h135M : 135 ∣ 3 ^ a * 5 ^ b * r ^ c := h135b.mul_right (r ^ c)
  exact star_3_5_81_135 hM h81M h135M hD hD1 hD345

/-- **`(★)` for the whole shape `{3,5,r}`, `r ≥ 17` — every `a ≥ 1`.**  Cases:
    `a = 1` excluded by `v3_ge2_of_three_five17` (contradiction); `a = 2` closed by
    `q23_of_three_five17_a2` + `star_three_five17_a2` (`D ≤ 59` window);
    `a = 3` closed by `q60_of_three_five17_a3` + `star_3_5_27` (`D ≤ 59`);
    `a ≥ 4` closed by `q254_of_three_five17` + `star_3_5_81_135` (`D ≤ 253 ≤ 345`). -/
theorem three_five17_star (a b r c q' D : ℕ) (hr : Nat.Prime r) (hr17 : 17 ≤ r)
    (hq' : Nat.Prime q') (hq'gt : r < q') (ha1 : 1 ≤ a) (hb : 1 ≤ b)
    (hadm : 2 - (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1))
    (hD : D ∣ (3 ^ a * 5 ^ b * r ^ c)) (hD1 : 1 ≤ D) (hDlt : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (3 ^ a * 5 ^ b * r ^ c) (D + 1) : ℤ) := by
  rcases Nat.lt_or_ge a 4 with ha4 | hge
  · rcases Nat.lt_or_ge a 3 with ha3 | hge3
    · rcases Nat.lt_or_ge a 2 with ha2 | hge2
      · -- a = 1 : v₃ forces a ≥ 2, contradiction
        have h2le := v3_ge2_of_three_five17 a b r c q' hr hr17 hq' hq'gt ha1 hadm
        omega
      · -- a = 2
        have hae : a = 2 := by omega
        subst hae
        exact star_three_five17_a2 b r c q' D hr hr17 hq'gt hb hadm hD hD1 hDlt
    · -- a = 3
      have hae : a = 3 := by omega
      subst hae
      exact star_three_five17_a3 b r c q' D hr hr17 hq'gt hb hadm hD hD1 hDlt
  · -- a ≥ 4
    exact star_three_five17_ge4 a b r c q' D hr hr17 hq'gt hb hge hadm hD hD1 hDlt

/-! ### `{3,5,7}` σ-route — decomposition of divisors

    For this shape `sup I = 35/16 > 2`, so admissibility is vacuous on abundant
    sub-profiles and there is no `q'` cap: `(★)` has to be proved D-side, from the
    divisor structure itself, with the window used only as a coupling
    (`def·(q'+1) < 2M`, hence `def·D < 2M` for `D < q'`).  First ingredient: every
    divisor of `3^a·5^b·7^c` splits as `3^x·5^y·7^z`. -/

/-- Splitting a divisor of a product of two coprime parts. -/
lemma cop_split2 (A B : ℕ) (hcop : A.Coprime B) {D : ℕ} (hDD : D ∣ A * B) :
    ∃ D₁ D₂, D = D₁ * D₂ ∧ D₁ ∣ A ∧ D₂ ∣ B := by
  refine ⟨Nat.gcd D A, Nat.gcd D B, ?_, ?_, ?_⟩
  · exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hDD).symm
  · exact Nat.gcd_dvd_right D A
  · exact Nat.gcd_dvd_right D B

/-- **Decomposition of divisors for `{3,5,7}`.**  Every divisor of `3^a·5^b·7^c` is a
    product of prime powers `3^x·5^y·7^z` with `x ≤ a`, `y ≤ b`, `z ≤ c`. -/
lemma seven_decompose (a b c D : ℕ) (hD : D ∣ 3 ^ a * 5 ^ b * 7 ^ c) :
    ∃ x y z, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ D = 3 ^ x * 5 ^ y * 7 ^ z := by
  have h37 : ((3 : ℕ) ^ a * 5 ^ b).Coprime (7 ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c (by decide), Nat.Coprime.pow b c (by decide)⟩
  obtain ⟨D₁, D₂, hD12, hD₁, hD₂⟩ := cop_split2 (3 ^ a * 5 ^ b) (7 ^ c) h37 hD
  have h35 : ((3 : ℕ) ^ a).Coprime (5 ^ b) := Nat.Coprime.pow a b (by decide)
  obtain ⟨D₃, D₄, hD34, hD₃, hD₄⟩ := cop_split2 (3 ^ a) (5 ^ b) h35 hD₁
  obtain ⟨x, hx, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hD₃
  obtain ⟨y, hy, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hD₄
  obtain ⟨z, hz, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hD₂
  exact ⟨x, y, z, hx, hy, hz, by rw [hD12, hD34]⟩

/-- Geometric divisor sum, subtraction-free: for `p ≥ 2`,
    `(p−1)·(1 + p + … + pⁿ) + 1 = p^{n+1}`. -/
lemma geom_sum_prime {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (p - 1) * ∑ i ∈ Finset.range (n + 1), p ^ i + 1 = p ^ (n + 1) := by
  have hp1 : 0 < p := by omega
  induction n with
  | zero => simp [Nat.sub_add_cancel hp1]
  | succ n ih =>
    have h2 : ((1 : ℕ) + (p - 1)) * p ^ (n + 1) = p ^ (n + 1) * p := by
      rw [Nat.mul_comm, Nat.add_comm 1 (p - 1), Nat.sub_add_cancel hp1]
    calc (p - 1) * ∑ i ∈ Finset.range (n + 2), p ^ i + 1
        = ((p - 1) * ∑ i ∈ Finset.range (n + 1), p ^ i + 1) + (p - 1) * p ^ (n + 1) := by
          rw [Finset.sum_range_succ]; ring
      _ = p ^ (n + 1) * p := by rw [ih, ← h2, Nat.add_mul, Nat.one_mul]
      _ = p ^ (n + 2) := by
          have hp2 : (p:ℕ) ^ (n + 2) = p ^ (n + 1) * p := Nat.pow_succ p (n + 1)
          rw [hp2]

/-- Exact `σ(3^a)` in subtraction-free closed form: `2·σ(3^a) + 1 = 3^{a+1}`. -/
lemma sigma_three_pow (a : ℕ) : 2 * sigma (3 ^ a) + 1 = 3 ^ (a + 1) := by
  rw [sigma_prime_pow_sum (show Nat.Prime 3 by decide)]
  exact geom_sum_prime (show 2 ≤ (3 : ℕ) by decide) a

/-- Exact `σ(5^b)`: `4·σ(5^b) + 1 = 5^{b+1}`. -/
lemma sigma_five_pow (b : ℕ) : 4 * sigma (5 ^ b) + 1 = 5 ^ (b + 1) := by
  rw [sigma_prime_pow_sum (show Nat.Prime 5 by decide)]
  exact geom_sum_prime (show 2 ≤ (5 : ℕ) by decide) b

/-- Exact `σ(7^c)`: `6·σ(7^c) + 1 = 7^{c+1}`. -/
lemma sigma_seven_pow (c : ℕ) : 6 * sigma (7 ^ c) + 1 = 7 ^ (c + 1) := by
  rw [sigma_prime_pow_sum (show Nat.Prime 7 by decide)]
  exact geom_sum_prime (show 2 ≤ (7 : ℕ) by decide) c

/-- `σ` splits over the three coprime parts of a `{3,5,7}`-divisor. -/
lemma sigma_split_357 (x y z : ℕ) :
    sigma (3 ^ x * 5 ^ y * 7 ^ z) = sigma (3 ^ x) * sigma (5 ^ y) * sigma (7 ^ z) := by
  have c35 : (3 ^ x).Coprime (5 ^ y) := Nat.Coprime.pow x y (by decide)
  have c37 : (3 ^ x).Coprime (7 ^ z) := Nat.Coprime.pow x z (by decide)
  have c57 : (5 ^ y).Coprime (7 ^ z) := Nat.Coprime.pow y z (by decide)
  have c357 : (3 ^ x * 5 ^ y).Coprime (7 ^ z) := by
    rw [Nat.coprime_mul_iff_left]; exact ⟨c37, c57⟩
  rw [sigma_mul_of_coprime c357, sigma_mul_of_coprime c35]

/-- **Ψ ≥ σ bridge.**  Every divisor of `D` is a divisor of `M` and is `< D+1`,
    so `Ψ'_M(D+1)` dominates the full divisor sum `σ(D)`. -/
lemma psi_ge_sigma_dvd {M D : ℕ} (hM0 : 0 < M) (hDM : D ∣ M) :
    sigma D ≤ Psi M (D + 1) := by
  have hne : (M : ℕ) ≠ 0 := by omega
  have hsub : D.divisors ⊆ M.divisors := by
    intro e he
    rcases Nat.mem_divisors.mp he with ⟨hev, _⟩
    exact Nat.mem_divisors.mpr ⟨hev.trans hDM, hne⟩
  have hlt : ∀ e ∈ D.divisors, e < D + 1 := by
    intro e he
    rcases Nat.mem_divisors.mp he with ⟨hev, he0⟩
    exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hev)
  calc sigma D = (D.divisors).sum id := rfl
    _ ≤ Psi M (D + 1) := Psi_ge_sum hsub hlt

/-- `5 ∤ 3^k` — coprime-prime impossibility, used to certify lifted family members. -/
lemma five_not_dvd_three_pow (k : ℕ) : ¬ ((5 : ℕ) ∣ 3 ^ k) := by
  induction k with
  | zero =>
    intro h5
    rw [Nat.pow_zero] at h5
    have hx1 : (5 : ℕ) = 1 := Nat.dvd_one.mp h5
    omega
  | succ k ih =>
    intro h
    rw [show (3 : ℕ) ^ (k + 1) = 3 ^ k * 3 from by rw [Nat.pow_succ]] at h
    exact ih ((Nat.Coprime.dvd_mul_right (show (5 : ℕ).Coprime 3 by decide)).mp h)

/-- `σ(D) ≥ D+1` for `D ≥ 2`. -/
lemma sigma_ge_succ {D : ℕ} (hD2 : 2 ≤ D) : D + 1 ≤ sigma D := by
  have h1m : (1 : ℕ) ∈ D.divisors := Nat.mem_divisors.mpr ⟨Nat.one_dvd D, by omega⟩
  have hDm : (D : ℕ) ∈ D.divisors := Nat.mem_divisors.mpr ⟨Nat.dvd_refl D, by omega⟩
  have hsub : ({1, D} : Finset ℕ) ⊆ D.divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]
      exact h1m
    · rcases Finset.mem_singleton.mp h with hxe
      rw [hxe]
      exact hDm
  have hpair : ({1, D} : Finset ℕ).sum id = (D : ℕ) + 1 := by
    have h1n : ((1 : ℕ)) ∉ ({D} : Finset ℕ) := by
      by_contra hc
      have hx1 : (1 : ℕ) = D := Finset.mem_singleton.mp hc
      omega
    rw [Finset.sum_insert h1n, Finset.sum_singleton]
    show (1 : ℕ) + D = D + 1
    omega
  calc (D : ℕ) + 1 = ({1, D} : Finset ℕ).sum id := hpair.symm
    _ ≤ sigma D := Finset.sum_le_sum_of_subset hsub

/-- **Ψ split bridge.**  `Ψ'_M(D+1)` ≥ σ(D) plus the sum of any family of divisors of
    `M` that are `≤ D` but **not** divisors of `D` (they are necessarily `≠ 0`). -/
lemma psi_ge_split {M D : ℕ} {s2 : Finset ℕ} (hM0 : 0 < M) (hDM : D ∣ M)
    (hs2 : ∀ e ∈ s2, e ∣ M ∧ e ≤ D ∧ ¬ (e ∣ D)) :
    sigma D + s2.sum id ≤ Psi M (D + 1) := by
  have hdisj : Disjoint (Nat.divisors D) s2 := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rcases Nat.mem_divisors.mp ha with ⟨hadv, _⟩
    rcases hs2 b hb with ⟨_, _, hbnd⟩
    apply hbnd
    rw [← hab]
    exact hadv
  have hsub : (Nat.divisors D ∪ s2) ⊆ M.divisors := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · rcases Nat.mem_divisors.mp h with ⟨hev, _⟩
      exact Nat.mem_divisors.mpr ⟨hev.trans hDM, by omega⟩
    · rcases hs2 e h with ⟨hqv, _, _⟩
      exact Nat.mem_divisors.mpr ⟨hqv, by omega⟩
  have hlt : ∀ e ∈ (Nat.divisors D ∪ s2), e < D + 1 := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · rcases Nat.mem_divisors.mp h with ⟨hev, he0⟩
      exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hev)
    · rcases hs2 e h with ⟨_, hle, _⟩
      exact Nat.lt_succ_of_le hle
  calc sigma D + s2.sum id = ((Nat.divisors D ∪ s2).sum id) := by
        rw [Finset.sum_union hdisj]
        rfl
    _ ≤ Psi M (D + 1) := Psi_ge_sum hsub hlt

/-- **Trivial band for the `{3,5,7}` D-side.**  `D ≤ 25` is far too small to break the
    (★) inequality. -/
lemma star_small_357 {M D : ℕ} (hM0 : 0 < M) (hDM : D ∣ M) (hD1 : 1 ≤ D) (hD25 : D ≤ 25) :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  by_cases hD2 : 2 ≤ D
  · have hsig : sigma D ≤ Psi M (D + 1) := psi_ge_sigma_dvd hM0 hDM
    have hge : (D : ℕ) + 1 ≤ sigma D := sigma_ge_succ hD2
    calc (2 * D : ℤ) - 24 ≤ ((D + 1 : ℕ) : ℤ) := by
          have hcastD : ((D : ℤ)) ≤ 25 := by exact_mod_cast hD25
          push_cast
          linarith
      _ ≤ ((sigma D : ℕ) : ℤ) := by exact_mod_cast hge
      _ ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast hsig
  · have hDz : (D : ℕ) = 1 := by omega
    subst hDz
    have hsub : ({1} : Finset ℕ) ⊆ M.divisors := by
      intro x hx
      rcases Finset.mem_singleton.mp hx with hxe
      rw [hxe]
      exact Nat.mem_divisors.mpr ⟨Nat.one_dvd M, by omega⟩
    have hΨ1 : ((1 : ℕ)) ≤ Psi M (1 + 1) := Psi_ge_sum hsub (by
      intro e he
      rcases Finset.mem_singleton.mp he with hxe
      rw [hxe]
      omega)
    have hcast : ((1 : ℤ)) ≤ ((Psi M (1 + 1) : ℕ) : ℤ) := by exact_mod_cast hΨ1
    push_cast
    linarith

/-- **Core `D`-side star for support-`{3}` profiles in `{3,5,7}`.**  With
    `D = 3^{t+2}` in range (`t+2 ≤ a`), the lifted 5-family `5D/9, 5D/27, …, 5·3^t`
    supplies the σ-shortfall: `σ(3^{t+2}) + Σ_{j≤t} 5·3^j = 21·3^t − 3`, and
    `21·3^t − 3 ≥ 2·3^{t+2} − 24 = 18·3^t − 24` unconditionally. -/
lemma star_357_pure3 (t a b c : ℕ) (hb : 1 ≤ b) (hx : t + 2 ≤ a) :
    (2 * (3 ^ (t + 2)) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ (t + 2) + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hAt : ¬ ((5:ℕ) ∣ 3 ^ (t + 2)) := five_not_dvd_three_pow (t + 2)
  have hmem : ∀ j ≤ t, (5:ℕ) * 3 ^ j ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      5 * 3 ^ j ≤ 3 ^ (t + 2) ∧ ¬ (5 * 3 ^ j ∣ 3 ^ (t + 2)) := by
    intro j hj
    refine ⟨⟨3 ^ (a - j) * 5 ^ (b - 1) * 7 ^ c, ?_⟩, ?_, ?_⟩
    · have h3aj : (3:ℕ) ^ a = 3 ^ j * 3 ^ (a - j) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel (by omega : j ≤ a)]
      have h5b : (5:ℕ) ^ b = 5 * 5 ^ (b - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb]
      rw [h3aj, h5b]
      ring
    · have h9 : ((5:ℕ)) ≤ 3 ^ 2 := by norm_num
      have hstep : (5 : ℕ) * 3 ^ j ≤ 3 ^ 2 * 3 ^ j := by
        calc (5 : ℕ) * 3 ^ j = 3 ^ j * 5 := by ring
          _ ≤ 3 ^ j * 3 ^ 2 := Nat.mul_le_mul_left _ h9
          _ = 3 ^ 2 * 3 ^ j := by ring
      have hPX : ((3:ℕ)) ^ 2 * 3 ^ j = 3 ^ (j + 2) := by rw [Nat.pow_add, mul_comm]
      have hmono2 : (3:ℕ) ^ (j + 2) ≤ 3 ^ (t + 2) :=
        Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) (by omega : j + 2 ≤ t + 2)
      calc (5:ℕ) * 3 ^ j ≤ 3 ^ 2 * 3 ^ j := hstep
        _ = 3 ^ (j + 2) := hPX
        _ ≤ 3 ^ (t + 2) := hmono2
    · intro hcon
      exact hAt (Nat.dvd_trans ⟨3 ^ j, rfl⟩ hcon)
  set s2 : Finset ℕ := Finset.image (fun j : ℕ => (5:ℕ) * 3 ^ j) (Finset.range (t + 1))
    with hfn
  have hs2 : ∀ e ∈ s2, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧ e ≤ 3 ^ (t + 2) ∧ ¬ (e ∣ 3 ^ (t + 2)) := by
    intro e he
    rw [hfn, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem j (by have hj1 := Finset.mem_range.mp hj; omega)
  have hInj : Set.InjOn (fun j : ℕ => (5:ℕ) * 3 ^ j) (↑(Finset.range (t + 1))) := by
    intro j hj k hk h5
    have h3eq : (3:ℕ) ^ j = 3 ^ k :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < (5:ℕ)) h5
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (3:ℕ)) h3eq
  have hDM : (3:ℕ) ^ (t + 2) ∣ 3 ^ a * 5 ^ b * 7 ^ c := by
    have h3a2 : (3:ℕ) ^ a = 3 ^ (t + 2) * 3 ^ (a - (t + 2)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hx]
    exact ⟨3 ^ (a - (t + 2)) * 5 ^ b * 7 ^ c, by rw [h3a2]; ring⟩
  have hsplit : sigma (3 ^ (t + 2)) + s2.sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ (t + 2) + 1) :=
    psi_ge_split hMpos hDM hs2
  -- powers of 3 as ℤ-lines in the atom `↑(3^t)`
  have hpp : (3:ℕ) ^ (t + 1) = 3 * 3 ^ t := by rw [Nat.pow_succ, mul_comm]
  have hpq : (3:ℕ) ^ (t + 2) = 3 * 3 ^ (t + 1) := by rw [Nat.pow_succ, mul_comm]
  have hpr : (3:ℕ) ^ (t + 3) = 3 * 3 ^ (t + 2) := by rw [Nat.pow_succ, mul_comm]
  have hAz : ((0:ℤ)) ≤ ↑((3:ℕ) ^ t) := by exact_mod_cast Nat.zero_le _
  have hP1z : ↑((3:ℕ) ^ (t + 1)) = ((3:ℤ)) * ↑((3:ℕ) ^ t) := by exact_mod_cast hpp
  have hP2z : ↑((3:ℕ) ^ (t + 2)) = ((3:ℤ)) * ↑((3:ℕ) ^ (t + 1)) := by exact_mod_cast hpq
  have hP3z : ↑((3:ℕ) ^ (t + 3)) = ((3:ℤ)) * ↑((3:ℕ) ^ (t + 2)) := by exact_mod_cast hpr
  -- the two exact σ-identities, cast to ℤ
  have hSz : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ (t + 2)) : ℕ)) + 1 = ↑((3:ℕ) ^ (t + 3)) := by
    exact_mod_cast sigma_three_pow (t + 2)
  have hEN : ((2:ℕ)) * ∑ j ∈ Finset.range (t + 1), ((3:ℕ) ^ j) + 1 = (3:ℕ) ^ (t + 1) :=
    geom_sum_prime (p := (3:ℕ)) (by norm_num) t
  have hEz : ((2:ℤ)) * (↑(∑ j ∈ Finset.range (t + 1), ((3:ℕ) ^ j))) + 1 =
      ↑((3:ℕ) ^ (t + 1)) := by exact_mod_cast hEN
  -- family sum into ℤ: F = 5·E
  have hFz : ↑(s2.sum id) = ((5:ℤ)) * ↑(∑ j ∈ Finset.range (t + 1), ((3:ℕ) ^ j)) := by
    rw [hfn, Finset.sum_image hInj]
    simp only [id_eq]
    exact_mod_cast (Finset.mul_sum _ _ _).symm
  have e1 : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ (t + 2)) : ℕ)) =
      ((27:ℤ)) * ↑((3:ℕ) ^ t) - 1 := by
    linarith [hSz, hP3z, hP2z, hP1z, hAz]
  have eE : ((2:ℤ)) * (↑(∑ j ∈ Finset.range (t + 1), ((3:ℕ) ^ j))) =
      ((3:ℤ)) * ↑((3:ℕ) ^ t) - 1 := by
    linarith [hEz, hP1z, hAz]
  -- doubled cover: 2(σ + F) = 42·3^t − 6 ≥ 36·3^t − 48 = 2(2·3^{t+2} − 24)
  calc ((2:ℤ)) * ↑((3:ℕ) ^ (t + 2)) - 24
      ≤ ((sigma (3 ^ (t + 2)) : ℕ) + (s2.sum id : ℕ) : ℤ) := by
        linarith [e1, eE, hFz, hP2z, hP1z, hAz]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ (t + 2) + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

/-- Splitting a prime power at a bounded exponent: `q^n = q^(n−k)·q^k` for `k ≤ n`. -/
lemma pow_split_le (q n k : ℕ) (h : k ≤ n) : q ^ n = q ^ (n - k) * q ^ k := by
  have hsum : n - k + k = n := Nat.sub_add_cancel h
  have hpa : q ^ (n - k + k) = q ^ (n - k) * q ^ k := Nat.pow_add q (n - k) k
  rw [← hpa, hsum]

/-- A divisor coprime to `m` cannot divide a positive power of `m` unless it is `1`. -/
lemma cop_not_dvd_pow {p m k : ℕ} (hcop : (p:ℕ).Coprime m) (hp1 : 1 < p) :
    ¬ (p ∣ m ^ k) := by
  intro h
  have hpk : (p:ℕ).Coprime (m ^ k) := Nat.Coprime.pow_right k hcop
  have h1 : (p:ℕ) = 1 := Nat.eq_one_of_dvd_coprimes hpk (Nat.dvd_refl p) h
  omega

/-- `(3·7^j) ≠ (5·7^j')` — the two single-prime lift families over `7` are disjoint. -/
lemma three_seven_ne_five_seven (j j' : ℕ) : (3:ℕ) * 7 ^ j ≠ 5 * 7 ^ j' := by
  intro h
  by_cases hle : j ≤ j'
  · have hnpos : ((7:ℕ) ^ j) ≠ 0 := by positivity
    have hnpos2 : ((7:ℕ) ^ (j' - j)) ≠ 0 := by positivity
    rw [pow_split_le 7 j' j hle, ← Nat.mul_assoc 5 (7 ^ (j' - j)) (7 ^ j)] at h
    have h6 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hnpos) h
    have hge : (5:ℕ) ≤ 5 * 7 ^ (j' - j) :=
      Nat.le_mul_of_pos_right 5 (Nat.pos_of_ne_zero hnpos2)
    omega
  · have hlt : j' < j := by omega
    have hnpos : ((7:ℕ) ^ j') ≠ 0 := by positivity
    have hnpos2 : ((7:ℕ) ^ (j - j')) ≠ 0 := by positivity
    rw [pow_split_le 7 j j' (le_of_lt hlt), ← Nat.mul_assoc 3 (7 ^ (j - j')) (7 ^ j')] at h
    have h6 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hnpos) h
    have hw : 1 ≤ j - j' := by omega
    have h7le : (7:ℕ) ≤ 7 ^ (j - j') := by
      calc (7:ℕ) = 7 ^ 1 := (Nat.pow_one 7).symm
        _ ≤ 7 ^ (j - j') := Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) hw
    have hge : (5:ℕ) < 3 * 7 ^ (j - j') := by
      calc (5:ℕ) < 21 := by norm_num
        _ = 3 * 7 := by ring
        _ ≤ 3 * 7 ^ (j - j') := by
            exact Nat.mul_le_mul_left _ h7le
    omega

/-- **Core `D`-side star for support-`{5}` profiles in `{3,5,7}`.**  With `D = 5^y`
    (`y ≥ 1`, `y ≤ b`), the lifted 3-family `3·5^j, 3·5^{j+1}, …, 3·5^{y−1}`
    supplies the σ-shortfall:
    `σ(5^y) + Σ_{j<y} 3·5^j = 2·5^y − 1 ≥ 2·5^y − 24` unconditionally. -/
lemma star_357_pure5 (y a b c : ℕ) (hy1 : 1 ≤ y) (hyb : y ≤ b) (ha1 : 1 ≤ a) :
    (2 * (5 ^ y) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (5 ^ y + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hAt : ¬ ((3:ℕ) ∣ 5 ^ y) := cop_not_dvd_pow (by decide) (by norm_num)
  have hmem : ∀ j ≤ y - 1, (3:ℕ) * 5 ^ j ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      3 * 5 ^ j ≤ 5 ^ y ∧ ¬ (3 * 5 ^ j ∣ 5 ^ y) := by
    intro j hj
    refine ⟨⟨3 ^ (a - 1) * 5 ^ (b - j) * 7 ^ c, ?_⟩, ?_, ?_⟩
    · have h3a1 : (3:ℕ)^a = 3 * 3 ^ (a - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ha1]
      have h5bj : (5:ℕ)^b = 5 ^ j * 5 ^ (b - j) := by
        rw [Nat.mul_comm, ← Nat.pow_add,
          Nat.sub_add_cancel (show j ≤ b from by omega)]
      rw [h3a1, h5bj]
      ring
    · have h35 : ((3:ℕ)) ≤ 5 := by norm_num
      have hstep : (3:ℕ) * 5 ^ j ≤ 5 * 5 ^ j := by
        calc (3:ℕ) * 5 ^ j = 5 ^ j * 3 := by ring
          _ ≤ 5 ^ j * 5 := Nat.mul_le_mul_left _ h35
          _ = 5 * 5 ^ j := by ring
      have hP : (5:ℕ) * 5 ^ j = 5 ^ (j + 1) := by rw [Nat.mul_comm, Nat.pow_succ]
      have hmono : (5:ℕ) ^ (j + 1) ≤ 5 ^ y :=
        Nat.pow_le_pow_right (by norm_num : 0 < (5:ℕ)) (by omega : j + 1 ≤ y)
      calc (3:ℕ) * 5 ^ j ≤ 5 * 5 ^ j := hstep
        _ = 5 ^ (j + 1) := hP
        _ ≤ 5 ^ y := hmono
    · intro hcon
      exact hAt (Nat.dvd_trans ⟨5 ^ j, rfl⟩ hcon)
  set s2 : Finset ℕ := Finset.image (fun j : ℕ => (3:ℕ) * 5 ^ j) (Finset.range y)
    with hfn
  have hs2 : ∀ e ∈ s2, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧ e ≤ 5 ^ y ∧ ¬ (e ∣ 5 ^ y) := by
    intro e he
    rw [hfn, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem j (by have hj1 := Finset.mem_range.mp hj; omega)
  have hInj : Set.InjOn (fun j : ℕ => (3:ℕ) * 5 ^ j) (↑(Finset.range y)) := by
    intro j hj k hk h3
    have h5eq : (5:ℕ) ^ j = 5 ^ k :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < (3:ℕ)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (5:ℕ)) h5eq
  have hDM : (5:ℕ) ^ y ∣ 3 ^ a * 5 ^ b * 7 ^ c := by
    have h5b2 : (5:ℕ) ^ b = 5 ^ y * 5 ^ (b - y) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hyb]
    exact ⟨3 ^ a * 5 ^ (b - y) * 7 ^ c, by rw [h5b2]; ring⟩
  have hsplit : sigma (5 ^ y) + s2.sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (5 ^ y + 1) :=
    psi_ge_split hMpos hDM hs2
  -- powers of 5 as ℤ-lines in the atom `↑(5^y)`
  have hpp : (5:ℕ) ^ (y + 1) = 5 * 5 ^ y := by rw [Nat.pow_succ, mul_comm]
  have hAz : ((0:ℤ)) ≤ ↑((5:ℕ) ^ y) := by exact_mod_cast Nat.zero_le _
  have hP1z : ↑((5:ℕ) ^ (y + 1)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) := by exact_mod_cast hpp
  have hSz : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) + 1 = ↑((5:ℕ) ^ (y + 1)) := by
    exact_mod_cast sigma_five_pow y
  have hEN : ((4:ℕ)) * ∑ j ∈ Finset.range y, ((5:ℕ) ^ j) + 1 = (5:ℕ) ^ y := by
    rw [show (y:ℕ) = y - 1 + 1 from by omega]
    exact geom_sum_prime (p := (5:ℕ)) (by norm_num) (y - 1)
  have hEz : ((4:ℤ)) * (↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j))) + 1 = ↑((5:ℕ) ^ y) := by
    exact_mod_cast hEN
  have hFz : ↑(s2.sum id) = ((3:ℤ)) * ↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j)) := by
    rw [hfn, Finset.sum_image hInj]
    simp only [id_eq]
    exact_mod_cast (Finset.mul_sum _ _ _).symm
  have e1 : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) - 1 := by
    linarith [hSz, hP1z, hAz]
  have eE : ((4:ℤ)) * (↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j))) = ↑((5:ℕ) ^ y) - 1 := by
    linarith [hEz, hAz]
  calc ((2:ℤ)) * ↑((5:ℕ) ^ y) - 24
      ≤ ((sigma (5 ^ y) : ℕ) + (s2.sum id : ℕ) : ℤ) := by
        linarith [e1, eE, hFz]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (5 ^ y + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

/-- **Core `D`-side star for support-`{7}` profiles in `{3,5,7}`.**  With `D = 7^z`
    (`z ≥ 2`, `z ≤ c`), the two lifted families `{3·7^j : j < z}` and `{5·7^j : j < z}`
    together with σ give
    `σ(7^z) + Σ 3·7^j + Σ 5·7^j = (15·7^z − 9)/6 ≥ 2·7^z − 24 ⟺ 7^z ≥ 45`,
    exactly the band `z ≥ 2` (`7^2 = 49`).  `z = 1` means `D = 7 ≤ 25` and is covered
    by `star_small_357`. -/
lemma star_357_pure7 (z a b c : ℕ) (hz2 : 2 ≤ z) (hzc : z ≤ c) (ha1 : 1 ≤ a)
    (hb1 : 1 ≤ b) :
    (2 * (7 ^ z) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (7 ^ z + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hAt3 : ¬ ((3:ℕ) ∣ 7 ^ z) := cop_not_dvd_pow (by decide) (by norm_num)
  have hAt5 : ¬ ((5:ℕ) ∣ 7 ^ z) := cop_not_dvd_pow (by decide) (by norm_num)
  have hmem3 : ∀ j ≤ z - 1, (3:ℕ) * 7 ^ j ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      3 * 7 ^ j ≤ 7 ^ z ∧ ¬ (3 * 7 ^ j ∣ 7 ^ z) := by
    intro j hj
    refine ⟨⟨3 ^ (a - 1) * 5 ^ b * 7 ^ (c - j), ?_⟩, ?_, ?_⟩
    · have h3a1 : (3:ℕ)^a = 3 * 3 ^ (a - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ha1]
      have h7cj : (7:ℕ)^c = 7^j * 7 ^ (c - j) := by
        rw [Nat.mul_comm, ← Nat.pow_add,
          Nat.sub_add_cancel (show j ≤ c from by omega)]
      rw [h3a1, h7cj]
      ring
    · have hp7 : ((3:ℕ)) ≤ 7 := by norm_num
      have hstep : (3:ℕ) * 7 ^ j ≤ 7 * 7 ^ j := by
        calc (3:ℕ) * 7 ^ j = 7 ^ j * 3 := by ring
          _ ≤ 7 ^ j * 7 := Nat.mul_le_mul_left _ hp7
          _ = 7 * 7 ^ j := by ring
      have hP : (7:ℕ) * 7 ^ j = 7 ^ (j + 1) := by rw [Nat.mul_comm, Nat.pow_succ]
      have hmono : (7:ℕ) ^ (j + 1) ≤ 7 ^ z :=
        Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) (by omega : j + 1 ≤ z)
      calc (3:ℕ) * 7 ^ j ≤ 7 * 7 ^ j := hstep
        _ = 7 ^ (j + 1) := hP
        _ ≤ 7 ^ z := hmono
    · intro hcon
      exact hAt3 (Nat.dvd_trans ⟨7 ^ j, rfl⟩ hcon)
  have hmem5 : ∀ j ≤ z - 1, (5:ℕ) * 7 ^ j ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      5 * 7 ^ j ≤ 7 ^ z ∧ ¬ (5 * 7 ^ j ∣ 7 ^ z) := by
    intro j hj
    refine ⟨⟨3 ^ a * 5 ^ (b - 1) * 7 ^ (c - j), ?_⟩, ?_, ?_⟩
    · have h5b1 : (5:ℕ)^b = 5 * 5 ^ (b - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb1]
      have h7cj : (7:ℕ)^c = 7^j * 7 ^ (c - j) := by
        rw [Nat.mul_comm, ← Nat.pow_add,
          Nat.sub_add_cancel (show j ≤ c from by omega)]
      rw [h5b1, h7cj]
      ring
    · have hp7 : ((5:ℕ)) ≤ 7 := by norm_num
      have hstep : (5:ℕ) * 7 ^ j ≤ 7 * 7 ^ j := by
        calc (5:ℕ) * 7 ^ j = 7 ^ j * 5 := by ring
          _ ≤ 7 ^ j * 7 := Nat.mul_le_mul_left _ hp7
          _ = 7 * 7 ^ j := by ring
      have hP : (7:ℕ) * 7 ^ j = 7 ^ (j + 1) := by rw [Nat.mul_comm, Nat.pow_succ]
      have hmono : (7:ℕ) ^ (j + 1) ≤ 7 ^ z :=
        Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) (by omega : j + 1 ≤ z)
      calc (5:ℕ) * 7 ^ j ≤ 7 * 7 ^ j := hstep
        _ = 7 ^ (j + 1) := hP
        _ ≤ 7 ^ z := hmono
    · intro hcon
      exact hAt5 (Nat.dvd_trans ⟨7 ^ j, rfl⟩ hcon)
  set s2 : Finset ℕ := Finset.image (fun j : ℕ => (3:ℕ) * 7 ^ j) (Finset.range z)
    with hfn2
  set s3 : Finset ℕ := Finset.image (fun j : ℕ => (5:ℕ) * 7 ^ j) (Finset.range z)
    with hfn3
  have hs2 : ∀ e ∈ s2, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧ e ≤ 7 ^ z ∧ ¬ (e ∣ 7 ^ z) := by
    intro e he
    rw [hfn2, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem3 j (by have hj1 := Finset.mem_range.mp hj; omega)
  have hs3 : ∀ e ∈ s3, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧ e ≤ 7 ^ z ∧ ¬ (e ∣ 7 ^ z) := by
    intro e he
    rw [hfn3, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem5 j (by have hj1 := Finset.mem_range.mp hj; omega)
  have hInj2 : Set.InjOn (fun j : ℕ => (3:ℕ) * 7 ^ j) (↑(Finset.range z)) := by
    intro j hj k hk h3
    have h7eq : (7:ℕ) ^ j = 7 ^ k :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < (3:ℕ)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (7:ℕ)) h7eq
  have hInj3 : Set.InjOn (fun j : ℕ => (5:ℕ) * 7 ^ j) (↑(Finset.range z)) := by
    intro j hj k hk h3
    have h7eq : (7:ℕ) ^ j = 7 ^ k :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < (5:ℕ)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (7:ℕ)) h7eq
  have hDM : (7:ℕ) ^ z ∣ 3 ^ a * 5 ^ b * 7 ^ c := by
    have h7c2 : (7:ℕ) ^ c = 7 ^ z * 7 ^ (c - z) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hzc]
    exact ⟨3 ^ a * 5 ^ b * 7 ^ (c - z), by rw [h7c2]; ring⟩
  have hsplit : sigma (7 ^ z) + (s2 ∪ s3).sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (7 ^ z + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact hs2 e h
    · exact hs3 e h
  have hdisj : Disjoint s2 s3 := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rw [hfn2, Finset.mem_image] at ha
    rw [hfn3, Finset.mem_image] at hb
    rcases ha with ⟨j, hj, rfl⟩
    rcases hb with ⟨j', hj', rfl⟩
    exact three_seven_ne_five_seven j j' hab
  -- powers of 7 as ℤ-lines in the atom `↑(7^z)`
  have hpp : (7:ℕ) ^ (z + 1) = 7 * 7 ^ z := by rw [Nat.pow_succ, mul_comm]
  have hAz : ((0:ℤ)) ≤ ↑((7:ℕ) ^ z) := by exact_mod_cast Nat.zero_le _
  have hP1z : ↑((7:ℕ) ^ (z + 1)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) := by exact_mod_cast hpp
  have hSz : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) + 1 = ↑((7:ℕ) ^ (z + 1)) := by
    exact_mod_cast sigma_seven_pow z
  have hEN : ((6:ℕ)) * ∑ j ∈ Finset.range z, ((7:ℕ) ^ j) + 1 = (7:ℕ) ^ z := by
    rw [show (z:ℕ) = z - 1 + 1 from by omega]
    exact geom_sum_prime (p := (7:ℕ)) (by norm_num) (z - 1)
  have hEz : ((6:ℤ)) * (↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j))) + 1 = ↑((7:ℕ) ^ z) := by
    exact_mod_cast hEN
  have hF2z : ↑(s2.sum id) = ((3:ℤ)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j)) := by
    rw [hfn2, Finset.sum_image hInj2]
    simp only [id_eq]
    exact_mod_cast (Finset.mul_sum _ _ _).symm
  have hF3z : ↑(s3.sum id) = ((5:ℤ)) * ↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j)) := by
    rw [hfn3, Finset.sum_image hInj3]
    simp only [id_eq]
    exact_mod_cast (Finset.mul_sum _ _ _).symm
  have hUz : (((s2 ∪ s3).sum id : ℕ) : ℤ) =
      (↑(s2.sum id : ℕ) + (↑(s3.sum id : ℕ) : ℤ)) := by
    exact_mod_cast (Finset.sum_union hdisj)
  -- band atom: 7^2 = 49 ≤ 7^z
  have h72 : ((49:ℤ)) ≤ ↑((7:ℕ) ^ z) := by
    have h7pow : (7:ℕ)^2 ≤ (7:ℕ)^z :=
      Nat.pow_le_pow_right (by norm_num : 0 < (7:ℕ)) (by omega)
    exact_mod_cast h7pow
  have e1 : ((6:ℤ)) * (↑(sigma ((7:ℕ) ^ z) : ℕ)) = ((7:ℤ)) * ↑((7:ℕ) ^ z) - 1 := by
    linarith [hSz, hP1z, hAz]
  have eE : ((6:ℤ)) * (↑(∑ j ∈ Finset.range z, ((7:ℕ) ^ j))) = ↑((7:ℕ) ^ z) - 1 := by
    linarith [hEz, hAz]
  calc ((2:ℤ)) * ↑((7:ℕ) ^ z) - 24
      ≤ ((sigma (7 ^ z) : ℕ) + ((s2 ∪ s3).sum id : ℕ) : ℤ) := by
        linarith [e1, eE, hF2z, hF3z, hUz, h72]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (7 ^ z + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

/-- **`D = M` corner of the `{3,5,7}` D-side.**  If the carrier itself satisfies the
    deficit to satisfy `(2M − σM)·(D+1) ≤ 2M`.  This is the coupling used at the
    saturation end of the `D`-side case analysis. -/
lemma def_coupling (M D q' : ℕ) (hM0 : 0 < M) (hDlt : D < q')
    (hadm : 2 - (sigma M : ℚ) / (M : ℚ) < 2 / (q' + 1)) :
    (2 * M - sigma M) * (D + 1) ≤ 2 * M := by
  by_cases hsat : 2 * M ≤ sigma M
  · have hz : 2 * M - sigma M = 0 := by omega
    rw [hz, Nat.zero_mul]
    omega
  · have hσMlt : sigma M < 2 * M := by omega
    have hMne : (M : ℕ) ≠ 0 := by omega
    have hm0 : ((M : ℚ)) ≠ 0 := by exact_mod_cast hMne
    have hMq : 0 < ((M : ℚ)) := by exact_mod_cast hM0
    have hq0 : 0 < ((q' : ℚ)) + 1 := by positivity
    have hA2m : ((sigma M : ℚ)) < 2 * ((M : ℚ)) := by exact_mod_cast hσMlt
    have hsubpos : 0 < 2 * ((M : ℚ)) - ((sigma M : ℚ)) := sub_pos.mpr hA2m
    have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
    have hIgt : 2 - 2 / ((q' : ℚ) + 1) < (sigma M : ℚ) / (M : ℚ) := by linarith [hadm, hcast]
    have hgt : ((2 : ℚ) * (q' : ℚ)) / ((q' : ℚ) + 1) < (sigma M : ℚ) / (M : ℚ) := by
      rw [adm_iff]
      linarith [hIgt]
    -- cross-multiply by the positives `M` and `(q'+1)`; cancel the two denominators
    have hA4 : 2 * ((M : ℚ)) - 2 * ((M : ℚ)) / ((q' : ℚ) + 1) < (sigma M : ℚ) := by
      have hA1 : ((M : ℚ)) * (2 - 2 / ((q' : ℚ) + 1)) < ((M : ℚ)) * ((sigma M : ℚ) / ((M : ℚ))) :=
        mul_lt_mul_of_pos_left hIgt hMq
      have hA2 : ((M : ℚ)) * ((sigma M : ℚ) / ((M : ℚ))) = ((sigma M : ℚ)) := by
        rw [mul_comm, div_mul_cancel₀ ((sigma M : ℚ)) hm0]
      have hA3 : ((M : ℚ)) * (2 - 2 / ((q' : ℚ) + 1))
          = 2 * ((M : ℚ)) - 2 * ((M : ℚ)) / ((q' : ℚ) + 1) := by field_simp
      linarith [hA1, hA2, hA3]
    have hB1 : ((q' : ℚ) + 1) * (2 * ((M : ℚ)) - 2 * ((M : ℚ)) / ((q' : ℚ) + 1))
        < ((sigma M : ℚ)) * (((q' : ℚ)) + 1) := by
      have hb := mul_lt_mul_of_pos_left hA4 hq0
      rwa [mul_comm ((q' : ℚ) + 1) ((sigma M : ℚ))] at hb
    have hB2 : ((q' : ℚ) + 1) * (2 * ((M : ℚ)) / ((q' : ℚ) + 1)) = 2 * ((M : ℚ)) := by
      rw [mul_comm, div_mul_cancel₀ (2 * ((M : ℚ))) (by positivity : ((q' : ℚ)) + 1 ≠ 0)]
    have hB4 : ((q' : ℚ) + 1) * (2 * ((M : ℚ)) - 2 * ((M : ℚ)) / ((q' : ℚ) + 1))
        = 2 * ((M : ℚ)) * (((q' : ℚ)) + 1) - 2 * ((M : ℚ)) := by
      rw [mul_sub, hB2]
      ring
    -- `A(q'+1) > 2m·q' = 2m·(q'+1) − 2m` ⟹ `(2m − A)(q'+1) < 2m`
    have hB : 2 * ((M : ℚ)) * (((q' : ℚ)) + 1) - 2 * ((M : ℚ))
        < ((sigma M : ℚ)) * (((q' : ℚ)) + 1) := by
      linarith [hB1, hB4]
    have hexp : (2 * ((M : ℚ)) - ((sigma M : ℚ))) * (((q' : ℚ)) + 1)
        = 2 * ((M : ℚ)) * (((q' : ℚ)) + 1) - ((sigma M : ℚ)) * (((q' : ℚ)) + 1) := by ring
    have hC : (2 * ((M : ℚ)) - ((sigma M : ℚ))) * (((q' : ℚ)) + 1) < 2 * ((M : ℚ)) := by
      linarith [hB, hexp]
    -- drop to `D`: multiply by the nonnegative factor `2m − A`
    have hD1le : ((D : ℚ)) + 1 ≤ ((q' : ℚ)) + 1 := by exact_mod_cast (by omega : D + 1 ≤ q' + 1)
    have hmono : (2 * ((M : ℚ)) - ((sigma M : ℚ))) * (((D : ℚ)) + 1)
        ≤ (2 * ((M : ℚ)) - ((sigma M : ℚ))) * (((q' : ℚ)) + 1) :=
      mul_le_mul_of_nonneg_left hD1le (le_of_lt hsubpos)
    have hfin : ((2 * M - sigma M : ℕ) : ℚ) * (((D : ℚ)) + 1) ≤ ((2 * M : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega : sigma M ≤ 2 * M)]
      push_cast
      linarith [hmono, hC]
    exact_mod_cast hfin

/-- **Saturation corollary.**  If `M` itself satisfies `M < q'` and is admissible,
    then `2M ≤ σM + 1`. -/
lemma def_le_one (M q' : ℕ) (hM0 : 0 < M) (hMlt : M < q')
    (hadm : 2 - (sigma M : ℚ) / (M : ℚ) < 2 / (q' + 1)) :
    2 * M ≤ sigma M + 1 := by
  have hc := def_coupling M M q' hM0 hMlt hadm
  rcases Nat.lt_or_ge (2 * M - sigma M) 2 with hd | hd
  · omega
  · exfalso
    have h1 : 2 * (M + 1) ≤ (2 * M - sigma M) * (M + 1) :=
      Nat.mul_le_mul (hd : (2 : ℕ) ≤ 2 * M - sigma M) (le_refl (M + 1))
    linarith [h1, hc]

/-- **`{3,5}` support, cell (i): the `3`-exponent lives.**  For `D = 3^x·5^y` with
    `x, y ≥ 1`, `x < a`, `y ≤ b` inside the carrier `M = 3^a·5^b·7^c`, the one-step
    lift family `{3^{x+1}·5^j : j < y}` plus σ(D) certifies the star inequality:
    `8(σ(D) + F) = 21X − 9A − 5B + 1` and this exceeds the scaled target `16X − 192`
    by `G = 5X − 9A − 5B + 193 = 5(A−3)(B−5) + 16A + 10B + 118 ≥ 0`. -/
lemma star_357_class35_lift3 (x y a b c : ℕ) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hxa : x < a) (hyb : y ≤ b) :
    (2 * (3 ^ x * 5 ^ y) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ x * 5 ^ y + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hpp3 : ((3:ℕ) ^ (x + 1)) = ((3:ℕ)) * ((3:ℕ) ^ x) := by rw [Nat.pow_succ, mul_comm]
  have hpp5 : ((5:ℕ) ^ (y + 1)) = ((5:ℕ)) * ((5:ℕ) ^ y) := by rw [Nat.pow_succ, mul_comm]
  have hAt : ¬ ((3:ℕ) ∣ (5:ℕ) ^ y) := cop_not_dvd_pow (by decide) (by norm_num)
  have hDM : ((3:ℕ) ^ x) * ((5:ℕ) ^ y) ∣ 3 ^ a * 5 ^ b * 7 ^ c := by
    have h3a : (3:ℕ) ^ a = ((3:ℕ) ^ x) * ((3:ℕ) ^ (a - x)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel (show x ≤ a from hxa.le)]
    have h5b : (5:ℕ) ^ b = ((5:ℕ) ^ y) * ((5:ℕ) ^ (b - y)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hyb]
    exact ⟨((3:ℕ) ^ (a - x)) * ((5:ℕ) ^ (b - y)) * ((7:ℕ) ^ c), by rw [h3a, h5b]; ring⟩
  have hmem : ∀ j < y, ((3:ℕ) ^ (x + 1)) * ((5:ℕ) ^ j) ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      ((3:ℕ) ^ (x + 1)) * ((5:ℕ) ^ j) ≤ ((3:ℕ) ^ x) * ((5:ℕ) ^ y) ∧
      ¬ (((3:ℕ) ^ (x + 1)) * ((5:ℕ) ^ j) ∣ ((3:ℕ) ^ x) * ((5:ℕ) ^ y)) := by
    intro j hj
    have hxa1 : x + 1 ≤ a := by omega
    have hjb : j ≤ b := by omega
    refine ⟨⟨((3:ℕ) ^ (a - (x + 1))) * ((5:ℕ) ^ (b - j)) * ((7:ℕ) ^ c), ?_⟩, ?_, ?_⟩
    · have h3a2 : (3:ℕ) ^ a = ((3:ℕ) ^ (x + 1)) * ((3:ℕ) ^ (a - (x + 1))) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hxa1]
      have h5bj : (5:ℕ) ^ b = ((5:ℕ) ^ j) * ((5:ℕ) ^ (b - j)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hjb]
      rw [h3a2, h5bj]
      ring
    · have h35c : ((3:ℕ)) * ((5:ℕ) ^ j) ≤ ((5:ℕ)) * ((5:ℕ) ^ j) := by
        calc ((3:ℕ)) * ((5:ℕ) ^ j) = ((5:ℕ) ^ j) * ((3:ℕ)) := by ring
          _ ≤ ((5:ℕ) ^ j) * ((5:ℕ)) :=
            Nat.mul_le_mul_left _ (by norm_num : ((3:ℕ)) ≤ (5:ℕ))
          _ = ((5:ℕ)) * ((5:ℕ) ^ j) := by ring
      have hstep : ((3:ℕ) ^ x) * (((3:ℕ)) * ((5:ℕ) ^ j))
          ≤ ((3:ℕ) ^ x) * (((5:ℕ)) * ((5:ℕ) ^ j)) := Nat.mul_le_mul_left _ h35c
      have hP : ((5:ℕ)) * ((5:ℕ) ^ j) = ((5:ℕ) ^ (j + 1)) := by rw [Nat.mul_comm, Nat.pow_succ]
      have hmono : ((5:ℕ) ^ (j + 1)) ≤ ((5:ℕ) ^ y) :=
        Nat.pow_le_pow_right (by norm_num : 0 < (5:ℕ)) (by omega : j + 1 ≤ y)
      have hprod : ((3:ℕ) ^ (x + 1)) * ((5:ℕ) ^ j)
          = ((3:ℕ) ^ x) * (((3:ℕ)) * ((5:ℕ) ^ j)) := by
        rw [hpp3]
        ring
      calc ((3:ℕ) ^ (x + 1)) * ((5:ℕ) ^ j)
          = ((3:ℕ) ^ x) * (((3:ℕ)) * ((5:ℕ) ^ j)) := hprod
        _ ≤ ((3:ℕ) ^ x) * (((5:ℕ)) * ((5:ℕ) ^ j)) := hstep
        _ = ((3:ℕ) ^ x) * ((5:ℕ) ^ (j + 1)) := by rw [hP]
        _ ≤ ((3:ℕ) ^ x) * ((5:ℕ) ^ y) := Nat.mul_le_mul_left _ hmono
    · intro hcon
      have hd1 : ((3:ℕ) ^ (x + 1)) ∣ ((3:ℕ) ^ x) * ((5:ℕ) ^ y) :=
        Nat.dvd_trans ⟨(5:ℕ) ^ j, rfl⟩ hcon
      rcases hd1 with ⟨w, hw⟩
      have haux : ((3:ℕ) ^ x) * (((3:ℕ)) * w) = ((3:ℕ) ^ (x + 1)) * w := by
        rw [hpp3]
        ring
      have h2 : ((3:ℕ) ^ x) * (((3:ℕ)) * w) = ((3:ℕ) ^ x) * ((5:ℕ) ^ y) := by
        rw [haux, hw]
      have h3 : ((3:ℕ)) * w = ((5:ℕ) ^ y) :=
        Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_ne_zero (show ((3:ℕ) ^ x) ≠ 0 by positivity)) h2
      exact hAt ⟨w, h3.symm⟩
  set s2 : Finset ℕ :=
    Finset.image (fun j : ℕ => ((3:ℕ) ^ (x + 1)) * ((5:ℕ) ^ j)) (Finset.range y) with hfn2
  have hs2 : ∀ e ∈ s2, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ) ^ x) * ((5:ℕ) ^ y) ∧
      ¬ (e ∣ ((3:ℕ) ^ x) * ((5:ℕ) ^ y)) := by
    intro e he
    rw [hfn2, Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    exact hmem j (Finset.mem_range.mp hj)
  have hInj : Set.InjOn (fun j : ℕ => ((3:ℕ) ^ (x + 1)) * ((5:ℕ) ^ j))
      (↑(Finset.range y)) := by
    intro j hj k hk h3
    have h5eq : ((5:ℕ) ^ j) = ((5:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (show ((3:ℕ) ^ (x + 1)) ≠ 0 by positivity)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (5:ℕ)) h5eq
  have hsplit : sigma (((3:ℕ) ^ x) * ((5:ℕ) ^ y)) + s2.sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (((3:ℕ) ^ x) * ((5:ℕ) ^ y) + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    exact hs2 e he
  -- σ-product split and the two σ closed forms, in ℤ
  have hSDcop : ((3:ℕ) ^ x).Coprime ((5:ℕ) ^ y) := Nat.Coprime.pow x y (by decide)
  have hSDc : ↑((sigma (((3:ℕ) ^ x) * ((5:ℕ) ^ y)) : ℕ))
      = ↑((sigma ((3:ℕ) ^ x)) : ℕ) * ↑((sigma ((5:ℕ) ^ y)) : ℕ) := by
    exact_mod_cast sigma_mul_of_coprime hSDcop
  have hCs : ((sigma ((3:ℕ) ^ x) * sigma ((5:ℕ) ^ y) : ℕ) : ℤ)
      = ↑(sigma ((3:ℕ) ^ x)) * ↑(sigma ((5:ℕ) ^ y)) :=
    Nat.cast_mul (sigma ((3:ℕ) ^ x)) (sigma ((5:ℕ) ^ y))
  have hSz : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ x) : ℕ)) + 1 = ↑((3:ℕ) ^ (x + 1)) := by
    exact_mod_cast sigma_three_pow x
  have hS5 : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) + 1 = ↑((5:ℕ) ^ (y + 1)) := by
    exact_mod_cast sigma_five_pow y
  have hP3z : ↑((3:ℕ) ^ (x + 1)) = ((3:ℤ)) * ↑((3:ℕ) ^ x) := by exact_mod_cast hpp3
  have hP5z : ↑((5:ℕ) ^ (y + 1)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) := by exact_mod_cast hpp5
  have h2s : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ x) : ℕ)) = ((3:ℤ)) * ↑((3:ℕ) ^ x) - 1 := by
    linarith [hSz, hP3z]
  have h4s : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) - 1 := by
    linarith [hS5, hP5z]
  -- the lift family in ℤ: 8·F = 6X − 6A
  have hEN : ((4:ℕ)) * ∑ j ∈ Finset.range y, ((5:ℕ) ^ j) + 1 = (5:ℕ) ^ y := by
    rw [show (y:ℕ) = y - 1 + 1 from by omega]
    exact geom_sum_prime (p := (5:ℕ)) (by norm_num) (y - 1)
  have hEz : ((4:ℤ)) * (↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j))) + 1 = ↑((5:ℕ) ^ y) := by
    exact_mod_cast hEN
  have hE2 : ((4:ℤ)) * (↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j))) = ↑((5:ℕ) ^ y) - 1 := by
    linarith [hEz]
  have hFz : ↑(s2.sum id)
      = ↑((3:ℕ) ^ (x + 1)) * ↑(∑ j ∈ Finset.range y, ((5:ℕ) ^ j)) := by
    rw [hfn2, Finset.sum_image hInj]
    simp only [id_eq]
    exact_mod_cast (Finset.mul_sum _ _ _).symm
  have hF4 : ((4:ℤ)) * ↑(s2.sum id)
      = ↑((3:ℕ) ^ (x + 1)) * (↑((5:ℕ) ^ y) - 1) := by
    rw [hFz, ← hE2, Nat.cast_mul]
    ring
  -- composite atom X and the two big facts, in ℤ
  have hC35 : ((3 ^ x * 5 ^ y : ℕ) : ℤ) = ↑((3:ℕ) ^ x) * ↑((5:ℕ) ^ y) :=
    Nat.cast_mul ((3:ℕ) ^ x) ((5:ℕ) ^ y)
  have e1 : ((8:ℤ)) * ↑((sigma (((3:ℕ) ^ x) * ((5:ℕ) ^ y)) : ℕ))
      = ((15:ℤ)) * ↑(((3:ℕ) ^ x) * ((5:ℕ) ^ y))
        - ((3:ℤ)) * ↑((3:ℕ) ^ x) - ((5:ℤ)) * ↑((5:ℕ) ^ y) + 1 := by
    have hp : (((2:ℤ)) * ↑((sigma ((3:ℕ) ^ x)) : ℕ)) * (((4:ℤ)) * ↑((sigma ((5:ℕ) ^ y)) : ℕ))
        = ((8:ℤ)) * (↑((sigma ((3:ℕ) ^ x)) : ℕ) * ↑((sigma ((5:ℕ) ^ y)) : ℕ)) := by
      ring
    rw [hSDc, hCs, ← hp, h2s, h4s, hC35]
    ring
  have eF : ((8:ℤ)) * ↑(s2.sum id)
      = ((6:ℤ)) * ↑(((3:ℕ) ^ x) * ((5:ℕ) ^ y)) - ((6:ℤ)) * ↑((3:ℕ) ^ x) := by
    have hp2 : ((8:ℤ)) * ↑(s2.sum id) = ((2:ℤ)) * (((4:ℤ)) * ↑(s2.sum id)) := by
      ring
    rw [hp2, hF4, hP3z, hC35]
    ring
  -- band facts A ≥ 3, B ≥ 5 and the product slack 5(A−3)(B−5)
  have hA3 : ((3:ℤ)) ≤ ↑((3:ℕ) ^ x) := by
    have h3x : ((3:ℕ)) ≤ ((3:ℕ) ^ x) := by
      calc ((3:ℕ)) = ((3:ℕ) ^ 1) := (Nat.pow_one 3).symm
        _ ≤ ((3:ℕ) ^ x) := Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) (by omega : 1 ≤ x)
    exact_mod_cast h3x
  have hB5 : ((5:ℤ)) ≤ ↑((5:ℕ) ^ y) := by
    have h5y : ((5:ℕ)) ≤ ((5:ℕ) ^ y) := by
      calc ((5:ℕ)) = ((5:ℕ) ^ 1) := (Nat.pow_one 5).symm
        _ ≤ ((5:ℕ) ^ y) := Nat.pow_le_pow_right (by norm_num : 0 < (5:ℕ)) (by omega : 1 ≤ y)
    exact_mod_cast h5y
  have nA : ((0:ℤ)) ≤ ↑((3:ℕ) ^ x) - 3 := by linarith [hA3]
  have nB : ((0:ℤ)) ≤ ↑((5:ℕ) ^ y) - 5 := by linarith [hB5]
  have hPR : ((0:ℤ)) ≤ (↑((3:ℕ) ^ x) - 3) * (↑((5:ℕ) ^ y) - 5) := mul_nonneg nA nB
  have hPS : ((0:ℤ)) ≤ ((5:ℤ)) * ((3 ^ x * 5 ^ y : ℕ) : ℤ)
      - ((25:ℤ)) * ↑((3:ℕ) ^ x) - ((15:ℤ)) * ↑((5:ℕ) ^ y) + ((75:ℤ)) := by
    rw [hC35]
    have hID : ((5:ℤ)) * (↑((3:ℕ) ^ x) * ↑((5:ℕ) ^ y)) - ((25:ℤ)) * ↑((3:ℕ) ^ x)
        - ((15:ℤ)) * ↑((5:ℕ) ^ y) + ((75:ℤ))
        = ((5:ℤ)) * ((↑((3:ℕ) ^ x) - 3) * (↑((5:ℕ) ^ y) - 5)) := by
      ring
    linarith [hID, hPR]
  calc ((2:ℤ)) * ↑(((3:ℕ) ^ x) * ((5:ℕ) ^ y)) - 24
      ≤ ((sigma (((3:ℕ) ^ x) * ((5:ℕ) ^ y)) : ℕ) + (s2.sum id : ℕ) : ℤ) := by
        linarith [e1, eF, hPS, nA, nB]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ x * 5 ^ y + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

/-- **`{3,5}` support, cell (ii): `x = a`, `y < b`, `a ≥ 2`.**  For `D = 3^a·5^y` inside
    the carrier `M = 3^a·5^b·7^c`, the five-lift family `{3^i·5^{y+1} : i < a − 1}` plus
    σ(D) certifies the star inequality: `8σ(D) = 15X − 3A − 5B + 1`, `6F = 5X − 15B`,
    hence `48(σ(D) + F) − 48(2D − 24) = 34X − 18A − 150B + 1158 =
    34(A−9)(B−5) + 152A + 156B − 372 ≥ 0` (`A ≥ 9`, `B ≥ 5`). -/
lemma star_357_class35_lift5 (y a b c : ℕ) (hy1 : 1 ≤ y) (ha2 : 2 ≤ a) (hyb : y < b) :
    (2 * (3 ^ a * 5 ^ y) : ℤ) - 24 ≤
      ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ a * 5 ^ y + 1) : ℕ) : ℤ) := by
  have hMpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c := by positivity
  have hpp5 : ((5:ℕ) ^ (y + 1)) = ((5:ℕ)) * ((5:ℕ) ^ y) := by rw [Nat.pow_succ, mul_comm]
  have hPP3 : ((3:ℕ) ^ a) = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by
    have hshift : ((3:ℕ) ^ a) = ((3:ℕ) ^ (1 + (a - 1))) := by
      rw [show (1:ℕ) + (a - 1) = a from by omega]
    have hadd : ((3:ℕ) ^ (1 + (a - 1))) = ((3:ℕ) ^ 1) * ((3:ℕ) ^ (a - 1)) :=
      Nat.pow_add (3:ℕ) 1 (a - 1)
    calc ((3:ℕ) ^ a) = ((3:ℕ) ^ 1) * ((3:ℕ) ^ (a - 1)) := by rw [hshift, hadd]
      _ = ((3:ℕ)) * ((3:ℕ) ^ (a - 1)) := by rw [Nat.pow_one]
  have hAt5 : ¬ ((5:ℕ) ∣ (3:ℕ) ^ a) := cop_not_dvd_pow (by decide) (by norm_num)
  have hDM : ((3:ℕ) ^ a) * ((5:ℕ) ^ y) ∣ 3 ^ a * 5 ^ b * 7 ^ c := by
    have h5b : (5:ℕ) ^ b = ((5:ℕ) ^ y) * ((5:ℕ) ^ (b - y)) := by
      rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hyb.le]
    exact ⟨((5:ℕ) ^ (b - y)) * ((7:ℕ) ^ c), by rw [h5b]; ring⟩
  have hmem : ∀ i < a - 1, ((3:ℕ) ^ i) * ((5:ℕ) ^ (y + 1)) ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      ((3:ℕ) ^ i) * ((5:ℕ) ^ (y + 1)) ≤ ((3:ℕ) ^ a) * ((5:ℕ) ^ y) ∧
      ¬ (((3:ℕ) ^ i) * ((5:ℕ) ^ (y + 1)) ∣ ((3:ℕ) ^ a) * ((5:ℕ) ^ y)) := by
    intro i hi
    have hia : i ≤ a := by omega
    have hy1b : y + 1 ≤ b := by omega
    refine ⟨⟨((3:ℕ) ^ (a - i)) * ((5:ℕ) ^ (b - (y + 1))) * ((7:ℕ) ^ c), ?_⟩, ?_, ?_⟩
    · have h3ai : (3:ℕ) ^ a = ((3:ℕ) ^ i) * ((3:ℕ) ^ (a - i)) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hia]
      have h5by : (5:ℕ) ^ b = ((5:ℕ) ^ (y + 1)) * ((5:ℕ) ^ (b - (y + 1))) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel hy1b]
      rw [h3ai, h5by]
      ring
    · have h35i : ((3:ℕ) ^ i) * ((5:ℕ)) ≤ ((3:ℕ) ^ a) := by
        have hi2 : i ≤ a - 2 := by omega
        calc ((3:ℕ) ^ i) * ((5:ℕ)) ≤ ((3:ℕ) ^ (a - 2)) * ((5:ℕ)) :=
            Nat.mul_le_mul_right (5:ℕ)
              (Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) hi2)
          _ ≤ ((3:ℕ) ^ (a - 2)) * ((9:ℕ)) :=
            Nat.mul_le_mul_left ((3:ℕ) ^ (a - 2)) (by norm_num : (5:ℕ) ≤ (9:ℕ))
          _ = ((3:ℕ) ^ a) := by
            rw [show ((9:ℕ)) = ((3:ℕ) ^ 2) from by norm_num, ← Nat.pow_add,
              Nat.sub_add_cancel (by omega : 2 ≤ a)]
      calc ((3:ℕ) ^ i) * ((5:ℕ) ^ (y + 1))
          = ((5:ℕ) ^ y) * (((3:ℕ) ^ i) * ((5:ℕ))) := by rw [Nat.pow_succ]; ring
        _ ≤ ((5:ℕ) ^ y) * ((3:ℕ) ^ a) := Nat.mul_le_mul_left ((5:ℕ) ^ y) h35i
        _ = ((3:ℕ) ^ a) * ((5:ℕ) ^ y) := by ring
    · intro hcon
      have hd5 : ((5:ℕ) ^ (y + 1)) ∣ ((3:ℕ) ^ a) * ((5:ℕ) ^ y) :=
        Nat.dvd_trans ⟨((3:ℕ) ^ i), Nat.mul_comm _ _⟩ hcon
      rw [Nat.pow_succ, Nat.mul_comm ((3:ℕ) ^ a)] at hd5
      obtain ⟨t, ht⟩ := hd5
      have heq : (3:ℕ) ^ a = (5:ℕ) * t :=
        Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_ne_zero (show ((5:ℕ) ^ y) ≠ 0 by positivity))
          (ht.trans (Nat.mul_assoc _ _ _))
      exact hAt5 ⟨t, heq⟩
  set s5 : Finset ℕ :=
    Finset.image (fun i : ℕ => ((3:ℕ) ^ i) * ((5:ℕ) ^ (y + 1))) (Finset.range (a - 1)) with hfn5
  have hs5 : ∀ e ∈ s5, e ∣ 3 ^ a * 5 ^ b * 7 ^ c ∧
      e ≤ ((3:ℕ) ^ a) * ((5:ℕ) ^ y) ∧
      ¬ (e ∣ ((3:ℕ) ^ a) * ((5:ℕ) ^ y)) := by
    intro e he
    rw [hfn5, Finset.mem_image] at he
    rcases he with ⟨i, hi, rfl⟩
    exact hmem i (Finset.mem_range.mp hi)
  have hInj : Set.InjOn (fun i : ℕ => ((3:ℕ) ^ i) * ((5:ℕ) ^ (y + 1)))
      (↑(Finset.range (a - 1))) := by
    intro i hi k hk h3
    have h5eq : ((3:ℕ) ^ i) = ((3:ℕ) ^ k) :=
      Nat.eq_of_mul_eq_mul_right
        (Nat.pos_of_ne_zero (show ((5:ℕ) ^ (y + 1)) ≠ 0 by positivity)) h3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (3:ℕ)) h5eq
  have hsplit : sigma (((3:ℕ) ^ a) * ((5:ℕ) ^ y)) + s5.sum id ≤
      Psi (3 ^ a * 5 ^ b * 7 ^ c) (((3:ℕ) ^ a) * ((5:ℕ) ^ y) + 1) := by
    apply psi_ge_split hMpos hDM
    intro e he
    exact hs5 e he
  -- σ-product split and the two σ closed forms, in ℤ
  have hSDcop : ((3:ℕ) ^ a).Coprime ((5:ℕ) ^ y) := Nat.Coprime.pow a y (by decide)
  have hSDc : ↑((sigma (((3:ℕ) ^ a) * ((5:ℕ) ^ y)) : ℕ))
      = ↑((sigma ((3:ℕ) ^ a)) : ℕ) * ↑((sigma ((5:ℕ) ^ y)) : ℕ) := by
    exact_mod_cast sigma_mul_of_coprime hSDcop
  have hCs : ((sigma ((3:ℕ) ^ a) * sigma ((5:ℕ) ^ y) : ℕ) : ℤ)
      = ↑(sigma ((3:ℕ) ^ a)) * ↑(sigma ((5:ℕ) ^ y)) :=
    Nat.cast_mul (sigma ((3:ℕ) ^ a)) (sigma ((5:ℕ) ^ y))
  have hSz : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ a) : ℕ)) + 1 = ↑((3:ℕ) ^ (a + 1)) := by
    exact_mod_cast sigma_three_pow a
  have hS5 : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) + 1 = ↑((5:ℕ) ^ (y + 1)) := by
    exact_mod_cast sigma_five_pow y
  have hpp3 : ((3:ℕ) ^ (a + 1)) = ((3:ℕ)) * ((3:ℕ) ^ a) := by rw [Nat.pow_succ, mul_comm]
  have hP3z : ↑((3:ℕ) ^ (a + 1)) = ((3:ℤ)) * ↑((3:ℕ) ^ a) := by exact_mod_cast hpp3
  have hP5z : ↑((5:ℕ) ^ (y + 1)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) := by exact_mod_cast hpp5
  have h2s : ((2:ℤ)) * (↑(sigma ((3:ℕ) ^ a) : ℕ)) = ((3:ℤ)) * ↑((3:ℕ) ^ a) - 1 := by
    linarith [hSz, hP3z]
  have h4s : ((4:ℤ)) * (↑(sigma ((5:ℕ) ^ y) : ℕ)) = ((5:ℤ)) * ↑((5:ℕ) ^ y) - 1 := by
    linarith [hS5, hP5z]
  -- composite atom X and its split form
  have hC35 : ((3 ^ a * 5 ^ y : ℕ) : ℤ) = ↑((3:ℕ) ^ a) * ↑((5:ℕ) ^ y) :=
    Nat.cast_mul ((3:ℕ) ^ a) ((5:ℕ) ^ y)
  -- the lift family in ℤ: 6F = 5X − 15B
  have hGN : ((2:ℕ)) * ∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i) + 1 = (3:ℕ) ^ (a - 1) := by
    rw [show (a - 1) = (a - 2) + 1 from by omega]
    exact geom_sum_prime (p := (3:ℕ)) (by norm_num) (a - 2)
  have hGNz : ((2:ℤ)) * (↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i))) + 1
      = ↑((3:ℕ) ^ (a - 1)) := by
    exact_mod_cast hGN
  have hG2z : ((2:ℤ)) * (↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)))
      = ↑((3:ℕ) ^ (a - 1)) - 1 := by
    linarith [hGNz]
  have hSz2 : ↑(s5.sum id)
      = ↑((5:ℕ) ^ (y + 1)) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)) := by
    rw [hfn5, Finset.sum_image hInj]
    simp only [id_eq]
    rw [← Finset.sum_mul, Nat.mul_comm]
  have e2S : ((2:ℤ)) * ↑(s5.sum id)
      = ↑((5:ℕ) ^ (y + 1)) * (↑((3:ℕ) ^ (a - 1)) - 1) := by
    rw [hSz2, Nat.cast_mul]
    have hf : ((2:ℤ)) * (↑((5:ℕ) ^ (y + 1)) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i)))
        = ↑((5:ℕ) ^ (y + 1)) *
          ((2:ℤ) * ↑(∑ i ∈ Finset.range (a - 1), ((3:ℕ) ^ i))) := by ring
    rw [hf, hG2z]
  have eS : ((6:ℤ)) * ↑(s5.sum id)
      = ((5:ℤ)) * ((3 ^ a * 5 ^ y : ℕ) : ℤ) - ((15:ℤ)) * ↑((5:ℕ) ^ y) := by
    have h6 : ((6:ℤ)) * ↑(s5.sum id) = ((3:ℤ)) * (((2:ℤ)) * ↑(s5.sum id)) := by ring
    rw [h6, e2S, hP5z]
    have hPa : ↑((3:ℕ) ^ a) = ((3:ℤ)) * ↑((3:ℕ) ^ (a - 1)) := by exact_mod_cast hPP3
    rw [hC35, hPa]
    ring
  -- σ side: 8σD = 15X − 3A − 5B + 1
  have e1 : ((8:ℤ)) * ↑((sigma (((3:ℕ) ^ a) * ((5:ℕ) ^ y)) : ℕ))
      = ((15:ℤ)) * ((3 ^ a * 5 ^ y : ℕ) : ℤ)
        - ((3:ℤ)) * ↑((3:ℕ) ^ a) - ((5:ℤ)) * ↑((5:ℕ) ^ y) + 1 := by
    have hp : (((2:ℤ)) * ↑((sigma ((3:ℕ) ^ a)) : ℕ)) * (((4:ℤ)) * ↑((sigma ((5:ℕ) ^ y)) : ℕ))
        = ((8:ℤ)) * (↑((sigma ((3:ℕ) ^ a)) : ℕ) * ↑((sigma ((5:ℕ) ^ y)) : ℕ)) := by
      ring
    rw [hSDc, hCs, ← hp, h2s, h4s, hC35]
    ring
  -- band facts A ≥ 9, B ≥ 5 and the product slack 34(A−9)(B−5)
  have hA9 : ((9:ℤ)) ≤ ↑((3:ℕ) ^ a) := by
    have h9a : ((9:ℕ)) ≤ ((3:ℕ) ^ a) := by
      calc ((9:ℕ)) = ((3:ℕ) ^ 2) := by norm_num
        _ ≤ ((3:ℕ) ^ a) := Nat.pow_le_pow_right (by norm_num : 0 < (3:ℕ)) ha2
    exact_mod_cast h9a
  have hB5 : ((5:ℤ)) ≤ ↑((5:ℕ) ^ y) := by
    have h5y : ((5:ℕ)) ≤ ((5:ℕ) ^ y) := by
      calc ((5:ℕ)) = ((5:ℕ) ^ 1) := (Nat.pow_one 5).symm
        _ ≤ ((5:ℕ) ^ y) := Nat.pow_le_pow_right (by norm_num : 0 < (5:ℕ)) (by omega : 1 ≤ y)
    exact_mod_cast h5y
  have nA : ((0:ℤ)) ≤ ↑((3:ℕ) ^ a) - 9 := by linarith [hA9]
  have nB : ((0:ℤ)) ≤ ↑((5:ℕ) ^ y) - 5 := by linarith [hB5]
  have hPR : ((0:ℤ)) ≤ (↑((3:ℕ) ^ a) - 9) * (↑((5:ℕ) ^ y) - 5) := mul_nonneg nA nB
  have hPS : ((0:ℤ)) ≤ ((34:ℤ)) * ((3 ^ a * 5 ^ y : ℕ) : ℤ)
      - ((18:ℤ)) * ↑((3:ℕ) ^ a) - ((150:ℤ)) * ↑((5:ℕ) ^ y) + ((1158:ℤ)) := by
    rw [hC35]
    have hID : ((34:ℤ)) * (↑((3:ℕ) ^ a) * ↑((5:ℕ) ^ y)) - ((18:ℤ)) * ↑((3:ℕ) ^ a)
        - ((150:ℤ)) * ↑((5:ℕ) ^ y) + ((1158:ℤ))
        = ((34:ℤ)) * ((↑((3:ℕ) ^ a) - 9) * (↑((5:ℕ) ^ y) - 5))
          + ((152:ℤ)) * ↑((3:ℕ) ^ a) + ((156:ℤ)) * ↑((5:ℕ) ^ y) - ((372:ℤ)) := by
      ring
    linarith [hID, hPR, hA9]
  calc ((2:ℤ)) * ↑(((3:ℕ) ^ a) * ((5:ℕ) ^ y)) - 24
      ≤ ((sigma (((3:ℕ) ^ a) * ((5:ℕ) ^ y)) : ℕ) + (s5.sum id : ℕ) : ℤ) := by
        linarith [e1, eS, hPS]
    _ ≤ ((Psi (3 ^ a * 5 ^ b * 7 ^ c) (3 ^ a * 5 ^ y + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsplit

/-- **`D = M` corner of the `{3,5,7}` D-side.**  If the carrier itself satisfies the
    window hypotheses (`M < q'`, admissible), then `2M ≤ σM + 1`, hence
    `σM ≥ 2M − 24`, and every divisor of `M` below `M+1` gives the (★) statement at
    `D = M` via `psi_ge_sigma_dvd`. -/
lemma star_M_corner (M q' : ℕ) (hM0 : 0 < M) (hMlt : M < q')
    (hadm : 2 - (sigma M : ℚ) / ((M : ℚ)) < 2 / (q' + 1)) :
    (2 * M : ℤ) - 24 ≤ ((Psi M (M + 1) : ℕ) : ℤ) := by
  have hle : 2 * M ≤ sigma M + 1 := def_le_one M q' hM0 hMlt hadm
  have hleZ : (((2 * M : ℕ) : ℤ)) ≤ (((sigma M : ℕ) : ℤ) + 1) := by
    exact_mod_cast hle
  have hsig : sigma M ≤ Psi M (M + 1) := psi_ge_sigma_dvd hM0 (Nat.dvd_refl M)
  calc ((2:ℤ)) * ((M : ℕ) : ℤ) - 24 ≤ (((sigma M : ℕ) : ℤ)) := by
        linarith [hleZ]
    _ ≤ ((Psi M (M + 1) : ℕ) : ℤ) := by
        exact_mod_cast hsig

end Erdos470
