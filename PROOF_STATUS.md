# Status of the proof of Erdős #470 (no odd weird number)

> **Correction banner (2026-12-27, audit):** this file's early sections predate the Lean
> capstone program and contain superseded/incorrect statements that remain below for the
> record. In particular: module/sorry counts in old sections are stale (current: 80+ modules,
> build 8779 jobs; the 10 sorries are `Main` 3 + `Lemma42` 6 + `Regime2` 1); the margin proof
> in §1.2a is **false as stated** (superseded by Margin1/Rmid71 developments); the bold
> `(R)`/`(★)`/Prop A statements in early sections are **superseded** by the corrected forms in
> `todo.md` (C1–C6) and Lean; §3A′ "Corrected Lemma 4.2" is **missing the RE guards**
> (`3≤m`, `2m−1` prime, `3∣M`, even deficiency — see `Lemma42.lean` `lemma42_re`).
> Current status: conditional capstone compiled, H1+H10 closed, H2 modulo 5 Props, rest
> named residuals — see `todo.md` timestamped block (2026-12-27) for the live ledger.

Goal: every odd abundant `N` is pseudoperfect. Working notes — tracks what is *proved*, what is
*verified*, what is *open*.

## 0. Reduction (from `05 §4`, `13 §1`)

> **Main Lemma.** `M` odd deficient, `q` prime, `q ∤ M`, `2q/(q+1) < I(M) < 2` ⟹ `Mq` pseudoperfect.

and Lemma 4.1 (Reduction): Main Lemma ⟹ no odd weird number. So the Main Lemma is the theorem.

Notation: `I(A) = σ(A)/A`, `d(A) = 2A − σ(A)` (deficiency, `> 0` for deficient `A`),
`cap(A) = σ(A) − A` (= sum of the proper divisors of `A`),
`Σ(A)` = subset sums of the **proper** divisors of `A`,
`Ψ_A(y) = Σ_{e | A, e < y} e`, `h_A(y) = y − Ψ_A(y)`.
`q > p_max(M)` (q is the largest prime factor of `N = Mq`), so `gcd(M,q) = 1` and the divisors
of `N` are exactly `{e : e | M} ∪ {qe : e | M}`.

```
(0.1)  I(M) > 2q/(q+1)  ⟺  d(M)(q+1) < 2M  ⟺  d·q ≤ 2M − 1 − d          (d = d(M), integers)
(0.2)  N pseudoperfect ⟺ E ∈ Σ(N),  E = E(N) = σ(N) − 2N
(0.3)  Theorem 1 of `13`:  E ≥ K(N) ⟹ E ∈ Σ(N), where K(N) = min{K : [K, cap(N)−K] ⊆ Σ(N)}
```

## 1. PROVED

### 1.1 The divisor-sum core of the coverage lemma — PROVED (and Lean-checked)

> **Lemma 1 (gap function).** `Ψ_A(y) := Σ_{e | A, e < y} e`, `h_A(y) := y − Ψ_A(y)`.
> For `x | A`, `x < A`:  **`h_A(x) ≤ 2x − σ(x) = d(x)`.**
>
> *Proof.* Every divisor of `x` divides `A`, and every divisor of `x` except `x` itself is
> `< x`; hence `Ψ_A(x) ≥ Σ_{e | x, e < x} e = σ(x) − x`. ∎

> **Lemma 2 (index monotone on divisors).** `x | A ⟹ I(x) ≤ I(A)`, and equivalently
> `d(x)/x ≥ d(A)/A`.
>
> *Proof.* The numbers `(A/x)·e` (`e | x`) are **distinct** divisors of `A` (because
> `e | x | A` and `e ↦ (A/x)·e` is injective), so
> `σ(x)·(A/x) = Σ_{e|x} (A/x)e ≤ σ(A)`; dividing by `A` gives `I(x) ≤ I(A)`. ∎
>
> **The direction matters:** `I(x) ≥ I(A)` is *false* (`I(105) = 1.8286 < I(315) = 1.9810`),
> because the divisors of `x` form a **subset**, so their reciprocals sum to *less*.

> **Lemma 3 (exact pairing identity).** For every `x ≥ 1` (in particular for every divisor
> `x | A`) and `d = d(A)`:
> ```
> h_A(x) = d + A·( 2x/A − 2 + Σ_{f | A, f < A/x} 1/f ).
> ```
> *Proof.* The divisors of `A` above `x` are `{A/f : f | A, f < A/x}`, whose sum is
> `A·Σ_{f|A, f<A/x} 1/f`; so `σ(A) = Ψ_A(x) + x + A·Σ`, and `σ(A) = 2A − d`. ∎

> **Lemma 4 (excess identity + complement trick).** With `d = d(M)` and `N = Mq`
> (`q` prime, `q ∤ M`):
> ```
> E(N) = σ(N) − 2N = 2M − d(q+1) = M + (cap M − d·q),
> E(N) ≥ M  ⟺  d·q ≤ cap M .
> ```
> Hence: if `d·q ≤ cap M` **and** `cap M − d·q` is a sum of distinct proper divisors of `M`,
> then `E(N)` is a sum of distinct proper divisors of `N`, so `N` is pseudoperfect.
> ∎ (the last step is immediate: add the divisor `M` of `N`).

Lean: `Erdos470/Fringe.lean` — `lemma_W1`, `I_divisor_le`/`sigma_mul_div_le`, `lemma_W2`,
`excess_decomp`, `excess_ge_M_iff`, `excess_repr_of_complement`; **0 `sorry`**.

### 1.1b Regime I base case `ω(M) = 1` — **PROVED** (Lean, 0 `sorry`)

**Theorem A.** A pure prime power `M = p^a`, `p ≥ 3` prime, is never deficient-and-admissible.
Proof: `I(M) ≤ p/(p−1) ≤ 3/2`, while admissibility (`q ≥ p+2`) gives
`I(M) > 2 − 2/(q+1) ≥ 3/2`; contradiction.

Lean: `Erdos470/Regime1Base.lean` — `sigma_prime_pow_mul`, `sigma_prime_pow_div_le`,
`p_div_p_sub_one_le`, `pure_power_not_admissible` (all 0 `sorry`).  Paper:
`research/PROOF_NOTES/01_pure_power_exclusion.md`.

**Theorem B (`ω(M) = 2`) — PROVED (Lean, 0 `sorry`).**  If `M = p^a q^b` (`3 ≤ p < q` primes)
is admissible with a prime `q' > q`, then `(p,q) = (3,5)`.  Proof:
`I(M) = (σ(p^a)/p^a)(σ(q^b)/q^b) ≤ (p/(p−1))(q/(q−1)) ≤ (3/2)(7/6) = 7/4`, while admissibility
gives `I(M) > 2 − 2/(q'+1) ≥ 2 − 2/10 = 9/5 > 7/4`.  Hence **every `ω=2` shape except
`M = 3^a·5^b` is excluded.**  Lean: `two_prime_shape`, `q_div_q_sub_one_le`.  Paper:
`research/PROOF_NOTES/02_omega2_shape_analysis.md`.

**Theorem C (`ω(M) = 2`, `(★)` check) — PROVED (Lean, 0 `sorry`).**  For admissible
`M = 3^a·5^b` (prime `q > 5`, `2q/(q+1) < I(M)`) and every divisor `D | M` with `D < q`, the
24-grace target `Ψ'_M(D) ≥ 2D − 24` holds.  Proof: `I(M) ≤ 15/8` gives `q < 15`, so `q ≤ 13`
and `D ≤ 12`; and for `D ≤ 12`, `Ψ'_M(D) ≥ 1 ≥ 0 ≥ 2D − 24`.  Lean:
`three_five_I_le`, `three_five_q_le`, `star_small`, `three_five_star`.
Hence **the whole `ω(M) = 2` branch of Regime I is closed** (all other shapes excluded by
Theorem B; `3^a·5^b` verified by Theorem C; the `E(N) ≤ 23` members are Gap 4).

**Theorem D (`ω(M) = 3`) — PARTIAL (Lean, 0 `sorry`).**
* *Forcing* `p_min = 3`: `M = p^a q^b r^c` with `5 ≤ p < q < r` is not admissible
  (`three_prime_pmin`), since `I(M) ≤ (5/4)(7/6)(11/10) = 77/48 < 13/7 ≤ 2q'/(q'+1) < I(M)`.
* *`(★)` divisor lemmas*: `star_3` (`3 | M`, `D ≤ 14`), `star_3_5` (`3,5 | M`, `D | M`,
  `D ≤ 31`), `star_3_7` (`3,7 | M`, `D ≤ 17`), with corollaries `omega3_star_5`,
  `omega3_star_7`; the helper `Psi_ge_sum`, `fifteen_dvd`, `ratio_le`, `adm_iff`.
* *Forcing* the second prime: `M = 3^a q^b r^c` with `11 ≤ q < r` is not admissible
  (`three_prime_second`): `I(M) ≤ (3/2)(11/10)(13/12) = 143/80 < 17/9 ≤ 2q'/(q'+1) < I(M)`.
  So the prime set is `{3,5,r}` or `{3,7,r}`.
* *`r`-bounds*: `three_five_r_le_29` (`{3,5,r}`, `r ≥ 31` inadmissible, since
  `31/16 < 37/19`) and `three_seven_r_le_13` (`{3,7,r}`, `r ≥ 17` inadmissible, since
  `119/64 < 19/10`).  Hence `q' ≤ 17` in the `{3,7,r}` case.
* *Correction (2025-10).*  The earlier derived claim "`{3,5,r}`, `r ≤ 29` ⟹ `q' ≤ 31`" is
  **false** (here `I = σ(M)/M`).  Counterexample `M = 315 = 3²·5·7`: `I(315) = 208/105 ≈ 1.98095`,
  and at the prime `q' = 103` one has `2 − I(315) = 2/105 < 2/104 = 2/(q'+1)`, i.e. `M = 315`
  satisfies the admissibility hypothesis at `q' = 103` while `q' > 31`.  The erroneous step was
  `r/(r−1) ≤ 29/28`: `p/(p−1)` is *decreasing* in `p`, so for `7 ≤ r ≤ 29` the uniform bound is
  `r/(r−1) ≤ 7/6`, whose product `(3/2)(5/4)(7/6) = 35/16 > 2` bounds nothing.  The existing
  Lean lemmas `star_3_5` (hypothesis `D ≤ 31`), `omega3_star_5` are not affected — they take
  `q' ≤ 31`/`D ≤ 31` as *hypotheses*; it is the derivation for `{3,5,r}` that fails.
* *Corrected `{3,5,r}` analysis (per-shape, `Omega3.lean`, Lean-checked 0 `sorry`):*
  * `{3,5,r}`, `r ≥ 17` (`q254_of_three_five17`): uniform
    `I ≤ (3/2)(5/4)(17/16) = 255/128 < 2` ⟹ `q' ≤ 254`;
  * `{3,5,r}`, `r ≥ 17` (`v3_ge2_of_three_five17`): the profile `a = 1` is inadmissible
    (`I ≤ (σ3/3)(5/4)(17/16) = (4/3)(5/4)(17/16) = 85/48 < 19/10 ≤ 2 − 2/(q'+1)` for
    `q' ≥ 19`), so admissibility forces `a ≥ 2`, i.e. `9 ∣ M`.
  * `{3,5,r}`, `r ≥ 17`, profile `a = 2` — **closed** (`q23_of_three_five17_a2`,
    `star_three_five17_a2`): `I ≤ (σ9/9)(5/4)(17/16) = (13/9)(5/4)(17/16) = 1105/576`
    and the window give `47q' < 1105`, i.e. `q' ≤ 23`; hence `D < q' ⟹ D ≤ 22` and
    `star_3_5` (valid to `D ≤ 31`) yields `(★)` for every divisor `D ∣ M, D < q'`.
  * `{3,5,r}`, `r ≥ 17`, profile `a = 3` — **closed** (`q60_of_three_five17_a3`,
    `star_three_five17_a3`): `σ(27)/27 = 40/27` *exactly* (the value, not the
    `a → ∞` supremum), so `I ≤ (40/27)(5/4)(17/16) = 425/216` and the window give
    `7q' < 425`, i.e. `q' ≤ 60`, so `D ≤ 59` and `star_3_5_27` (guaranteed
    `{1,3,5,9,15,27,45}` + `D`, valid to `D ≤ 59`) yields `(★)`.
  * `{3,5,r}`, `r ≥ 17`, profile `a ≥ 4` — **closed** (`q254_of_three_five17`,
    `star_three_five17_ge4`, `star_3_5_81_135`): the crude bound `I ≤ 255/128` gives
    `q' ≤ 254`, so `D ≤ 253`; since `a ≥ 4 ∧ b ≥ 1` force `81, 135 ∣ M`, the grace
    lemma `star_3_5_81_135` — guaranteed divisors `{1,3,5,9,15,27,45,81,135}` plus
    `D` itself, bands `(≤14)`, `(15–28)`, `(29–45)`, `(46–81)`, `(82–135)`, `(136–345)`
    with thresholds `33 / 60+D / 105+D / 186+D / 321+D`, valid for `D ≤ 345` — yields
    `(★)`.
  * Assembly: `three_five17_star` — `(★)` for every divisor `D ∣ M`, `D < q'`, for
    the whole shape `{3,5,r}`, `r ≥ 17`, every `a ≥ 1`, `b, c ≥ 0`.  **This shape is
    closed end-to-end.**
  * `{3,7,13}` (`q17_of_three_seven13`): uniform `I ≤ (3/2)(7/6)(13/12) = 91/48` ⟹
    `5q' < 91` ⟹ `q' ≤ 18` ⟹ `q' ≤ 17`; with `omega3_star_7` this closes the
    `(★)` check for this shape.
  * `{3,7,11}` (`q23_of_three_seven11`, `v3_ge2_of_three_seven11`, `star_3_7_11`):
    uniform `I ≤ 77/40` ⟹ `3q' < 77` ⟹ `q' ≤ 23`; profile `a = 1` inadmissible
    (`I ≤ (4/3)(7/6)(11/10) = 77/45 < 13/7` for `q' ≥ 13`), so `9 ∣ M` is forced; and
    `star_3_7_11` gives `(★)` for every `D ≤ 22` for any `M` with `9,7,11 ∣ M`
    (regional sets `{1,3,7,9,11}` / `{1,3,7,9,11,21}`).  Together these close the
    `(★)` check for the `{3,7,11}` shape (given `9 ∣ M`).
  * `{3,5,r}`, `r ≥ 17` state: **closed entirely** — `a = 1` inadmissible
    (`v3_ge2_of_three_five17`), `a = 2` (`q' ≤ 23` + `star_3_5`), `a = 3`
    (`σ(27)/27 = 40/27` exact gives `q' ≤ 60` + `star_3_5_27`), `a ≥ 4`
    (`q' ≤ 254` + `star_3_5_81_135`, valid to `D ≤ 345`; `81, 135 ∣ M` for
    `a ≥ 4`); assembled as `three_five17_star`.  `{3,5,7}` σ-route **started** (no
    new hypotheses): `seven_decompose` (every `D ∣ 3^a·5^b·7^c` is `3^x·5^y·7^z`,
    `x ≤ a, y ≤ b, z ≤ c`), exact σ closed forms
    (`2·σ(3^x)+1 = 3^{x+1}` etc.), `sigma_split_357`, the bridge `psi_ge_sigma_dvd`
    (`Ψ'_M(D+1) ≥ σ(D)` for `D ∣ M`), the split bridge `psi_ge_split`
    (`Ψ'_M(D+1) ≥ σ(D) + Σ(family)` for families of `M`-divisors `≤ D` avoiding the
    divisors of `D`), the trivial band `star_small_357` (`D ≤ 25 ⟹ (★)`), and the
    window coupling `def_coupling`/`def_le_one`
    (`(2M−σM)(D+1) ≤ 2M`; at `D = M`: `2M ≤ σM+1`).  **Lift-family bands/landmarks landed**:

    * `star_357_pure3` — support-`{3}` shape `D = 3^{t+2}` (`t+2 ≤ a`): the lifted
      5-family `5·3^j`, `j ≤ t`, gives `σ(D) + Σ = 21·3^t − 3 ≥ 2D − 24`; no `q'`-cap.
    * `star_357_pure5` — support-`{5}` shape `D = 5^y` (`y ≥ 1`, `y ≤ b`): the lifted
      3-family `3·5^j`, `j < y`, gives `σ(5^y) + Σ = 2·5^y − 1 ≥ 2·5^y − 24`
      **unconditionally** (no band; uses the new generic helpers `pow_split_le`,
      `cop_not_dvd_pow`, i.e. `p.coprime m → ¬ p ∣ m^k`).
    * `star_357_pure7` — support-`{7}` shape `D = 7^z` (`z ≥ 2`, `z ≤ c`): the two
      lifted families `{3·7^j}`, `{5·7^j}` (`j < z`, disjointness via
      `three_seven_ne_five_seven`) give `σ(7^z) + Σ = (15·7^z − 9)/6 ≥ 2·7^z − 24
      ⟺ 7^z ≥ 45`, exactly the band `z ≥ 2` (`z = 1 ⟹ D = 7 ≤ 25`, in
      `star_small_357`).
    * `star_357_class35_lift3` — support-`{3,5}` **cell (i)** (`D = 3^x·5^y`,
      `x, y ≥ 1`, `x < a`, `y ≤ b`): the lifted 3-family `{3^{x+1}·5^j}` (`j < y`,
      non-divisibility of `D` via `¬3 ∣ 5^y`) gives in ℤ
      `8·(σD + Σ) = 21X − 9A − 5B + 1` (`X = 3^x·5^y`, `A = 3^x`, `B = 5^y`); the
      target `2D − 24` follows from the slack `G = 5X − 9A − 5B + 193 =
      (5X − 25A − 15B + 75) + 16A + 10B + 118 ≥ 0`, where `5X − 25A − 15B + 75 =
      5(A−3)(B−5) ≥ 0` is the product slack and `16A + 10B + 118 ≥ 0` comes from
      the bands `A ≥ 3`, `B ≥ 5`.  No `q'`-cap.  (Ledger correction: an earlier
      recorded certificate `G + … = 10X + 66` was directionally invalid — it
      bounds `G` from above; the identity displayed here is the machine-checked one.)
     * `star_357_class35_lift5` — support-`{3,5}` **cell (ii) at `a ≥ 2`** (`D = 3^a·5^y`,
       `y ≥ 1`, `y < b`): the 5-lift family `{3^i·5^{y+1} : i < a−1}` (`5^{y+1} ∣ e`,
       `5^{y+1} ∤ 5^y` gives non-divisibility; `5·3^i ≤ 3^a` gives `e ≤ D`) plus σ.
       In ℤ: `8σD = 15X − 3A − 5B + 1` and `6Σ = 5X − 15B`, so
       `48(σ+Σ) − 48(2D−24) = 34X − 18A − 150B + 1158 = 34(A−9)(B−5) + 152A + 156B − 372
       ≥ 0` via bands `A ≥ 9`, `B ≥ 5` (product slack `34(A−9)(B−5) ≥ 0`). No `q'`-cap.
     * `star_357_class35_a1` (**`Omega4.lean`**) — support-`{3,5}` **the `a = 1` corner
       of both (ii) and (iii)** (`D = 3·5^y`, `y ≥ 1`, `y ≤ b`, `c ≥ 1`): σ(D) = 5B−1
       plus the two 7-families `{7·5^j : j < y}` and `{21·5^j : j < y−1}` (union,
       disjoint via `3 ∤ 5^j`; both exceed-`D`-free since `7 ∤ D` kills divisibility
       outright): `4Σ₁ = 7(B−1)`, `4Σ₂ = 21(B₅−1)` with `B = 5·B₅`, and
       `4(σ+Σ₁+Σ₂) − 4(2D−24) = 3B + 21B₅ + 64 > 0` unconditionally.
       **Ledger correction:** the earlier note "no certified certificate for the
       `a = 1` both-saturated corner; simple families fail for `b ≥ 3` (raw diagnostic
       b = 3: 547 < 726)" is RETRACTED — the diagnostic used an incomplete family
       inventory; with both 7-families the corner closes for every `y ≥ 1, y ≤ b`
       (b = 3 check: σ = 624, Σ₁ = 217, Σ₂ = 126, total 967 ≥ 2·375−24 = 726).
       `y ≤ b` (not `y < b`) is needed because members like `3^i·5^{y+1}` must divide
       `M`; that is also why `a = 1` needed the 7-families (no 3- or 5-lift room).
     * `star_357_class35_sat7` (**`Omega4.lean`**) — support-`{3,5}` **cell (iii) at
       `a ≥ 2`** (`D = 3^a·5^b < M`): the single mixed-7 row family `{7·3^i·5^b :
       i < a−1}` plus σ(D): with `C := 3^{a−1}`, `B := 5^b`, `8T = 73BC − 9C − 33B + 1`
       vs target `48BC − 192`, diff `25BC − 9C − 33B + 193 = C(25B−9) − 33B + 193 ≥
       3(25B−9) − 33B + 193 = 42B + 166 > 0` (bands `C ≥ 3`, `B ≥ 5`).  No `q'`-cap.
       The support class `{3,5}` is now **COMPLETE** (`lift3` (i), `lift5` + `a1` (ii),
       `sat7` + `a1` (iii), `star_small_357` for `D ≤ 25`).
     * support-`{3,7}` — **COMPLETE in `Omega4.lean`** (four lemmas, mirror design with
       `12σD = 21X − 3A − 7C + 1`): `star_357_class37_lift3` (cell (i), 3-lift
       `{3^{x+1}·7^j}`, slack `3X−9A−7C+289 = 3(A−3)(C−7)+12A+2C+226`);
       `star_357_class37_lift7` (cell (ii) `a ≥ 2`, 7-lift `{3^i·7^{z+1}}`, slack
       `11X−3A−49C+289 = 11(A−9)(C−7)+74A+50C−404`); `star_357_class37_sat5`
       (cell (iii) `a ≥ 2`, five-row `{5·3^i·7^c}`, slack `7X−3A−37C+289 =
       7(A−9)(C−7)+46A+26C−152`); `star_357_class37_a1` (`a = 1` of (ii)+(iii),
       `{5·7^j} ∪ {15·7^j}`, `j < z`, slack `12C + 120 > 0`).
     * support-`{5,7}` — **COMPLETE in `Omega4.lean` in ONE lemma**:
       `star_357_class57_row3`: the three-row family `{3·5^i·7^z : i < y}` needs no
       exponent gap (`3 ≤ 5`), so cells (i)/(ii)/(iii) close together:
       `24σD = 35X−5B−7C+1`, `24F = 18X−18C`, slack `5X−5B−25C+577 =
       5(B−5)(C−7)+30B+402 ≥ 0` (bands `B ≥ 5`, `C ≥ 7`, carrier `a ≥ 1`).
     * `star_M_corner` — the **`D = M` corner is closed**: `def_le_one` gives
      `2M ≤ σM + 1`, and `psi_ge_sigma_dvd` converts it into `(★)` at `D = M`
      (no shape hypotheses needed; note this covers only `D = M`, not the
      near-saturated `D = 3^a·5^b < M` cells, which need their own certificates).

    Remaining for `{3,5,7}`: the whole-support `{3,5,7}` class and the shape assembly
    `three_five_seven_star` (the three two-prime classes `{3,5}`, `{3,7}`, `{5,7}` are
    COMPLETE in Lean; the landed bullets above carry the certificates, and the two
    ledger retraction notes — the `10X + 66` direction error and the `547 < 726`
    corner diagnostic — stand as recorded).  Paper reduction of the whole-support
    class: σ alone covers every full-support `D` with `x ≥ 2` and `D = 105`
    (monotone-ratio argument; the `(2,1,1) = 315` margin +18 is a diagnostic),
    leaving only the `x = 1` tower `D = 3·5^y·7^z` — family design pending
    (candidate: census-style 3-lift `{9·5^j·7^k : 3·5^j·7^k ≤ 5^y·7^z}`).
    Method note (σ alone is *below*-threshold only): for a support class with prime
    set `S`, `σ(D) ≥ D·∏_{p∈S} p/(p−1)`, so `σ(D) ≥ 2D − 24` holds iff
    `D ≤ 24/(2 − ∏p/(p−1))` — thresholds `60` ({3,5}), `50.4` ({3,7}), `38.2`
    ({5,7}); above the threshold lift families are needed, and one lift family plus
    σ closes each cell (all such certificates are in the landed bullets above).
    `{3,5,11}`, `{3,5,13}` **open** — same
    structure: their suprema exceed 2 (`35/16`, `33/16`, `65/32`), so on abundant
    sub-profiles admissibility is vacuous and `q'`/`D` are unbounded; closing these
    shapes requires the σ(D)-of-M route (divisors of `D` themselves, `D ∣ M`)
    without a `q'`-cap.  **No claim that `ω(M) = 3` is closed is made here.**

    Verification state (`./check.sh`, correct per-module filters): 12 modules, 0 errors,
    10 `sorry` (Lemma42 6, Main 3, Regime2 1; Parity and QuasiMiss are now 0); `Omega3.lean`
    (**frozen** at cell-(ii) landing) and `Omega4.lean` (seven-lift cells, new modular
    home for `{3,5}` (iii) and the `{3,7}`/`{5,7}` mirrors) themselves: 0 errors, 0 `sorry`.
* *Remaining:* the forcing statements are in place; the (★) base cases below are the operative
  content for Regime I.

**Theorem E (Regime I base cases) — PROVED (Lean, 0 `sorry`).**  The lifting cofactors that
cannot be reached by the crude bound (L′) are `A ∈ {3,9,15,27,81}` (`M = A·p^a`,
`p > p_max(A)`).  For each, `I(M) = (σ(A)/A)(σ(p^a)/p^a) ≤ (σ(A)/A)(p/(p−1)) ≤ 605/324 < 2`,
so admissibility forces `q' ≤ 13` (since `2q'/(q'+1) < 605/324` gives `q' < 14.07`), hence
every relevant divisor satisfies `D < q' ≤ 13`, i.e. `D ≤ 12`, where `Ψ'_M(D) ≥ 1 ≥ 2D − 24`
(`star_small`).

Lean: `base_case_star` (general engine, `A.Coprime p`, `σ(A)/A·p/(p−1) ≤ 605/324`),
`base_3`, `base_9`, `base_15`, `base_27`, `base_81` (instantiations), `pow3_coprime`.

**Consequence.**  All small-cofactor base cases of Regime I are closed.

**The lifting inequality (L′) — DERIVED (`research/PROOF_NOTES/03_lifting_Lprime.md`).**
`(L′)` holds, and in fact with a free `+24`:
```
τ_M(d·p^i) ≥ G_i·τ_A(d) + 2d·(p^i−1)/(p−1) + 24 ,     G_i = Σ_{j≤i} p^j ,
```
from the divisor identity `Ψ'_M(d·p^i) ≥ G_i·Ψ'_A(d)` (the `j ≤ i` terms of (L), each
`≥ Ψ'_A(d)`).  Using `τ_A(d) ≥ −24`, this yields `τ_M(d·p^i) ≥ (p^i−1)/(p−1)·(2d − 24p)`, so
`(★)` at `d·p^i` follows from `(L′)` **iff `d ≥ 12p`, where `d` is the divisor.**

**Therefore Regime I has three obligations, not two:**
1. small cofactor `A ∈ {3,9,15,27,81}` — **done** (Theorem E);
2. divisors `d | A` with `d ≥ 12p` — **`(L′⁺)`**, elementary — **FORMALIZED in Lean, 0 `sorry`**
   (`Erdos470/Lifting.lean`: `mul_pow_inj`, `psi_lift_core`, `psi_lift`, `psi_lift_zero`,
   `tau_lift_zero`);
3. divisors `d | A` with `d < 12p`, `A` large — **the density bound (R)** (§1.2d).
   Sub-case `(d−1)(p−1) ≤ 26` (incl. `d = 1`) **FORMALIZED in Lean, 0 `sorry`**
   (`Erdos470/Lifting.lean`: `star_1_lift`, `Psi_ge_d_add_one`); general `d < 12p` open.
   Surrogates `σ(d)` and `Σ_{p'|M} p'` are **insufficient** (explicit counterexamples in
   `PROOF_NOTES/04`); the truth needs the full divisor sum `Ψ'_M(D)` — a genuine density lemma.
   (The earlier framing "only base cases are missing" was incomplete.)

**(R) analysis** (`research/PROOF_NOTES/04_density_bound_R.md`): `(R)` is equivalent to
`Σ_{f|M, f≥y} 1/f ≥ 2/y − 24/M` (`y = M/D`), the reciprocal divisor-tail dominating `2/y`.
Clean regimes proved: `D ≤ 12` (`star_small`), `y ≤ 11` (odd-harmonic bound), `d ≥ 12p`
(`(L′⁺)`).  The residual is `13 ≤ D`, `y > 11`, `d > 24`.  Numerically (`M < 6·10⁴`, 128
admissible Regime-I pairs) `min_D τ(D) = 21` at `M = 6237 = 3⁴·7·11`, `D = 7`; there are 164
non-doubling steps but the total decrease of `τ` from 23 is only 2.  The lever is admissibility
(`I(M)` close to 2 forces many small prime factors of `M`, hence extra divisors below `D`).

### 1.2 The coverage criterion — PROVED for the q-multiples, and **REFUTED in general**

> **Criterion (C′) — Lean-proved (`Regime2.Sumset.extend`, 0 `sorry`).**
> Let `S` be a set of divisors of `N` with `[K,W] ⊆ Σ(S)`.  If `d ∉ S` and
> ```
> K + d ≤ W + 1 ,
> ```
> then `[K, W+d] ⊆ Σ(S ∪ {d})`.  The dependence on `K` is essential: the form `d ≤ W+1`
> without `K` is false (`Σ{1,3,9} ⊇ [1,4]`, `5 ≤ 4+1`, yet `7 ∉ Σ{1,3,5,9}`).
>
> **Criterion (C) — invariant form.**  With `Ψ_N(D) = Σ_{D' | N, D' < D} D'` and the invariant
> `[K, K−1+Ψ_N(D)] ⊆ Σ({D' | N, D' < D})`, condition (C′) for the next divisor `D` reads
> ```
> D ≤ Ψ_N(D)    ⟺    h_N(D) := D − Ψ_N(D) ≤ 0 .            (C)
> ```
> Hence, whenever `h_N(D) ≤ 0` holds for every divisor `D` of `N` from a base `[K,W₀]` onward,
> the coverage extends to `[K, K−1+cap N] ⊇ [K, cap N]`, and `E(N) ∈ Σ(N)` as soon as
> `E(N) ≥ K`.  Condition (C) is *not* automatic for the small divisors: at `D = 3 | N`
> (present whenever `3 | M`) one has `h_N(3) = 3 − 1 = 2 > 0`.  The operative Regime-I
> criterion is therefore the 24-grace form (★) of §1.3, which holds with 0 violations on the
> admissible pairs.

#### 1.2a The `q`-multiples: **PROVED** (`D = q·e`, `e | M`, `e < M`)

`Ψ_N(qe) ≥ Ψ_M(qe) + q·Ψ_M(e)` (disjoint families), so `h_N(qe) ≤ h_M(qe) + q·h_M(e) − q·e`.
Substituting Lemma 3 twice, with `y = M/e ≥ 3`:

```
h_N(qe) ≤ d(q+1) + 2qe − 2M − 2qM + M·S + qM·T,   S = Σ_{f|M, f<M/(qe)} 1/f ≥ 0,
                                                   T = Σ_{f|M, f<y}      1/f ≥ 1
```
(`1 | M`, `y ≥ 3`). Since `e < M` and `M` is odd, `M/e ≥ 3`, i.e. `2qe ≤ 2qM/3`. With (0.1),
`d(q+1) ≤ 2M − 1`:

```
h_N(qe) ≤ (2M−1) + 2qM/3 − 2M − 2qM + qM  =  −1 − qM/3  <  0  =  0  ≥  h_N(qe) .     ∎
```

**No `q`-multiple can ever break the coverage** (the criterion is `h_N(D) ≤ 0`, so §1.2a's
`< 0` is exactly what is needed, with room `≥ qM/3 + 1`). (Verified: 0 violations over 2,037 admissible
pairs, `q ≤ 500`, `M < 8·10⁴` — `verification/gap5/qmult.py`.)

#### 1.2b (★) is FALSE in general — and this kills Proposition A and B

`verification/gap5/admissible_large_pmin.py` prints an exact certificate:

```
M = product of the 158 primes 29 … 7867      p_min = 29, p_max = 7867
I(M) = 1.999999585552041 ,   2 − I(M) = 4.14·10⁻⁷
q   = 7873   (prime, q > p_max(M), q ∤ M)
2q/(q+1) = 1.999745999491999  <  I(M)  <  2          ← ADMISSIBLE
d = 2M − σ(M),  d(q+1) < 2M,  E(N) = 2M − d(q+1) ≈ 1.997·M
divisors of N = Mq below 26 : {1}
```

The construction is general: because `Σ_{p ≤ B} 1/p` diverges, a greedy subset of primes
`≥ 29` puts `I(M) = Π(1+1/p)` inside the window `(2q/(q+1), 2)` for `q` = the next prime above
`p_max(M)`. Hence:

* **`Σ(N)` has the gap `2,…,28`** — no `K ≥ 3` has `[K,W₀] ⊆ Σ(N)` with `W₀ ≥ 23`.
  So **Proposition A (`K(N) ≤ 24`) is FALSE as stated**, and so is Proposition B
  (no fringe exists at all).
* **(★)** fails already at `D = 29`: `Ψ_M(29) = 1 < 29 − 24 = 5`.
* My Prop A proof was invalid for the same reason: the "kill" step
  `I(M) ≤ Π_{p∈T∪{3}} p/(p−1) ≤ 2q/(q+1)` silently assumed `p_max(M) ≤ 23`.
  **Prop A survives only for `p_max(M) ≤ 23`**, which is exactly Regime I below.

#### 1.2c Two regimes

| | Regime I | Regime II |
|---|---|---|
| condition | `M` has a prime factor `≤ 23` (so the low-divisor set is rich, `W₀ ≥ 23`) | `p_min(M) ≥ 29` |
| `Σ(N)` | has a fringe; `K(N) ≤ 24` (Prop A, *for `p_max(M) ≤ 23`*) | **no fringe** (huge gap) |
| tool | coverage criterion (C) + Prop A + `E ≥ K(N) ⟹ E ∈ Σ(N)` | **complement trick** (Lemma 4): `E = M + (cap M − d·q)`, and `cap M − d·q` is a small leftover (`d·q/M ≈ 2.14·10⁻³` in the certificate) |
| open item | (★) below | show `cap M − d·q ∈ Σ(M)`, or `E ∈ Σ(N)` directly |

Regime II is "generous": `M` has 158 prime factors and `cap M − d·q ≈ 0.997·M`, so the leftover
must be a subset sum of the proper divisors of `M`. This is a *subset-sum* question about a
very dense divisor set rather than a coverage question.

#### 1.2d The slack criterion — **PROVED** (general, no hypotheses)

Let `D_1 = 1 < D_2 < … < D_t = M` be the divisors of `M` and put

```
slack(D) := Σ_{e | M, e ≤ D} e  −  2D + 24 .
```

> **(★) ⟺ `slack(D) ≥ 0` for every divisor `D`**   (because `Ψ_M(D) = slack(D) + D − 24`).
>
> **Recursion.** For *consecutive* divisors `D' < D` of `M`, `slack(D) = slack(D') + 2D' − D`.
>
> **Consequences.**
> 1. `slack(1) = 23 > 0`; if `D ≤ 2D'` for every consecutive pair then `slack` is
>    non-decreasing and (★) holds for **all** divisors.
> 2. More generally (★) holds on a tail as soon as it holds at one point and the
>    "24-graceful doubling" `D ≤ 2D'` holds from there on. The doubling condition itself fails
>    often (112/1893 Regime-I pairs, e.g. `17 → 39`), but always with ample slack:
>    **`(★) has 0 violations for `D < q` in all 1,893 Regime-I admissible pairs tested**
>    (`verification/gap5/slack.py`).**
> 3. Writing `y = M/D` and using Lemma 3, (★) is *equivalent* to the single scalar inequality
>    ```
>    M·g(y) ≥ d − 24 ,      g(y) := 2 − 2/y − Σ_{e | M, e < y} 1/e .        (R)
>    ```
>    So what is missing is a **quantitative lower bound on the divisor density `g(y)`** of `M`,
>    for divisors `y` with `y = M/D > q/…` (only `D < q < 2M/d − 1` matters, i.e. `y > d/2`).
>    The qualitative version `g(y) ≥ 0`, i.e.
>    `Σ_{e|M, e<y} 1/e ≤ 2 − 2/y`, suffices whenever `d(M) ≤ 24`; it is verified for every odd
>    `M < 2·10⁵` but is **not proved** (the induction over divisors only propagates while
>    `y ≥ 2y'`, and the slack at `y = M` is `(d−1)/M ≥ 0` while the slack dips in the middle —
>    the deficiency constraint is what rules out the dips, e.g. `3,5,7,9,11 | M` would give
>    `g(13) < 0`, but then `I(M) ≥ 2.33 > 2`).
>
> 4. **Measured margins** (`verification/gap5/slack.py`, `margins()`, Regime I, `M < 6·10⁴`):
>    ```
>    min slack(D) over admissible pairs and D < q          =  21   (M = 6237, q = 13, D = 7)
>    min g(y)     over M and divisors y ≥ 3                =  16/33705 ≈ 4.7·10⁻⁴
>                                                          (M = 33705 = 3²·5·7·11·13, y = M/3)
>    min M·g(y) − (d(M) − 24)   i.e. the slack in (R)      =  21   (M = 6237, q = 13, y = 891)
>    ```
>    So in Regime I both (R) and (★) hold with genuine room; a proof only has to keep the
>    divisor-density slack positive, it does not have to be sharp.

#### 1.2e Regime II: the complement trick and the subset-sum machinery — **Lean-proved except one step**

New module `lean/Erdos470/Regime2.lean` (**1 `sorry`**, `centre_hypothesis`, documented).

**Reduction.** `Σ(N)` has no fringe when `p_min(M) ≥ 29`, so (C) is unusable; the tool is the
complement trick, `E(N) = M + (cap M − d·q)` (Lemma 4, §1.1; Lean `Fringe.excess_decomp`):

> `cap M − d·q ∈ Σ(M)` ⟹ `E(N) ∈ Σ(N)`, because `M` is a proper divisor of `Mq`.
> Conversely `E(N) < cap M` iff `cap M − d·q < 0` iff `d·q > cap M`, i.e. the trick is
> **only available when `E(N) ≥ M`** (`E(N) ≥ M ⟺ d(q+1) ≤ M`, Lean `excess_ge_M_iff`).

**Complementation (proved, `Sumset.compl`).** For any `S` and `t ∈ Σ(S)`,
`(∑S) − t ∈ Σ(S)` (take the complementary sub-finset), and conversely. With
`S = ` the proper divisors of `M` (whose sum is `cap M`) this turns the target into

> `cap M − d·q ∈ Σ(M)  ⟺  d·q ∈ Σ(M)`,

a question about the **small** number `d·q < 2M` rather than the large leftover.

**Complete-sequence criterion (proved, `Sumset.complete`).** Let `a` be strictly increasing;
if `Σ(a 0 … a i₀) ⊇ [a i₀, ∑_{j≤i₀} a j]` and each later term satisfies
`a m + a i₀ ≤ 1 + ∑_{j<m} a j`, then `Σ(a 0 … a (n−1)) ⊇ [a i₀, ∑_{j<n} a j]`.
This is the classical Stewart–Sierpiński mechanism; in Regime II it is applied to the
divisors of `M` sorted increasingly.

**Main Lemma (proved, `RegimeII_mainLemma`).** `M > 1` odd, `d = dnat M > 0`, `q` prime,
`q ∤ M`, `2 ≤ q`; if `Σ(M.properDivisors) ⊇ [A, cap M − A]` and
`A ≤ cap M − d·q ≤ cap M − A`, then `Mq` is pseudoperfect.

**The one open step — `centre_hypothesis`.** For `M` odd, deficient, `p_min(M) ≥ 29` and
admissible (`I(M) > 2 − 2/(p_max(M)+1)`), there is an `A` with

```
[A, cap M − A] ⊆ Σ(M.properDivisors),      A ≤ d·q,      A ≤ cap M − d·q.
```

This is the Regime-II analogue of the divisor-density lemma (R) of §1.3: admissibility forces
`Σ_{p|M} 1/p ≈ ln 2`, i.e. `M` has very many distinct prime factors, which is what lets the
complete-sequence condition *start*. Structure of a proof, in order (steps 1–2 verified,
steps 3–4 open):

1. **The seed.** `Σ(primes of M)` already contains a core interval. Verified for the
   certificate (`verification/gap5/regime2_seed.py`, 158 primes `≥ 29`):
   ```
   [106, Σ p − 106] ⊆ Σ(primes)        A = 106,   Σ p = 75030
   ```
   and `#intervals` saturates at 39 — only the low region `[0,105]` stays gappy.
2. **The bootstrap over the remaining divisors.** Adjoining each divisor `D` in increasing
   order, the criterion is `K + D ≤ W + 1` with `W = ` the current top (`Sumset.extend`).
   Verified (`verification/gap5/regime2_bootstrap.py`, 21,338 divisors of `M` up to `10⁶`):
   **0 failures**, the core interval grows to `[106, 7 972 331 786]`. The sufficient
   "permanent" condition is `Ψ_M(D) ≥ 2D + K`, and this already holds for **every divisor
   `D ≥ 47`** — the only failures are `D ∈ {1, 29, 31, 37, 41, 43}`, a 6-element startup region.
3. **The startup region — the real arithmetic content.** Prove that admissibility *forces* the
   small primes: `p_min(M) ≥ 29` and `I(M) > 2 − 2/(p_max(M)+1)` should imply
   `29, 31, 37, 41, 43, 47 | M` (and, more generally, that every prime below a growing bound
   divides `M`). That reduces steps 1–2 to a *finite* check on `D ≤ 43`. Note that
   `Ψ_M(D) ≥ 2D` genuinely fails for small `D` in Regime II (`Ψ_M(29) = 1`) — unlike Regime I,
   where the small primes and the 24-grace pay for it.
4. **The size check.** `A ≤ d·q` and `A ≤ cap M − d·q`. With `A ≈ 106` against
   `d·q ≈ 2·10⁻³·M` in the certificate the slack is enormous, but it must be uniform in `M`.

Also open in Regime II: the case `E(N) < M`, where the complement trick is unavailable
(`d(q+1) > M`, i.e. `dq > cap M`); then `E(N) ∈ [1, M)` and the coverage criterion (C′)
fails at `D = p_min(M) ≥ 29`, so a different argument is needed.

### 1.3 Regime I: the sharp target, the lifting theorem, and the remaining base cases

Throughout: `M > 1` odd deficient, `d = d(M)`, `q > p_max(M)` prime, `d(q+1) ≤ 2M−1` ((0.1)),
`Ψ'_M(D) := Σ_{e|M, e ≤ D} e`.  **Regime I** = `p_min(M) ≤ 23`.

> **(★) ⟺ (★0).** `Ψ_M(D) ≥ D − 24`  ⟺  `Ψ'_M(D) ≥ 2D − 24`.   (Trivial: `Ψ = Ψ' − D`.)
>
> **Sharp target.**  The 24-grace form (★) is the operative Regime-I criterion.  The 0-grace
> variant `Ψ'_M(D) ≥ 2D` is false for the small divisor `D = 3 | M`: there `Ψ_N(3) = 1 < 3`.
> (★) holds with 0 violations on the 2,368 admissible pairs (`verification/gap5/regime1.py`).
>
> **Admissibility bounds the relevant `y`.** With `y = M/D`, `D ≤ M/3` always (`M/D ≥ 3` because
> `M` is odd), and for `D < q` we get `y = M/D > M/(2M/d − 1) > d/2`. So (R) only ever has to be
> checked for divisors `y` with `y ≥ max(11, d/2)`.

> **Two exact slacks.**
> ```
> τ(D) := Ψ'_M(D) − 2D + 24 :   τ(D) = τ(D⁻) + 2D⁻ − D          (consecutive divisors D⁻ < D)
> g(y) := 2 − 2/y − Σ_{e|M, e<y} 1/e = (Ψ'_M(M/y) − 2M/y + d)/M
>                              g(y) = g(y⁻) + 1/y⁻ − 2/y ,   g(M) = (d−1)/M ≥ 0 .
> ```
> (★) ⟺ `τ ≥ 0` ⟺ `M g(y) ≥ d − 24`.  Both slacks only *increase* while consecutive divisors
> satisfy the doubling condition, and `g(M) ≥ (d−24)/M` already, so **the whole content is the
> base plus the dips.**

> **`g(y) ≥ 0` for `y ≤ 11`, with no hypothesis.** `T(y) = Σ_{e|M,e<y} 1/e ≤ 1 + Σ_{odd 3≤f<y} 1/f`,
> and `1 + Σ_{odd 3≤f<y} 1/f ≤ 2 − 2/y` for `y = 3,5,7,9,11` (values `4/3, 8/5, 12/7, 16/9, 20/11`).
> Hence **`Ψ'_M(D) ≥ 2D − d(M)` whenever `M/D ≤ 11`**, and in particular (★) holds there
> whenever `d(M) ≤ 24`.

> **Lifting theorem.** Let `M = A·p^a` with `p > p_max(A)$ an odd prime. Divisors of `M` are
> `e·p^j` (`e | A`, `0 ≤ j ≤ a`), so **exactly** (both (L) and (L′) machine-checked:
> `verification/gap5/regime1.py`, 194,255 cases, 0 violations — checks (1) and (2))
> ```
> Ψ'_M(d p^i) = Σ_{j=0}^{a} p^{j} · Σ_{e | A, e ≤ d p^{i−j}} e .                       (L)
> ```
> (For `j > i$ the inner condition is `e ≤ d/p^{j−i}$.)  In particular with
> `τ_A(x) = Ψ'_A(x) − 2x`, `G_i = (p^{i+1}−1)/(p−1) ≥ p^i$:
> ```
> τ_M(d p^i) ≥ G_i·τ_A(d) + 2d·(p^{i}−1)/(p−1) .                                      (L′)
> ```
> **Consequently (★) lifts from `A` to `M$ provided one of**
> `(L2) d(A) ≥ 12p$  ·  `(L3) a ≤ 1$  ·  `(L4) p ≥ 13$ and `d(A) ≥ p² − 12p`.
> *(Proof: `τ_A(d) ≥ −24$ for all `d | A$ — for `d < 25$ this is automatic
> (`Ψ'_A(d) ≥ σ(d) ≥ d+1 ⟹ τ_A(d) ≥ 1−d ≥ −23`), for `d ≥ 25$ by the hypothesis — and
> `(L′)$ with `τ_A(d) = −24$ reads `2p^i(d(A) − 12p) + 24p + 2d(A) ≥ 0`.)*

> **What is still missing: the first one or two lift steps.** Order the prime powers
> `p_1^{a_1} < p_2^{a_2} < ⋯` and lift `A_i = p_1^{a_1}⋯p_i^{a_i}`. Of the 2,368 Regime-I
> admissible pairs, 1,491 lift cleanly at every step and **877 (37 %) have a failing first step**,
> always with `A_i` tiny: `A = 3, 9, 15, 27, 81` (`e.g. M = 525 = 3·5²·7 fails at
> A = 3 → 75, d(3) = 2, p = 5, a = 2`). The *statement* is true there (0 failures of the sharp
> target), it is just the crude bound (L′) that fails: the truth uses the extra divisors
> contributed by `p`, `p²` (`M = 2025 = 3⁴·5²`, `D = 81`: `Ψ' = 286` while (L′) only gives `121`).
> So the remaining work is a **base case for `ω(M) ≤ 3`** (plus a few small `A`), where
> admissibility forces `I(M) ∈ (2 − 2/(p_max+1), 2)` and hence a short list of shapes
> (`M = 3·5^b·7^c`, `M = 3^a·5^b·11^c`, …).

### 1.4 `K(N) ≤ 24` — the low-gap analysis, **PROVED only for `p_max(M) ≤ 23`**

`K(N) ≤ 23` ⟺ `23 ∈ Σ(N)` (a gap *at* 23 is the only way to get `K = 24`, and all gaps are
below 24 by definition). Subset sums below 24 use only divisors `≤ 23`; for `N = Mq` those are
`{1, 3, 9 (9|N), 15 (3,5|N), 21 (3,7|N)} ∪ T ∪ {q ≤ 23}` with `T` = the primes of `M` that are
`≤ 23`. Enumerating **every** `T ⊆ {5,7,11,13,17,19,23}`, every `v₃`, every admissible `q`
(`verification/gap5/kill23.py`), all configurations with `23 ∉ Σ(N)` are killed by
`I(M) ≤ Π p/(p−1) ≤ 2q/(q+1)` **except three**; in those `3,7 | N`, so `24 = 3 + 21 ∈ Σ(N)`.

> **Proposition A.** `K(N) ≤ 24` always; `K(N) ≤ 23` unless the small-divisor set is
> `{1,3,7,11,17,21}`, `{1,3,7,11,21}` or `{1,3,7,11,17,21}`.

This includes the `5 ∤ M` rows `todo.md #3` was waiting for (e.g. `3,7,11,17` with `3 ∥ M`),
and it uses **no** index bound on `ω`.

**Scope (see §1.2b).** The enumeration is over configurations with `p_max(M) ≤ 23`; the
"kill" step `I(M) ≤ Π_{p∈S} p/(p−1) ≤ 2q/(q+1)` needs that.  It is **false** for
`p_max(M) ≥ 29` (§2), so Proposition A must be read as a statement about Regime I.

### 1.5 Lemma 2.2′ (square case) — **NOT PROVED; false as stated** (`20_lemma42_omega4.md §3`)

`M = s²` odd, deficient, `3 | M`, quasi-miss `M = md + r`, `m ≥ 6`, `r ≤ 11` ⟹ impossible.
The earlier claim that this is proved is **withdrawn**.  Its Step (ii) uses the same
minimisation fallacy as the retracted Tool 5.0 (C4): it asserts
`I(u²) ≥ I(5²·7²) = 1.4424 > 18/13` for `ω(u²) ≥ 2`, which is false since
`I(5²·13²) = 1.34272 < 18/13`.  Worse, the **statement itself is false**:

```
M = 3003² = 3²·7²·11²·13² = 9018009,   σ(M) = 18035199,   d = 819 (odd, M is a square),
r = 0,  m = 11011 (≥ 6):   M = m·d + r  and  m·σ(M) = (2m−1)M + r.
```

So an odd square, `3 | M`, `m ≥ 6`, `0 ≤ r ≤ 11` *can* be a quasi-miss.  The case is benign
for #470 because `r = 0` gives `E(N) = 0` (`N = Mq` perfect), but the lemma cannot be cited.

*What survives empirically.*  Scanning odd squares `M = s² ≤ 10⁹` for `r = M mod d ≤ 11`,
`m ≥ 6`, finds **only** `r = 0` (the example above); no square has `r ∈ {1,…,11}`.  The
*content* "the square case never produces `r ∈ {5,7,11}`" is very likely true but **unproved**.
The square case is exactly the odd-deficiency (`d` odd) case, i.e. the classical **odd
almost-perfect** problem — see §3(A).

### 1.6 The `ω ≤ 3` cases of Lemma 4.2 (`19_lemma42b.md §5.2–§5.5`)

For `3 | M`, `M = 3^a n`, `3 ∤ n`: no solution of `mσ(M) = (2m−1)M + r`, `r ∈ {5,7,11}`,
`m ≥ 4` with `n = p^e` (any `a`), or `a=1 ∧ ω(n)=2`, or `a=1 ∧ ω(n)=3`, or `a=2 ∧ ω(n)=2`.

## 2. Corrections (statements superseded; final forms in §1)

> **(C1) Coverage-extension condition.**  The condition is `K + d ≤ W + 1` (not `d ≤ W + 1`):
> `Σ{1,3,9} ⊇ [1,4]` and `5 ≤ 4+1`, yet `7 ∉ Σ{1,3,5,9}`.  Corrected lemma: Lean
> `Regime2.Sumset.extend`, 0 `sorry`.

> **(C2) Proposition A (`K(N) ≤ 24`), Proposition B (fringe exists), and the 0-grace form of
> (★) are false as stated.**  Counterexample: `M` = product of the 158 primes `29 … 7867`,
> `q = 7873`, admissible (`2q/(q+1) = 1.999746 < I(M) = 1.9999996 < 2`), divisors of `Mq` below
> 26 are `{1}`, so `Σ(Mq)` misses `2,…,28`.  Certificate:
> `verification/gap5/admissible_large_pmin.py`.  Proposition A holds for `p_max(M) ≤ 23`
> (Regime I); the general case uses the complement trick (Regime II).

> **(C3) The "Lemma W" chain.**  The implication `I(x) ≥ I(M)` is false; the correct
> monotonicity is `I(x) ≤ I(M)` for `x | M` (divisors of `x` are a subset of those of `M`;
> e.g. `I(105) = 1.8286 < I(315) = 1.9810`).  Surviving: Lemmas 1–4 of §1.1.  Lean
> `lemma_W2` compiles only with the inequality in the correct direction.

> **(C4) "Tool 5.0" of `19_lemma42b.md §5.0`.**  False: `Π_{p∈S}(1+1/p)` is decreasing in each
> prime, so its maximum is at the smallest primes; `n = 7·11·13·17·19` has `I = 1.49646 < 3/2`
> with `ω = 5`.  Hence "Lemma 4.2 is proved for `3 | M`" is withdrawn; index bounds constrain
> which small primes divide `n`, never `ω(n)`.

> **(C5) (R)/(★) under `p_min ≤ 23` is FALSE (wave-1 swarm, agent #01; coordinator-rerun exact).**
> Squarefree `M` = product of `3,29,31,…,163`, `q = 167`: admissible
> (`I(M) = 1.9951045… < 2`, `d(q+1) < 2M`), but divisors `≤ 29` of `M` are `{1,3,29}`, so
> `Ψ'_M(29) = 33 < 34 = 2·29 − 24`, `slack = −1`.  Second family `{3,5,101,…,317}`, `q = 331`:
> slack `−53` at `D = 101`.  Certificates: `/tmp/opencode/verify470_counterex.py`,
> `verify470_counterex2.py` (exact integer arithmetic).  Consequences: `(R)` as stated in §1.2d/1.3
> and `inventoryClaim` (`Contradiction.lean`) are false under `p_min ≤ 23` alone; the
> `p_max ≤ 23` restriction (Prop A, C2) plus a deferred-divisor assembly (`(Rmid)`/`(Rdef)`,
> wave-1 #01 §8) is the corrected target.  Also §1.2a's printed margin `qM/3` is false
> (`M=135,q=7`: margin `2`); `h_N(qe)<0` itself is numerically intact.  The Lean equivalences
> in `Slack.lean` ((★)⟺(R)) are unaffected — both sides fail together on the counterexample.
> **Addendum (wave-1 #02, coordinator-verified):** the deferral inequality `(Rdef)` of #01 §8.3
> is **FALSE in general** (min `margin+24−deferred = −744` at `(M,q,e)=(449295,1153,3)`;
> `−18` already at least-admissible `q`: `(1247103,23,9)`), so deferral does not eliminate
> `(Rmid)`.  `(Rmid)` itself holds in all tested ranges (min `31` over 2,018,058 exhaustive
> instances) and `(R_max)` (`p_max≤23`) has no counterexample (exhaustive `M<5·10⁶`, min slack
> 18; DFS `M≤10¹⁸`, min composite-`D≥33` slack 48).  §1.2a conclusion `h_N(qe)<0` holds with
> tested margin `≥2` (minimum attained, e.g. `M=135,q=7`).

> **(C6) Corrected Lemma 4.2 (`3∣M`, `Even d`, `m≥3`) is still FALSE without primality of
> `2m−1` (wave-1 swarm #08; exact).**  `M = 3²·5²·11²·245023 = 6670751175`, `σ = 13133041376`,
> `d = 208460974` (even), `m = 32`, `r = 7`: `M = 32d + 7`, `ω(M) = 4`, all corrected hypotheses
> hold incl. `3 ∤ m·d`, but `2m−1 = 63` composite.  In the application `m = (q+1)/2` with `q`
> prime, so Lean `lemma42`/`lemma42_re`/`lemma42_a1` now carry `hq : (2m−1).Prime`; the
> **q-prime variant** (the one actually invoked downstream, `18 §5`) remains open, and any
> proof must use primality of `2m−1` essentially (the mod filters of `20 §6` hold on the
> counterexample too).  Exhaustive `M ≤ 10⁹`: 0 target hits; `r0_large`/`beta_*` verified
> `n ≤ 10⁹` (0 hits, smallest `3∤r0` is 25) — finite evidence only.

## 3. OPEN

### (A) The tiny-excess regime `E ≤ 23`

Not covered by the coverage criterion. This is where Lemma 4.2 lives, and its `ω ≥ 4` case is
open (§1.6). Residual pairs at small `M` (`05 §6`): `M = 135, 495, 525, 735, 5145, 36015,
252105, 629145, 975645`; plus the infinite family `M = 15·7^c`, `q = 13`, `E = 2·7^c − 56`
("Theorem D"). Index bounds cannot reach `ω ≥ 4`; that case needs the master equation
`mσ(n) = 3n − β` with the mod-3 filters (`v₅(n)` even, `3 ∤ σ(n)`) — the `§4` fixed-`m₀`
congruence route.

#### (A′) The `d = 1` obstruction — Lemma 4.2 *unrestricted* embeds an open problem

`20_lemma42_omega4.md §1` (Lean: `Lemma42.quasiMiss_of_almostPerfect`,
`Lemma42.lemma42_unrestricted_forbids_odd_almost_perfect`) proves:

> If `M` is odd with `σ(M) = 2M − 1` (an *odd almost-perfect* number) and `M ≥ 8`, then
> `(M, r, m) = (M, 5, M−5)` is a quasi-miss with `m ≥ 3`.

Hence the **unrestricted** Lemma 4.2 (`Odd M`, `m ≥ 3` ⟹ `r ≠ 5`) would prove that no odd
almost-perfect number `> 1` exists — a famous **open** problem (MathWorld: "It seems to be an
open problem to show that a number is almost perfect only if it is of the form `2^n`").
So the unrestricted statement is **not provable** with current mathematics.

This is the odd-deficiency branch: for odd `M`, `d(M)` odd ⟺ `σ(M)` odd ⟺ `M` a square
(`Parity.sigma_odd_iff_square`; Lean `Lemma42.deficiency_one_imp_square` for `d = 1`).  The
honest, self-contained core therefore carries `Even (deficiency M)` (`M` not a square) and
`3 ∣ M`:

> **Corrected Lemma 4.2** (`Lemma42.lemma42`).  `M` odd, `3 ∣ M`, `Even (d(M))`,
> `QuasiMiss M r m`, `m ≥ 3` ⟹ `r ∉ {5, 7, 11}`.

Its `ω ≤ 3` part is proved (§1.6); its `ω ≥ 4` part is the genuine remaining Diophantine
gap (`20_lemma42_omega4.md §6`).  The correction also applies to `09_last_two_lemmas.md`
Theorem A1, whose Step 4 uses the same false minimisation (`I(3²5²11²) = 1.9687 < 2`), so
**A1 is not proved** either.

### (B) Regime I: the density bound (R)

`M·g(y) ≥ d − 24` for the divisors `y = M/D` with `D < q` (§1.2d). The qualitative version
`g(y) ≥ 0` would settle the whole of Regime I whenever `d(M) ≤ 24`. Not proved; the
deficiency constraint has to be used quantitatively.

### (C) Regime II: `centre_hypothesis` — the one open step of §1.2e

All of Regime II is now Lean-proved except the arithmetic heart: for `M` odd, deficient,
`p_min(M) ≥ 29`, admissible, exhibit `A` with `[A, cap M − A] ⊆ Σ(M.properDivisors)`,
`A ≤ d·q`, `A ≤ cap M − d·q` (`Regime2.centre_hypothesis`, the module's single `sorry`).
Three sub-steps, in order:
1. **Late doubling.** Consecutive divisors of `M` satisfy `D_{i+1} ≤ 2D_i` from some point
   on.  In Regime I this fails often (112/1893 pairs) but the slack paid for it; in Regime II
   there is *no* slack term (criterion (C′) is exact), so this lemma is needed outright.
   Suspected mechanism: `Σ_{p|M} 1/p ≈ ln 2` forces the primes of `M` to be dense.
2. **Starting the complete sequence.** Once doubling holds, `Regime2.Sumset.complete`
   propagates `[A, cap M − A]` from a small initial interval; `A ≈ p_min(M)²` numerically.
3. **Size check.** `A ≤ d·q`: from `d(q+1) < 2M` and `q > p_max(M)`, `dq` is a fixed
   fraction of `M`, hence `≫ p_min²` unless `M` is small — needs a careful count.

Also open in Regime II: the case `E(N) < M`, where the complement trick is unavailable
(`d(q+1) > M`, i.e. `dq > cap M`); then `E(N) ∈ [1, M)` and the coverage criterion (C′)
fails at `D = p_min(M) ≥ 29`, so a different argument is needed.

### (D) `q = 2` is excluded throughout (`N` odd ⟹ `q` odd); `q ≥ 3`; in §1.2a we used
`M/e ≥ 3` for `e < M` (true because `M` is odd) and `q ≥ 3`.

## 4. Next moves

0. **Regime II, sub-step 1 of item (C)** — the *late doubling lemma*: consecutive divisors of
   an admissible `M` with `p_min(M) ≥ 29` satisfy `D_{i+1} ≤ 2D_i` from some point on. This is
   the only genuinely new mathematical content needed, it is a statement about the prime
   factorisation (`Σ_{p|M} 1/p ≈ ln 2` ⟹ primes are dense), and it is checkable on the existing
   `admissible_large_pmin.py` family before any proof is attempted.
1. **Regime I, item (B)** — prove the density bound. Concrete route: fix the sorted divisor
   list of `M` and use the recursion `slack(D) = slack(D') + 2D' − D`; it suffices to
   (a) exhibit enough slack at the first divisor `> 24` from the Regime-I configurations, and
   (b) bound the number of "doubling failures" `D > 2D'` per unit of `D` using
   `I(M) > 2q/(q+1)`. A Stewart–Sierpiński-style criterion on the prime factorisation
   (`p_{i+1} ≤ 2·σ`-type) is the natural tool; `2·p`-density of `3^a5^b7^c`-smooth numbers
   is the model case.  The operative Regime-I target is the 24-grace (★), which `slack`
   measures directly.
2. **Regime II, item (C)** — `centre_hypothesis`, once late doubling is in hand.
3. **Item (A)** — the `ω ≥ 4` case of Lemma 4.2 via the master equation + mod-3 filters.
   **Prerequisite:** first restate Lemma 4.2 with `Even (d(M))` and `3 ∣ M` (§3(A′)); the
   unrestricted form is equivalent to the open odd-almost-perfect problem.  Then the exact
   reduction is `n·(3^a(m−2)+m) = m(3^{a+1}−1)·s − 2r`, `gcd(3^a(m−2)+m, m(3^{a+1}−1)) ∣ 2r`
   (`20_lemma42_omega4.md §6`; Lean `Lemma42.a1_eigen`); index bounds alone cannot close it
   (retraction C4).
4. Lean: `slack` / the recursion `slack(D) = slack(D') + 2D' − D` are clean `Finset` statements
   and would formalise §1.2d; the `(R)` bound is the real content.
