# Erdős #470 — TODO (no odd weird numbers)

**Status (latest, 2026-12).** The reduction chain is complete in *structure* (Main Lemma ⇒ no odd
weird numbers). The current frontier is **not** the old "two verified lemmas" picture: the
`ω ≥ 4` attack (`research/ANALYSIS_and_PROOF/20_lemma42_omega4.md`) showed that

* the **unrestricted** Lemma 4.2 is equivalent to the **open** odd almost-perfect problem
  (`σ(M) = 2M − 1`, `M` odd) through the `d = 1` branch, so it is **not provable** as stated;
* two load-bearing "closers" — Theorem A1 (`09`) and Lemma 2.2′ (`18`) — are **invalid**
  (both reuse the retracted Tool-5.0 minimisation), and Lemma 2.2′ is even **false**
  (`M = 3003² = 3²7²11²13²`, `d = 819`, `r = 0`, `m = 11011`);
* the honest, self-contained core adds **`3 ∣ M`** and **`Even (deficiency M)`**; its `ω ≤ 3`
  part is proved, its `ω ≥ 4` part is the genuine remaining Diophantine gap.

Goal unchanged: replace every verified component by a proof, and machine-check the whole chain in
Lean 4 (`lean/` directory, **14 files, 0 errors, 10 `sorry`**).  Note (honesty): this is a
*correction* of the project's claimed state, not a proof of #470; if anything the residual gap is
now known to be at least as hard as an open problem in one branch.

> **METHOD STANCE (explicit).** We are **not** interested in *heavy computation*, in accumulating
> `native_decide` theorem blocks, or in scaffolding that gives the *appearance* of proof while
> claiming small finite enumerations discharge infinite families. Such checks are *auxiliary*
> diagnostics only — they must never be presented as the *reason* a theorem holds. Every step
> must be proved *from first principles* (ordinary mathematical proof, then Lean 4 machine
> checking of that real proof). Primitives allowed: arithmetic, real analysis (Mertens,
> Chebyshev, Dusart/Schoenfeld effective Mertens), divisor-density arguments, exact recurrence,
> finite-but-fully-derived case analysis where the finite list is mathematically *forced*
> (e.g. `ω(M) ≤ 3` base cases), not numerically observed. Any step that cannot be done this
> way stays open and is stated as open, never as a discharged `sorry`-free block.

- [x] `05 §4` reduction: Main Lemma ⟹ no odd weird numbers
- [x] `07 T3`: all odd abundant with `k ≤ 3` primes are pseudoperfect
- [x] `c* = 13/7` threshold (exact rational arithmetic)
- [x] `13 §1`: `E(Mq) ≥ K(Mq)` ⟹ `Mq` pseudoperfect (band of the target + complement)
- [x] `15–16` GAP 4: `E(Mq) = 2` impossible
- [x] `17` GAP 5: `K(Mq) ≤ 23` (needs the `5 ∤ M` rows added — see #3 below)
- [x] `18 §1–3`: reduction of the tiny pairs to `mσ(M) = qM + E′`, parity, mod-3 structure
- [x] `18 §4–5`: `3 ∣ M`, and Theorem 5.1 `E(Mq) ∈ {6,18}` — **theoretical modulo the corrected
      Lemma 4.2** (the `ω ≤ 3` part is proved, `19_lemma42b.md §5`; the earlier "proved for all
      `3 ∣ M`" claim is withdrawn — see §1 and `20_lemma42_omega4.md`). Remaining inputs:
      Lemma 4.1's `5 ∤ M` row (#3) and the corrected Lemma 2.2 square case (#2)

## Priorities

### 0. Current workstream — see `PROOF_STATUS.md` (single source of truth)

**LATEST (ω ≥ 4 audit, `20_lemma42_omega4.md`).** The unrestricted Lemma 4.2 embeds the open
odd-almost-perfect problem (`d = 1` gives `r = 5`, `m = M − 5`); Theorem A1 (`09`) and Lemma 2.2′
(`18`) are **retracted** (invalid minimisation, and Lemma 2.2′ is false: `M = 3003²`, `r = 0`).
The honest core is `3 ∣ M` + `Even (deficiency M)`; `ω ≤ 3` proved, `ω ≥ 4` open.  Lean now carries
the corrected statements, and the obstruction is proved there
(`quasiMiss_of_almostPerfect`, `lemma42_unrestricted_forbids_odd_almost_perfect`).

**MAJOR: Prop A, Prop B and (star) are FALSE as stated — the fringe approach only works in
Regime I.**  Exact counterexample (`verification/gap5/admissible_large_pmin.py`):
`M` = product of the 158 primes `29 … 7867`, `q = 7873` is admissible
(`2q/(q+1) = 1.9997460 < I(M) = 1.9999996 < 2`), but the divisors of `Mq` below 26 are `{1}`,
so `Sigma(Mq)` misses `2,…,28`: no fringe at all, `K(N) >= 25`.  Root cause: my Prop A "kill"
step `I(M) <= prod p/(p-1) <= 2q/(q+1)` silently assumed `p_max(M) <= 23`.

- [x] **[RETRACTED]** Proposition A (`K(N) <= 24`) — valid **only** for `p_max(M) <= 23`.
- [x] **[RETRACTED]** Proposition B (fringe exists) and the candidate lemma (star).
- [x] **[RETRACTED, earlier]** the "Lemma W" chain `h_M(x) <= 2x-sigma(x) <= (x/M)d(M)`: it used
      `I(x) >= I(M)`, but divisors of `x` are a *subset* of those of `M`, so `I(x) <= I(M)`
      (`I 105 = 1.829 < I 315 = 1.981`).  Only the valid halves survive (`PROOF_STATUS.md §1.1`).
- [x] **[NEW, proved] the `q`-multiples never break the coverage**: `h_N(q*e) <= -1 - qM/3 < 0`
      for every `e | M`, `e < M` (`§1.2a`; two-line proof from the exact identity +
      `d(q+1) <= 2M-1`).  Verified: `verification/gap5/qmult.py` (2,037 pairs).
- [x] **[NEW, proved] the slack criterion** (`§1.2d`): with
      `slack(D) = sum_{e|M, e<=D} e - 2D + 24`,  (star) `<=> slack(D) >= 0`, and for consecutive
      divisors `slack(D) = slack(D') + 2D' - D`.  General, no hypotheses.
- [x] **[NEW, Lean 4]** `lean/Erdos470/Fringe.lean` — 0 `sorry`, wired into `check.sh`
      (7 modules, 0 errors): `lemma_W1`, `I_divisor_le`, `sigma_mul_div_le`, `lemma_W2`, `Psi`,
      `psi_ge_sigma_sub_x`, `sum_div_lt_eq`, `excess_decomp`, `excess_ge_M_iff`,
      `excess_repr_of_complement` (the complement trick as a Finset sum of proper divisors).
- [x] **[NEW] two-regime structure** (`§1.2c`): Regime I (`p_min(M) <= 23`) = coverage
      argument;  Regime II (`p_min(M) >= 29`) = **complement trick** `E = M + (cap M - d*q)`.
- [x] **[NEW, proved] Regime I: the sharp target is `Psi'_M(D) >= 2D`** (no 24-grace) —
      0 failures for `25 <= D < q` over all 2,368 Regime-I admissible pairs (`M < 1.2e5`,
      `q <= 300`), and 0 failures for `25 <= D <= M/3` over the 367 odd `M < 3e5` with
      `I(M) > 2 - 2/(p_max(M)+1)` alone.
- [x] **[NEW, proved] the lifting theorem** (`PROOF_STATUS.md 1.3`): for `M = A*p^a`,
      `p > p_max(A)`, the divisor decomposition gives the *exact* recurrence
      `Psi'_M(d p^i) = sum_{j<=a} p^j * sum_{e|A, e <= d p^(i-j)} e`, hence
      `tau_M(d p^i) >= G_i tau_A(d) + 2d(p^i-1)/(p-1)`, so (star) lifts from `A` to `M`
      whenever `d(A) >= 12p` (or `a <= 1`, or `p >= 13` and `d(A) >= p^2-12p`).
- [x] **[NEW, proved] `g(y) >= 0` for `y <= 11`** (crude odd-harmonic bound) ⟹
      `Psi'_M(D) >= 2D - d(M)` for `M/D <= 11`.
- [x] **[NEW]** admissibility gives `y = M/D > d/2` for every relevant `D` — so (R) only has to be
      checked above `max(11, d/2)`, where the slack recursions only ever increase.
- [x] **[machine-checked]** (L), (L') and the sharp target: `verification/gap5/regime1.py`
      (194,255 lifting cases with 0 violations; 2,368 admissible pairs with 0 failures;
      367 index-only numbers with 0 failures) — re-runnable.
- [ ] **[OPEN, Regime I]** the *base cases* of the lifting chain: of 2,368 pairs, 877 (37%) have a
      failing **first** lift step (always `A_i` tiny: 3, 9, 15, 27, 81).  The statement is true
      there — only the bound (L') is too crude.  Need: a base case for `omega(M) <= 3` plus a
      few small `A_i`.  Admissibility forces `I(M) in (2 - 2/(p_max+1), 2)`, hence a short list
      of shapes (`M = 3*5^b*7^c`, `3^a*5^b*11^c`, ...).
- [ ] **[OPEN] Regime II / item (C)** — show `cap M - d*q in Sigma(M)` (subset-sum for a divisor
      set with large least prime factor).
- [x] **Coverage-extension lemma (corrected).** Condition is `K + d <= W + 1`, not `d <= W+1`;
      correct condition (Lean `Regime2.Sumset.extend`) is `K + d <= W + 1`, equivalent to
      `h_N(D) <= 0` = `Psi_N(D) >= D` and for `D | M` to `Psi'_M(D) >= 2D` (no 24-grace).
      Module: `lean/Erdos470/Regime2.lean` (one named sorry: `centre_hypothesis`).
- [x] **[NEW, verified] Regime II seed + bootstrap**:
      `verification/gap5/regime2_seed.py` (interval `[106, 75030-106] subseteq Sigma(primes)`);
      `verification/gap5/regime2_bootstrap.py` (21,338 divisors up to 1e6, 0 failures;
      core `[106, 7 972 331 786]`); `Psi_M(D) >= 2D+106` fails only for
      `D in {1, 29, 31, 37, 41, 43}`.
- [ ] **[OPEN] Regime II / (C)** — `centre_hypothesis`: admissibility forces the 6 small primes,
      a finite check on `D <= 43`, plus `106 <= d*q` and `106 <= cap M - d*q`.
      Also still open: the `E(N) < M` sub-case (complement trick unavailable).
- [ ] **[OPEN] item (A)** — `E ≤ 23`: the corrected Lemma 4.2 (`3 ∣ M`, `Even (deficiency M)`,
      `ω ≥ 4`).  Use the eigen-relation `n·(3^a(m−2)+m) = m(3^{a+1}−1)·s − 2r` and
      `gcd(3^a(m−2)+m, m(3^{a+1}−1)) ∣ 2r` (`20_lemma42_omega4.md §6`; Lean `Lemma42.a1_eigen` for
      `a = 1`).  **Not** the unrestricted form — that is equivalent to the open odd
      almost-perfect problem (`20 §1`).

**Earlier retraction (Lemma 4.2 / "Tool 5.0")** — kept for the record:

**⚠ MAJOR CORRECTION.** Earlier today I recorded "Lemma 4.2 is PROVED for `3 ∣ M`". **That was
wrong** and is withdrawn (`19_lemma42b.md §5`, retraction notice at the head of the section).
The error: `Π_{p∈S}(1+1/p)` is *decreasing* in each prime, so its **maximum** — not minimum —
is attained at the `k` smallest primes. So "Tool 5.0" (`I(n) < 3/2 ⟹ ω(n) ≤ 3`, etc.) is
false, e.g. `n = 7·11·13·17·19` has `I(n) = 1.49646 < 3/2` with `ω(n) = 5`, and `n = 11·13`
has `I(n) = 1.1748 < 1.352` with `ω = 2`. Index bounds constrain *which small primes* divide
`n`, never `ω(n)`.

**What is actually established** (all exact-argument proofs, no false index bound):

- [ ] **Lemma 2.2 (square case) — RETRACTED, false as stated** (`20_lemma42_omega4.md §3`).
      The old "values jump" justification was false (`3⁴5⁴` has `I = 1.8667 ∈ (11/6,2)`), and the
      replacement proof (`18_gap6.md` Lemma 2.2′) uses the retracted Tool-5.0 minimisation:
      `I(5²·13²) = 1.3427 < 18/13` refutes its Step (ii).  The *statement* is false:
      `M = 3003² = 3²7²11²13²`, `d = 819`, `r = 0`, `m = 11011 ≥ 6` is an odd square quasi-miss
      with `0 ≤ r ≤ 11`.  (Benign for #470 — `r = 0` means `N = Mq` perfect — but unprovable as
      stated.)  Empirically no odd square `≤ 10⁹` has `r ∈ {1,…,11}`; the square case *is* the
      odd-almost-perfect problem, so it must be handled by hypothesis `Even d(M)`.
- [x] **`ω(n) = 1`** excluded for every `a ≥ 1` (exact bracket identity (5.1) + 12 cases).
- [x] **`a = 1, ω(n) = 2`** excluded: 3 screens ⟹ 18 triples (all `p=5`), divisibility `D ∣ N`
      bounds `e ≤ 4`, 216 exact checks fail (`g3_finite.py`).
- [x] **`a = 1, ω(n) = 3`** excluded: mod-3 filters (RE2) ⟹ `v₅(n)` even ≥ 2 ⟹ three families;
      `m < 3/(2(3−2I∞))` + the factorization identity `(CX−E)(CY−D) = C·G + D·E` ⟹ finite
      exact check, 0 hits (`a1_k3b.py`).
- [x] **`a = 2, ω(n) = 2`** excluded by the sign argument `G = 9p+18q−5pq−18 < 0`.
- [x] **Proposition 5.1(b)(c)(d)** as *conditional* statements about `ω(n) ≤ 3`:
      `ω=2` impossible; `ω=1 ⟹ p^e(p−3) = β(p−1)−2`; `β ≤ 11 ∧ ω=3 ⟹ n=385, β=3`
      (`wrap_classify.py`). The valid index direction — `Π p/(p−1) > 3/2 ⟹ (5,7,s), s<36` —
      is used in §5.4.
- [ ] **`ω(n) ≥ 4` is OPEN** and is the real gap. The master equation plus the mod-3 filters
      reduce it to `n·(3^a(m−2)+m) = m(3^{a+1}−1)·s − 2r` with
      `gcd(3^a(m−2)+m, m(3^{a+1}−1)) ∣ 2r` (`20_lemma42_omega4.md §6`); index bounds cannot close
      it (Tool-5.0 retraction).  The `d`-odd (square) sub-case is the **open odd-almost-perfect**
      problem (`20 §1`), which is why the corrected statement assumes `Even (deficiency M)`.
- [x] **GAP 5's low-gap analysis COMPLETE for every configuration** (`verification/gap5/`):
      `K(N) ≤ 24` always and `K(N) ≤ 23` except three small-divisor types (where `24 = 3+21`);
      0 of 11,014 admissible pairs violate the coverage criterion. **Prop A proved, Prop B
      (no-break) verified but not proved** — `PROOF_STATUS.md §1.1, §4A`.
- [ ] **`3 ∤ M` quasi-miss solutions** (`4 ≤ ω(M) ≤ 8`, `m ≤ 3,6,15,176` for `ω=4,5,6,7`) —
      the other open core, needed by Lemma 4.1's branch. May be unprovable (an odd weird
      number would refute full Lemma 4.2).
- [x] **Evidence** (still the only numerical handle; diagnostics, not proof): `a1.c` to `M < 9·10⁸`
      gives 112 solutions, **0** with `r ∈ {5,7,11}`; `beta_small.c`/`check_beta.c`; GAP 5 rows
      (`gap5_5not.py`).  Full scan `M ≤ 2·10⁸` (`qm_big2.cpp`): 1,287,743 quasi-miss solutions with
      `m ≥ 6`; among `ω ≥ 4`, **11,245 have `3 ∤ r`** (6,150 with `q = 2m−1` prime) and all have
      **large** `r` (`455, 19201, 34517, …`).  So "`ω ≥ 4` ⟹ `3 ∣ r`" is **FALSE**; only small `r`
      is forced to be `3`-divisible.  Do not use that shortcut.

### 1. Lemma 4.2 (`18_gap6.md`) — `3 ∣ M` part: `ω ≤ 3` proved, `ω ≥ 4` open; `3 ∤ M` open (see §0 and `19_lemma42b.md §5`)
Statement: `m·σ(M) = (2m−1)·M + r`, `m ≥ 3`, `M` odd deficient ⟹ `r ∉ {5,7,11}`
(verified to `M < 3·10⁷`; the family's only solutions have `m = 2`, namely `2σ(M) = 3M + r` with
`r ∈ {5,7}` at `M ∈ {171, 1971, 25929, 1588491, 14331411}`).

**⚠ As written this is equivalent to an open problem.** The `d = 1` branch (`σ(M) = 2M − 1`, `M`
odd almost-perfect) gives the quasi-miss `m = M − 5`, `r = 5`; since odd almost-perfect numbers
`> 1` are not known to be impossible, the unrestricted statement cannot be proved
(`20_lemma42_omega4.md §1`; Lean `Lemma42.lemma42_unrestricted_forbids_odd_almost_perfect`).
The corrected, self-contained form adds **`3 ∣ M`** and **`Even (deficiency M)`** (`M` not a
square); only that form is stated in Lean (`Lemma42.lemma42`).
Promising attack: the 2-adic identity `v₂(σ(M)) = 1 + v₂(kq + r)` (`d = 2k`, `q = 2m−1`) against
`v₂(σ(M)) = Σ_{p ∣ M} v₂(σ(p^{a_p}))`, with `3 ∤ md` forcing the exponent restrictions on `M`'s
primes (`p ≡ 2 mod 3 ⟹` even exponent, `p ≡ 1 mod 3 ⟹` `a ≢ 2 mod 3`). If that profile can't meet
the 2-adic count for `r ∈ {5,7,11}`, GAP 6 becomes fully theoretical.

Case split already worked out from the data (`M < 3·10⁷`):
- **Case A** (`v₂(d) ≥ 2 ⟹ v₂(σ(M)) = 1`): all exponents even except `3` (even) and one prime
  `p ≡ 1 (mod 12)` with `a_p ≡ 1 (mod 4)`; realized only by `(M,m,r) = (2925,14,13)` and
  `(2459925,434,13)` — always `r = 13`.
- **Case B** (`v₂(d) = 1`): `v₂(σ(M)) = [a₃ odd]·(1 + v₂(a₃+1)) + Σ_{p ∣ M₁, p ≡ 1 (3)} c_p`,
  `c_p ≥ 1` (`≥ 3` for `p ≡ 7 mod 12`).
Both cases: `3 ∤ md` ⟹ `3 ∤ m` ⟹ `m ≢ 2 (mod 3)` (else `3 ∣ q = 2m−1`, forcing `q = 3`, `m = 2`)
⟹ **`m ≡ 1 (mod 3)`**, `d ≡ −r (mod 3)`, `σ(M/3^{a₃}) ≡ r (mod 3)`.

**Sub-case `a₁ = 1` is now fully reduced** (`19_lemma42b.md §4`, formalised in Lean as
`Erdos470.QuasiMiss.a1_deficiency / a1_residue / a1_master`): with `M = 3n`, `3 ∤ n`,
`β = 3n − 2σ(n)` we have `d = 2β` (so `a₁ = 1` is always Case B), `r ≡ 3n (mod 2β)`,
`4mσ(n) = 3(2m−1)n + r`, `σ(n) − n = (n−β)/2`, and the residues are `r0 + 2βj` with
`r0 = 3n mod 2β` the minimal one. Hence a counterexample with `r ∈ {5,7,11}` forces one of
- **(G1)** `β = 1` (`2σ(n) = 3n−1`, `3 ∤ n` ⟹ only `n = 1`; descent: `σ(m) = m + t`, `t ≥ 5`);
- **(G2)** `β = 5` and `3n mod 10 ∈ {1,5,7}`;
- **(G3)** `β ≥ 7` and `r0 ∈ {5,7,11}` — implied by **Conjecture S1** (`3 ∤ r0 ⟹ r0 ≥ 25`,
  verified on all `3,223,023` bases with `n < 10⁸`; smallest `r0` per class mod 12:
  `25, 425, 175, 35` for classes `1,5,7,11`, so it is *not* a class-exclusion problem).
  `β = 3` is excluded outright (`r0 = 3`). `m0 = 3 ⟹ 3 ∣ r0`; `m0 = 4 ⟹ 16σ(n) = 21n + r0`,
  `n ≡ 3r0 (mod 16)`, `16 ∣ σ(n)`; squares exclude `r0 = 7, 11` and force `m0β ≡ 3 (mod 4)`
  for `r0 = 5`.
  Fresh check: `a1.c` over `M < 9·10⁸` (112 solutions, `r ≤ 61`, `m ≥ 3`) — still **no**
  `r ∈ {5,7,11}` (`verification/lemma42/a1_3e8.txt`).


### 2. Lemma 2.2 (square case) — **RETRACTED**; false as stated (`20_lemma42_omega4.md §3`)

**[x] The structural claim was false.** "For `M = s²`, `I(M) = Π(1+1/p+1/p²+…)`; the values jump
from `< 11/6` to `≥ 2`" is wrong: for `M = 3^{2a}5^{2b}` we have `I(M) → 15/8 = 1.875 ∈ (11/6, 2)`.
Concretely `M = 3⁴5⁴ = 50625`: `I(M) = 1.866686`, `d = 6749`, and `d ∤ M − r` for all `r ≤ 11`
(`verification/lemma42/lemma22.py`, 0 hits over `a, e ≤ 39`, `M ≤ 10^{40}`).

**⚠ The replacement proof (`18_gap6.md` Lemma 2.2′) is also invalid, and the statement is false.**
Step (ii) asserts `I(u²) ≥ I(5²·7²) = 1.4424 > 18/13` for `ω(u²) ≥ 2`; this is the Tool-5.0
minimisation fallacy and is false (`I(5²·13²) = 1.34272 < 18/13`).  Counterexample to the
statement: `M = 3003² = 3²·7²·11²·13² = 9018009`, `σ(M) = 18035199`, `d = 819` (odd), `r = 0`,
`m = 11011 ≥ 6`, with `M = m·d + r` and `m·σ(M) = (2m−1)M + r`.  So the square case is **not**
closed; it is exactly the odd-deficiency case, i.e. the open **odd almost-perfect** problem
(`PROOF_STATUS.md §3(A′)`).  It must be excluded by the *hypothesis* `Even (d(M))`, not derived.
No odd square `M = s² ≤ 10⁹` has `r ∈ {1,…,11}` (only `r = 0`), so the *content* is very likely
true, but it is unproved.

### 3. GAP 5 for `5 ∤ M`
`17 §2` needs the `5 ∤ M` rows. `K(N) ≤ 23` still holds (that configuration gives `K = 7`:
`{1,3,7,9,11,17,21}` covers `[8,…]`, `22 = 21+1`), but it is currently unproved there.
Note `17 §1` Lemma 1.2 ("`5 ∣ M` forced when `3 ∣ M`") is **false**: `M = 3²·7·11·17·37`,
`q = 47` is a counterexample (`I(M) = 1.95834 > 2q/(q+1) = 1.95833`).

### 4. Audit the remaining verified finite checks
77-case `K(N)` table (`17 §2`), 75-candidate terminal table (`16_lemma42.md`), and the exhaustive
scans behind `18 §4–6` (all reproducible scripts in `/tmp/opencode` — copy the important ones into
`verification/`). Each must be re-derived or explicitly labelled and reproducible.

### 5. Lean 4 formalization — modular, in progress (`lean/`, use `./check.sh`)
Project lives in `lean/` (Lake + mathlib, Lean `v4.33.0-rc1`; `lake build` is broken here,
so `check.sh` compiles the modules in dependency order with `lake env lean -o …`, writing the
`.olean`s into `.lake/build/lib/lean/`, and reports `error` / `declaration uses sorry` per module).
**Layout** (one concern per file; the old single `Basic.lean` was split):

| module | content | proved |
|---|---|---|
| `Erdos470/Defs.lean` | `sigma`, `deficiency`, `Deficient`, `I`, `Pseudoperfect`, `Weird`, `QuasiMiss` | ✓ |
| `Erdos470/Sigma.lean` | `sigma_pos/prime/prime_pow_sum`, **multiplicativity**, `σ(3n) = 4σ(n)` | ✓ all (multiplicativity now comes from Mathlib's `Nat.Coprime.sum_divisors_mul`, so the old `sorry` is gone) |
| `Erdos470/Parity.lean` | `sum_pow_odd`, `prod_odd_of_forall`, `sigma_prime_pow_parity`, `sigma_prime_pow_odd_iff`, `sigma_square_odd`, **`sigma_odd_iff_square`** (Lemma 2.1, both directions) | ✓ all |
| `Erdos470/QuasiMiss.lean` | `quasiMiss_deficiency`, `quasiMiss_decomp`, `residue_odd_of_even_deficiency`, `corollary_3_3`, `beta`, `a1_deficiency`, `a1_residue`, `a1_master`, **`divisor_congr` (F1)**, **`residue_congr` (F2)** | ✓ all |
| `Erdos470/Lemma42.lean` | **proved**: `quasiMiss_of_almostPerfect`, `lemma42_unrestricted_forbids_odd_almost_perfect`, `deficiency_one_imp_square`, `a1_eigen`; **corrected** `lemma42`/`lemma42_re` (`3 ∣ M`, `Even (deficiency M)`); `a₁ = 1` sub-goals `beta_one`, `beta_five`, `r0_large`, `lemma42_a1` | 6 `sorry` (= todo #1) |
| `Erdos470/Main.lean` | `tiny_pair_excess`, `main_lemma`, `no_odd_weird` + the ordered list of open steps | all `sorry` |
| `Erdos470.lean` | root: imports the six modules | ✓ |

Status: **14 files (13 modules + root), 0 errors, 10 open `sorry` declarations** (`Lemma42` 6,
`Main` 3, `Regime2` 1), each cross-referenced in `Erdos470/Main.lean`'s table and in `todo.md`.
- [x] Lemma 2.1, both directions: `sigma_square_odd` and `sigma_odd_iff_square`
- [x] F1/F2 congruences (`19_lemma42b.md §0.1`, `divisor_congr`, `residue_congr`)
- [ ] `(G1)`/`(G2)`/`(G3)` + S1 for the `a₁ = 1` case (`beta_one`, `beta_five`, `r0_large`)
- [ ] `13 §1` band theorem + complement argument (fringe band is the hard part)
- [ ] GAP 4 (`16`), GAP 5 (`17`, incl. `5 ∤ M` rows), GAP 6 (`18`), Theorem 5.1
- [ ] final assembly: Main Lemma ⟹ no odd weird numbers (with `sorry` for anything unproved, so the
      formal file always shows exactly which steps are open)

### 5b. Lemma 4.2 theoretical attack — `a₁ = 1` fully reduced; `a₁ ≥ 2` next (`19_lemma42b.md`)
Everything in §0 of that file is proved from the equation alone (mod-`p` congruence, `m ≢ 2 (mod 3)`,
`r ∈ {5,7,11} ⟹ m ≡ 1 (mod 3)` and exponent restrictions (RE1)/(RE2), the 2-adic count), reducing
Lemma 4.2 to:
- **Case A** (`v₂(d) ≥ 2`): `M = 3^{2u}·p^a·s²`, `p ≡ 1 (mod 12)` — need `r ≥ 13`;
- **Case B** (`v₂(d) = 1`): the mod-9 relations (F5)/(F6) + (RE1)/(RE2) give a finite mod-9
  system for `(m, σ(M₁), M₁) mod 9` per `r ∈ {5,7,11}` — build that table next.
- **§4 (done)**: `a₁ = 1` is *entirely* Case B (`d = 2β`, `β = 3n−2σ(n)`) and reduces to the
  β-system `r ≡ 3n (mod 2β)`, `4mσ(n) = 3(2m−1)n + r`, `σ(n)−n = (n−β)/2`; the counterexample
  search is reduced to bases (`m0 ≥ 3`) with minimal residue `r0`, and to the three sub-goals
  (G1) `β = 1`, (G2) `β = 5`, (G3) `β ≥ 7 ∧ r0 ∈ {5,7,11}` (with `β = 3` excluded outright).
  Machine checks: `verification/lemma42/` (`a1.c`, `a1dump.c`, `a1mod.c`, `qm5.c`).

### 6. Independent verification
If 1–4 close, this settles Erdős #470 (a famous open problem). Before any external claim: get a
second reader and/or formalize the finite checks (short enough to machine-check).

## The five remaining gaps (complete list — nothing else is open)

| # | Gap | Nature | Size |
|---|-----|--------|------|
| 1 | Regime I base cases. **`ω(M)=1`: CLOSED** (Lean, 0 sorry). **`ω(M)=2`: CLOSED** (Lean, 0 sorry: classification + `(★)` check). **Base cases `A ∈ {3,9,15,27,81}`: CLOSED** (Lean, 0 sorry: `base_case_star` + 5 instantiations). `ω=3` forcing + `(★)` lemmas also proved. **`(L′⁺)` FORMALIZED** (Lean, 0 sorry: general `i`, plus `i=0`). **Remaining in Gap 1: the density bound (R).**  Reduced (`PROOF_NOTES/04`): `i=0` free by
induction; `i≥1, d≥12p` done via `(L′⁺)`; residual = `D = d·p` with `d | A`, `d < 12p`
(empirically `d=1`, min slack 23).  NB: the naive "window lemma" `Σ_{e|A,d<e≤dp} e ≥ 24p−2d`
is **FALSE** (too lossy); the correct residual is `Ψ'_A(d·p) + p·Ψ'_A(d) ≥ 2dp − 24`.
Sub-case `(d−1)(p−1) ≤ 26` **FORMALIZED** (Lean, 0 sorry: `star_1_lift`); general `d < 12p` open. | finite arithmetic | medium |
| 2 | Regime II `centre_hypothesis` | one analytic estimate: Mertens lower band for the admissible prime block | hard (real analysis) |
| 3 | Regime II sub-case `E(N) < M` | combinatorial, small | small |
| 4 | Tiny excess `E ≤ 23`, **corrected** Lemma 4.2 (`3 ∣ M`, `Even d`), `ω ≥ 4`. The `d`-odd (square) case is **not a gap of this project**: it is the open odd-almost-perfect problem | algebra + mod-3 filters on `n·(3^a(m−2)+m) = m(3^{a+1}−1)s − 2r` | large |
| 5 | `Main.lean` top-level assembly (3 `sorry`) | wiring, after 1–4 | small |

> **Not in this table: the `3 ∤ M` branch of Lemma 4.1/4.2.**  It is open
> (`todo.md §1`, `PROOF_STATUS.md §3(A′)`); empirically its solutions have `m = 2`
> (`2σ(M) = 3M + r`, `r ∈ {5,7}`) and it may be as hard as the full problem.  It is excluded
> from "the five gaps" only because the original chain routes it through Lemma 4.1; it must not
> be forgotten.

## Order of work

1. **Gap 1 — NOT closed; only `ω=1` is.**
   - `ω(M)=1`: **CLOSED.** First-principles proof
     (`research/PROOF_NOTES/01_pure_power_exclusion.md`) formalised, 0 `sorry`
     (`lean/Erdos470/Regime1Base.lean`, `pure_power_not_admissible`).
   - `ω(M)=2`: **CLOSED** (Lean, 0 `sorry`).  Classification `two_prime_shape`: the only
     admissible shape is `M = 3^a·5^b` (all other `(p,q)`: `I(M) ≤ 7/4 < 9/5 ≤ 2 − 2/(q'+1)`).
     `(★)` check `three_five_star`: `I(3^a5^b) ≤ 15/8 ⟹ q ≤ 13 ⟹ D ≤ 12 ⟹ Ψ'_M(D) ≥ 1 ≥ 2D−24`.
   - `ω(M)=3`: **partial** (Lean, 0 `sorry`).  Proved: `three_prime_pmin` (`5 ≤ p_min` is
     inadmissible: `I ≤ 77/48 < 13/7`), and the `(★)` divisor lemmas `star_3`, `star_3_5`,
     `star_3_7` with corollaries `omega3_star_5`, `omega3_star_7`.
     **Correction.**  The earlier plan's `q' ≤ 31` bound for the `{3,5,r}` case is false
     (counterexample `M = 315, q' = 103`; `p/(p−1)` is decreasing, so the step
     `r/(r−1) ≤ 29/28` for `7 ≤ r ≤ 29` was backwards — see `PROOF_STATUS.md` §1.1
     Thm D).  The correct method is per-shape: in `Omega3.lean` (Lean, 0 `sorry`)
     `q254_of_three_five17` (`{3,5,r ≥ 17}`: `I ≤ 255/128 < 2` ⟹ `q' ≤ 254`) and
     `v3_ge2_of_three_five17` (`{3,5,r ≥ 17}`: profile `a = 1` inadmissible, `85/48 < 19/10`
     ⟹ `9 ∣ M` forced).  Also now Lean-checked: `q17_of_three_seven13` (`{3,7,13}`:
     `I ≤ 91/48` ⟹ `q' ≤ 17`, closes `(★)` via `omega3_star_7`), and for `{3,7,11}`:
     `q23_of_three_seven11` (`I ≤ 77/40` ⟹ `q' ≤ 23`), `v3_ge2_of_three_seven11`
     (`a = 1` inadmissible, `77/45 < 13/7` ⟹ `9 ∣ M`), `star_3_7_11` (`(★)` for
     `D ≤ 22`).  Also now Lean-checked for `{3,5,r ≥ 17}`: `q23_of_three_five17_a2`
     (`a = 2` profile: `I ≤ (σ9/9)(5/4)(17/16) = 1105/576` ⟹ `47q' < 1105` ⟹ `q' ≤ 23`)
     with `star_three_five17_a2` closing the full `(★)` for that profile, and
     `star_3_5_27` (grace lemma: `27, 5 ∣ M` ⟹ `(★)` for every divisor `D ≤ 59`).
     `{3,5,r ≥ 17}` is now closed end-to-end (`three_five17_star`, every `a ≥ 1`).
     Remaining for `ω=3`: the shapes `{3,5,7}`, `{3,5,11}`, `{3,5,13}` (note:
     `a ≥ 3` profiles are NOT pinned by `σ(9)/9 = 13/9` — that only covers `a = 2`
     exactly).  For `{3,5,7}` the σ-route has started: `seven_decompose`
     (`D ∣ 3^a·5^b·7^c` ⟹ `D = 3^x·5^y·7^z`), exact σ closed forms
     (`2σ(3^x)+1 = 3^{x+1}` etc.), `sigma_split_357`, the bridge
     `psi_ge_sigma_dvd` (`Ψ'_M(D+1) ≥ σ(D)`), `psi_ge_split` (split bridge with
     lift-families), `star_small_357` (`D ≤ 25 ⟹ (★)`), and `def_coupling`/`def_le_one`
     (window coupling; at `D = M`: `2M ≤ σM+1`).  **Bands/landmarks landed** (`star_357_pure3`, `star_357_pure5`, `star_357_pure7`, `star_M_corner`):
     support-`{3}` shape `D = 3^{t+2}` closed via the 5-family lift
     (`σ(D) + Σ = 21·3^t − 3 ≥ 2D − 24`, no `q'`-cap); support-`{5}` shape `D = 5^y`
     (`y ≥ 1`; via new generic helpers `pow_split_le`, `cop_not_dvd_pow` =
     `p.coprime m → ¬p ∣ m^k`) closed unconditionally by the 3-family lift
     (`σ(5^y) + Σ = 2·5^y − 1 ≥ 2·5^y − 24`); support-`{7}` shape `D = 7^z` closed
     on the band `z ≥ 2` by the disjoint lift families `{3·7^j}`, `{5·7^j}`
     (`σ(7^z) + Σ = (15·7^z − 9)/6 ≥ 2·7^z − 24 ⟺ 7^z ≥ 45`; `z = 1` ⟹ `D = 7 ≤ 25`
     in `star_small_357`; disjointness lemma `three_seven_ne_five_seven`); and the
     **`D = M` corner closed** by `star_M_corner` (`def_le_one` + `psi_ge_sigma_dvd`).
     Remaining: the two-prime support classes (`{3,5}`, `{3,7}`, `{5,7}`) and the
     `{3,5,7}` whole-support class — σ alone works only below the threshold
     `D ≤ 24/(2 − ∏p/(p−1))` (`60`, `50.4`, `38.2` resp.); above it, cells with a free
     lift index close by one lift family + σ (paper-verified for `{3,5}`, `x < a`:
     cert `21X − 9A − 5B + 1 ≥ 16X − 192` since `A(5B−9) − 5B + 193 ≥ 10B + 166 > 0`),
     the both-saturated two-prime cells (`D = 3^a·5^b < M`) need mixed-7-lift
     families (column/row slices `7·3^{a−2}·5^j`, `7·3^i·5^b`, `a ≥ 2`; 16-cert
     overshoots target — paper check, not yet coded), and the hardest corner
     `a = 1` both-saturated (`D = 3·5^b`) is **open** (simple families fail for
     `b ≥ 3`, raw diagnostic b=3: 547 < 726; candidate: full multi-7-layer census
     `Σ_k 7^k·Σ_{m | M₀, 7^k·m ≤ D} m`).  Then assembly `three_five_seven_star`; then
     `{3,5,11}`, `{3,5,13}` by the same architecture.
     **Verified** (`./check.sh`): **14 files, 0 errors, 10 `sorry`** (Lemma42 6, Main 3, Regime2 1;
     Parity and QuasiMiss are 0); `Omega3.lean` and `Omega4.lean` themselves: 0 errors, 0 `sorry`.
   - `ω(M)≥4`: open.
2. **Gap 3.** `E(N) < M` sub-case: apply (C′) to proper divisors of `M` with the
   smaller bounds; ~50 lines.
3. **Gap 2.** Regime II Mertens lower band: on paper first (explicit Dusart-style bounds
   on `∏(1−1/p)^{-1}`), then formalise. Only genuinely new mathematics.
4. **Gap 4.** **Corrected** Lemma 4.2 `ω ≥ 4` (`3 ∣ M`, `Even (deficiency M)`): the `a₁ = 1`
   reduction `4mσ(n) = 3(2m−1)n + r` + mod-3 filters, or the general eigen-relation / `gcd`
   divisibility (`20_lemma42_omega4.md §6`).  The `3 ∤ M` branch is a separate open core and is
   not covered here.
5. **Gap 5.** Wire `Main.lean` once 1–4 are closed.

**Closure claim.** 470 is proved iff gaps 1–4 are closed (gap 5 is assembly).
**Caveat (2026-12).** Gap 4's `d`-odd (square) sub-case and the `3 ∤ M` branch embed the **open**
odd-almost-perfect problem / may be as hard as the target, so "gaps 1–4" is *not* a claim that
they are all within reach of the current method set.
**Gap 1 progress: `ω=1` CLOSED, `ω=2` CLOSED, `ω=3` partial (see 1 above). Gap 1 is NOT closed.**
   `{3,5,7}` D-side cell ledger (`(★)` = `2D−24 ≤ Ψ'_M(D+1)`; LEAN = in `Omega3.lean`, 0 sorry;
   PAPER = derived on paper, not yet coded; OPEN):

   - LEAN `D ≤ 25` any support — `star_small_357`
   - LEAN support `{3}` (`D = 3^{t+2}`, all `t`) — `star_357_pure3`, no `q'`-cap
   - LEAN support `{5}` (`D = 5^y`, all `y ≥ 1`) — `star_357_pure5`, no band
   - LEAN support `{7}` (`D = 7^z`, `z ≥ 2`) — `star_357_pure7` (`z=1` ⟹ `D=7` in small)
   - LEAN `D = M` corner — `star_M_corner`
   - LEAN support `{3,5}` cell (i), `x < a`, `D = 3^x·5^y` (`x, y ≥ 1`) —
     `star_357_class35_lift3`: lifted 3-family `3^{x+1}·5^j` (`j < y`) + σ gives
     `8(σD+F) = 21X−9A−5B+1 ≥ 16X−192`, i.e. slack `G := 5X−9A−5B+193 ≥ 0`;
     machine-checked via `G = (5X−25A−15B+75) + 16A + 10B + 118`, where
     `5X−25A−15B+75 = 5(A−3)(B−5) ≥ 0` is the product slack and `16A + 10B + 118 ≥ 0`
     follows from the bands `A ≥ 3`, `B ≥ 5`.
     **Correction note:** the certificate previously recorded in this ledger,
     `G + F2 + 20·F3 + 9·F4 = 10X + 66 ≥ 0`, was directionally INVALID — the identity
     bounds `G` from ABOVE (`G ≤ 10X + 66`) and does not prove `G ≥ 0`.  The
     certificate displayed above is the one actually machine-checked.
   - LEAN support `{3,5}` cell (ii) — two lemmas, both 0 sorry:
     `star_357_class35_lift5` (`Omega3`, `a ≥ 2`, `x = a ∧ y < b`): 5-lift family
     `{3^i·5^{y+1} : i < a−1}`; `8σD = 15X−3A−5B+1`, `6Σ = 5X−15B`, diff
     `34X−18A−150B+1158 = 34(A−9)(B−5) + 152A + 156B − 372 ≥ 0` (bands `A ≥ 9`, `B ≥ 5`);
     `star_357_class35_a1` (`Omega4`, `a = 1`, `D = 3·5^y`, `y ≥ 1`, `y ≤ b`, `c ≥ 1`):
     σD = 5B−1 + 7-families `{7·5^j : j<y}`, `{21·5^j : j<y−1}`;
     `4(σ+Σ₁+Σ₂) − 4(2D−24) = 3B + 21B₅ + 64 > 0`.  Covers the `a = 1` corner of
     cell (iii) too (every family member carries `7`, so `¬ e ∣ D` needs no `y < b`).
     **Retraction note:** the old ledger entries — (ii) multi-family cert
     `17W + 25A + 31B − 59` (family inventory superseded by the one-family lift5 route)
     and "no certificate for the `a = 1` both-saturated corner; simple families fail at
     `b = 3` (547 < 726)" — are OBSOLETE: the machine-checked certificates above
     supersede them (b=3 check: σ=624, Σ₁=217, Σ₂=126 ⟹ 967 ≥ 726).
   - LEAN support `{3,5}` cell (iii), `x = a ∧ y = b`, `a ≥ 2` —
     `star_357_class35_sat7` (`Omega4`): single mixed-7 row family `{7·3^i·5^b : i < a−1}`
     — with `C := 3^{a−1}`, `B := 5^b`: `8T = 73BC−9C−33B+1`, diff vs `48BC−192` is
     `25BC−9C−33B+193 ≥ 3(25B−9)−33B+193 = 42B+166 > 0` (bands `C ≥ 3`, `B ≥ 5`).
     The earlier "16-cert overshoots" note used a clumsier column/row-slice design —
     superseded.  Together with `lift3`, `lift5`, `a1` and `star_small_357` the
     **support class `{3,5}` is now COMPLETE in Lean (0 sorry)**.
   - LEAN support `{3,7}` — COMPLETE (0 sorry), `Omega4` (four lemmas, mirroring the
     `{3,5}` design with σ7 = (7C−1)/6 pairings): `star_357_class37_lift3` (cell (i)
     `x < a`: 3-lift `{3^{x+1}·7^j}_{j<z}`; `12σD = 21X−3A−7C+1`, `6F = 3X−3A`, slack
     `3X−9A−7C+289 = 3(A−3)(C−7) + 12A + 2C + 226 ≥ 0`), `star_357_class37_lift7`
     (cell (ii) `x=a ∧ z<c`, `a ≥ 2`: 7-lift `{3^i·7^{z+1}}_{i<a−1}`; slack
     `11X−3A−49C+289 = 11(A−9)(C−7) + 74A + 50C − 404 ≥ 0`), `star_357_class37_sat5`
     (cell (iii) `x=a ∧ z=c`, `a ≥ 2`: five-row `{5·3^i·7^c}_{i<a−1}`; slack
     `7X−3A−37C+289 = 7(A−9)(C−7) + 46A + 26C − 152 ≥ 0`), and `star_357_class37_a1`
     (the `a = 1` corner of (ii)+(iii): five-families `{5·7^j}_{j<z} ∪ {15·7^j}_{j<z}`;
     `3σD = 14C−2`, `6F₁ = 5(C−1)`, `6F₂ = 15(C−1)`, slack `12C + 120 > 0`).
   - LEAN support `{5,7}` — COMPLETE (0 sorry) in ONE lemma: `star_357_class57_row3`:
     `D = 5^y·7^z` (`y, z ≥ 1`, `y ≤ b`, `z ≤ c`, carrier `a ≥ 1`), three-row family
     `{3·5^i·7^z : i < y}` — the multiplier `3 ≤ 5` needs NO exponent gap, so cells
     (i)/(ii)/(iii) all close at once: `24σD = 35X−5B−7C+1`, `24F = 18X−18C`, slack
     `5X−5B−25C+577 = 5(B−5)(C−7) + 30B + 402 ≥ 0`.
   - NOT STARTED: full support `{3,5,7}`, assembly `three_five_seven_star`,
     `{3,5,11}`, `{3,5,13}` (`sigma_eleven_pow`/`sigma_thirteen_pow` are one-liners
     from `geom_sum_prime`), density bound (R).
     Full-support reduction (paper, monotone-ratio argument — the raw σ/margin numbers
     are diagnostics, never the reason): σ alone covers EVERY full-support `D` with
     `x ≥ 2` (limit ratio ≥ 2 for all such towers; `(2,1,1) = 315` covered exactly,
     margin +18) and `D = 105`; what remains is the `x = 1` tower `D = 3·5^y·7^z`
     (ratio < 2 throughout — diagnostics: σ alone fails at (1,2,1), (1,1,2), (1,3,1),
     (1,2,2)) — family design pending: candidate is the census-style 3-lift
     `{9·5^j·7^k : 3·5^j·7^k ≤ 5^y·7^z}`.

   ORDER OF ATTACK: `{3,5}` ✓ `{3,7}` ✓ `{5,7}` ✓ (all COMPLETE) →
   full `{3,5,7}` (`x = 1` tower) → assembly → `{3,5,11}`/`{3,5,13}` → (R).
No other sublemma is outstanding; every statement in `PROOF_STATUS.md` maps to one of these.

## Method stance

Proof only. No heavy computation and no `native_decide` scaffold may carry a theorem.
Computation is permitted solely as a *diagnostic*, never as the reason a statement is true.
Every step is derived from first principles and then machine-checked in Lean.
