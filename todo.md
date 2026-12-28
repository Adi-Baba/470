# Erdős #470 — TODO (no odd weird numbers)

**Timestamped status record — 2026-12-27 02:53 IST (Aditya Kumar).** Recorded at the author's
request as a dated priority record for this proof effort: as of this timestamp, the Lean proof
of Erdős Problem 470 in this repository has (a) a compiled conditional capstone
(`w14_no_odd_weird_of_H5'` / `w14_no_odd_weird_of_all`, build 8765 jobs, git HEAD at recording),
(b) **H1 (BaseEnum) and H10 (FamCond) fully proved unconditionally** (`w14_w8BaseEnum`,
`w14_w8FamCond`), and (c) every remaining hypothesis reduced to named residuals under active
sequential closure (H2 current target). 470 itself is **not yet unconditionally proved** at
this timestamp; no claim is made here beyond this dated record of the work and its commits.
*(Updated same day: build 8779; H2 modulo 5 Props — ExactSumCore (false as stated, restate),
MidCheckerA/B, Delta1QD, DeltaWindowQ; Phase 7 analytic attack in progress.)*

> **Historical wave logs below.** Entries after this header are dated research logs. Individual
> entries contain claims that were later corrected, retracted, or superseded (see
> `research/SCRATCH_wave10/audit_analysis.md`, `audit_lean.md`, `audit_docs.md` for the
> itemized tables). The canonical current status is the timestamped block at the top of this
> file; do not cite superseded in-entry claims as current.

**Status (latest, 2026-12) — SUPERSEDED by the timestamped block above; retained for the record.** The reduction chain is complete in *structure* (Main Lemma ⇒ no odd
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

## Wave-1 swarm log (2026-12-26, AGENT-METHODOLOGY protocol; scratch in /tmp/opencode/, debate470.md)

- Agent #11 (literature): Stewart criterion needs p₁=2 (mismatch for odd M); odd almost-perfect
  still OPEN, no Pollack nonexistence paper; Ford/Maier–Tenenbaum/Hooley mismatch gaps A/B′.
  ONE exact fit: Tenenbaum max-ratio identity max d_{i+1}/d_i = max_j p_j/∏_{i<j}p_i^α_i.
  Manuscript k≥21 claim refuted (Fang 2022 finite <10²¹; Liddy–Riedl ω≥6).
- Agent #06 (Lean, INTEGRATED): `lean/Erdos470/CentreBridge.lean` — enumOfFinset bridge
  Sumset.complete→properDivisors, GrowthCond/LateDoubling, centre_of_seed_and_growth (+variants)
  = centre modulo named seed/growth/size hypotheses. CORRECTION proved: late doubling + seed
  does NOT imply growth (`lateDoubling_not_implies_growth`, a_m=2^m). 19 thms, axioms standard-3.
  Build 3015 jobs. Remaining: seed + Ψ_M(D)≥2D+A−1 growth + size, on E≥M branch.
- Agent #10 (reduction): (R)+centre do NOT imply Main Lemma. Minimal targets T1–T9
  (/tmp/opencode/swarm470_10_reduction.md): T1 (R★) → T2 Regime-I assembly (incl. NEW (R≥)
  for D≥q steps; M=315,q=103 slack evidence) → L1; T3 corrected centre → L7; T4 Regime-II
  E<M; T5+T6+T7+T8+T0 tiny leaves. Only `lemma42_re`+corollary_3_3 invoked downstream (18 §5).
- CORRECTION (from #10, coordinator-rerun VERIFIED): `centre_hypothesis` as previously stated
  FALSE — admissible Regime-II pair with E<M exists (353 primes ≥29, q=2999, exact rationals;
  then cap−dq truncates to 0 but 2∉Σ(M)). Statement now carries `hE : dnat M * q ≤ cap M`
  (E≥M branch); E<M is target T4. Build 3015 jobs, still 10 sorry.
- Agent #03 (Lean, INTEGRATED): `lean/Erdos470/Slack.lean` — slack M D (ℤ), ConsecutiveDivisors,
  gFun (ℚ); slack recursion, first-failure lemma, (★)⟺(M:ℚ)·g(M/D)≥d−24 equivalence
  (`mul_gFun_eq`), g≥0 for y≤11 (odd M). 18 thms, axioms standard-3. Build 3016 jobs.
  Remaining for (R): quantitative M·g(y)≥d−24 for y>11, d>24 (dip budget vs slack).
- Agent #01 (math): **(R) under p_min≤23 is FALSE** (coordinator-rerun exact): squarefree
  M=∏{3,29,…,163}, q=167, slack(29)=−1; second family slack(101)=−53. `inventoryClaim`
  refuted by same pair (annotated in Contradiction.lean; PROOF_STATUS correction C5 added).
  Proved components: D=29-failure classification (v₃=1, no prime 5..23), Tenenbaum max-ratio
  identity (full proof) — tail-localisation REFUTED (n=6,12,87). §1.2a margin qM/3 false
  (min 2). Corrected Regime-I targets: (R_max) p_max≤23 + (Rmid) q≤e<M + (Rdef) deferral
  (verified 275 pairs <2·10⁵, min margin+24−deferred ≥5; unproved generally). Build 3016 jobs.
- Agent #07 (Lemma42 math, INTEGRATED): `lean/Erdos470/MasterEq.lean` — general-a master
  equation Ks=Cn+2r (`master_general_int`), gcd(C,K)=2·3^{min(v₃m,a)}gcd(σ(3^a),2m−1)∣2r
  (`gcdCK_dvd_two_r`), RE filters (`re_sigma_not_dvd`: 3∤σ(n) a priori, `re_small_cases`),
  index bounds I(n)<18/13 (a≥2), <27/20 (a≥3), support exclusions S1–S6. Axioms standard-3.
  CORRECTION: `lemma42_re` as stated FALSE (missing 3≤m; M=21,m=1,r=11 and M=1971,m=2,r=7,
  coordinator-verified) — hypothesis `hm3 : 3 ≤ m` added in Lemma42.lean. FLAG: 19 §5.5 identity
  false (M=315,m=52,r=3); a=2,ω(n)=2 repaired by #07 App.A (292-combo exact check, 0 solutions),
  so §1.6 "ω≤3 proved on paper" is weakened for that cell pending a parametric proof.
  Build 3017 jobs. Remaining (RE route): a=1,ω(n)≥4 (β-subgoals, RE needs only r0∉{1,5,7,11});
  a=2,ω(n)≥3; a≥3,ω(n)≥2.
- Agent #09 (Lean, INTEGRATED): `lean/Erdos470/BetaA1.lean` — beta_one/beta_five for ω(n)≤2
  (no base condition needed there), `beta_one_imp_odd` (β=1 forces n odd; the notes'
  σ(n)≥n+1 argument is invalid and rests on retracted Tool 5.0), `three_pow_dvd_master`,
  conditional a₁ theorems (`lemma42_a1_conditional_four`, `a1_re_thirteen_conditional`).
  14 thms, axioms standard-3. Build 3018 jobs. Remaining: beta_one/beta_five for ω≥3, r0_large.
- Agent #08 (computation): **corrected Lemma 4.2 false without q-prime** (verified above, C6):
  M=3²·5²·11²·245023, m=32, r=7. Lean statements corrected (+hq prime). Open target is now the
  q-prime variant; proofs must use primality of 2m−1. Finite evidence: 0 hits M≤10⁹;
- Agent #04 (centre math, INTEGRATED `lean/Erdos470/CentreNecessity.lean`, build 3019):
  Sumset.complete PROVED inapplicable in Regime II for every seed index (growth fails i₀=0,1;
  seed impossible i₀≥2) — CentreBridge complete-route hypotheses are unsatisfiable there;
  viable route = Theorem R (prime-batch seed + Ψ*-growth Ψ_M(D)+tail(D)≥D+2A−1 via extend;
  Ψ_M(D)≥2D+A−1 alone false, sparse Ψ(899)=61). Tied late doubling FALSE on sparse families
  (arbitrarily late bad terms). Segment theorem: admissible M with pmin≥B exists ∀B; forcing
  is reciprocal squeeze Σp⁻¹≈ln2 (pmax≥673, Σp≥37461). Size A≤dq ⟸ A≤pmax. centre_hypothesis
  corrected again (+ht: 29≤cap−dq; compiled centre_A_ge_29/no_centre_of_E_lt_M, axioms ok).
  Remaining centre gaps: batch-seed lemma (A≤pmax), Ψ*-middle subrange, |t|<A leaf.
- Wave2 #06 (q-prime Lemma42_RE, INTEGRATED `lean/Erdos470/Qprime.lean`, build 3021):
  subcell a=3,ω(n)=2 proved (no r∈{1,5,7,11}; 524 exact combos, 0 solutions) + uniform Lean
  components: m≡1 mod3 under RE+q-prime (excludes #08 m=32), gcd(σ(u),2m−1)∣r dichotomy
  q∣σ(u)⇒(m,r,q)=(4,7,7), Case-B bound 4m≤3^(a+1)+1, extinct a≤4. 15 thms axioms ok.
  Remaining W-D: a=1 ω≥4; a=2 ω≥3; a≥3 ω≥3; a≥4 ω=2 stubborn families (mod filters provably
  insufficient there).
- Wave2 #04 (Rmid, INTEGRATED `lean/Erdos470/Rmid.lean`, build 3021): exact decomposition
  Ψ_{Mq}(e+1)=Ψ_M(e+1)+qΨ_M(e/q+1) ⟺ (Rmid)⟺slack_{Mq}(e)≥0; predecessor propagation
  slack_{Mq}(s)+2s−e≤slack_{Mq}(e); subcases e≤25, slack_M(e)≥0, q≤e<2q∧e≤q+25; repaired
  §1.2a margin identity. Gap reduced to BASE (first divisor e₀≥q) + JUMP (consecutive steps
  s≥q). Computation: propagation residual 0/80,726; σ-local bounds insufficient (5851 fails).
- Wave2 #05 (centre seed, INTEGRATED `lean/Erdos470/BatchSeed.lean`, build 3022): Theorem-R
  batch engine `extend_list` (order-free, no Sumset.complete), `psi_ge_one_add_prime_sum`,
  j-fold Ψ* lemma (math). Sharp negatives: ω≥149 (not 150) for pmin=29; NO bound A≤F(pmin)
  (p₂ arbitrary; A≥p₂−2, A≥Gσ). Remaining centre gaps: (E) seed emergence A≤4Gσ after σ-gap,
  (MID) Ψ*-middle, (BND) t≥A window (ht:29≤t insufficient). Axioms ok.
- Wave2 #03 (R_max, INTEGRATED `lean/Erdos470/Rmax.lean`, build 3024): first-failure structure
  (odd composite ≥33, jump 2D′<D, cofactor p≤23) + σ-slices 33/35/39/45; refined truncation
  relaxation (cap exponents at p^k≤D): min relaxed slack 30 over all odd composite 23-smooth
  D≤200000 (coordinator rerun; direct-loop PASS at worst D=8925). Residual: D>200000.
  Tenenbaum route caveated dead (no pair localisation).
- Wave2 skeptic chair (INTEGRATED `lean/Erdos470/Vacuity.lean`, build 3024): CentreBridge
  seed+growth PROVED vacuous in Regime II (`seed_growth_vacuous`, axioms ok); Ψ/doubling
  variants also dead; Slack doubling lemma vacuous for odd M. CORRECTION: `tiny_pair_excess`
  FALSE as stated — q=2 family M=3p gives E=12 (M=15: σ24,d6,E12; coordinator-verified);
  statement now carries `hqodd : Odd q`. Searches: (R_max) sup-I exclusion 0 potentials D≤10⁶;
  (Rmid) min 31; centre at largest q size ok ~400 digits but ht-only form plausibly false
  (t∈[29,Amin)); q-prime divisor-trick 0 targets (2401 cores ≤5·10⁷ + 60k random).
- Wave2 #07 (T4, INTEGRATED `lean/Erdos470/T4.lean`, build 3025): E<M leaf reduced modulo
  interval-only centre H to two micro-leaves: T4-tiny (E<A; iff E or E−1 is a prime-divisor
  subset sum given A≤841<q) and T4-d1top (d=1, odd-almost-perfect-adjacent). Zone-1/mixed
  lemmas Lean-compiled; TopRes-small eliminated for A≤4.4·10¹⁶ (ω≥19 ⇒ M≥P19, coordinator
  rerun of threshold computation PASS). 27/27 constructed pairs: 26 ZONE1 + 1 TOP-MIXED, 0 tiny.
- Agent #02 (computation, coordinator-verified): (Rdef) FALSE in general (min −744 instance
  independently recomputed; −18 at least-admissible q) — deferral route dead. (Rmid) holds
  tested (min 31, 2,018,058 instances). (R_max) p_max≤23: no counterexample (exhaustive
  M<5·10⁶ min slack 18; DFS M≤10¹⁸ min composite slack 48). §1.2a margin: tested min exactly 2.
  D=29 failure classification confirmed (v₃=1 ∧ no prime 5..23).
- Agent #05 (computation, rerun output identical): startup-divisibility conjecture REFUTED
  (admissible families missing all primes ≤97, pmin=101, ω=1352). centre false twice over
  without dq≤cap (already corrected). Restricted centre (E≥M, at q0) holds on 16 families:
  bootstrap 0 failures ≤10⁷, log10(dq/A)≥400. Ψ-startup failures = first 6–7 primes only
  (max failing D grows with pmin). Late-doubling failures ≤10⁷: only (1,pmin). ω≥150 necessary.
  r0_large/beta_* verified n≤10⁹ (0 hits); mod filters do NOT exclude the counterexample.

- W8 #06 (tiny PRES ω≥4, INTEGRATED `lean/Erdos470/Pres4.lean`, build 3177): **PRES6/PRES18
  ω=4 finite-support cases all proved impossible** (sound exact solver: abundancy propagation +
  gcd∣r cross-divisibility + v₃ budget + branching; PRES6 695 small-q supports + 248 large-q
  pairs + 1478 threshold + 1220 finite-q; PRES18 111+38). Residuals: tail families x≥211
  (10 PRES6 cores + (3,7,13)@19 PRES18) + (3,7,13,19) q≥10007 — bounded searches 0 hits.
  T7 square ω≤4 closed (88,979 runs). PRES-t: gcd∣t + mod-P congruences, ω≥123 for q≥31,
  segment search 0 candidates t<88. Lean cross lemmas axioms ok (coordinator rerun).
- WAVE-8 FREEZE (2026-12-26, commits 146759d/060039c/b7b25f4/9931286/4788796/db463da/111c0ed/
  f647d0e): build 3177 jobs, 70 modules, exactly 10 sorry. Wave-8 closures: (Rmid71-D) e≤10⁸,
  Fit27a/26b ∀D>47, H-bridge3 FALSE→Adaptive Top_{m+2}, GEND proved (≡odd-almost-perfect
  subcase remains), Lev DEAD, (Rmax71) trichotomy Lean modular F1/F2, Final capstone v2
  (11-hyp ledger), q-prime: (4,7,7) squarefree ω4-7 + nonsquarefree Templates A/B/C + ω8
  (7,13)-branch residual, pmin5 cells; PRES ω≤4 (tail ω=4 families + ω≥5 open).
  Wave-9 targets: centre seed Hseg-tiny (ℓ+1<Δ k-sum 2-density k≈10) + H-bridge3-gen/H-chain
  reformulation via Adaptive Top; (Rmid71-D) e>10⁸ gap ineq; Base47′/T2b GrowthN+BoundaryN;
  q-prime residuals (a1 nonsquarefree general, squarefree ω≥8 (7,13) node, β≥7m>100; a2rest
  m≥10/pmin≥11, a≥3ω≥3, (7,4)f≥2); tiny PRES tails + T7 tails + PRES-t; Lean F1/F2 discharge
  (cap-trichotomy finite checks formalization) + Final ledger reduction H1-H11.

- W10 #03 (Adaptive Top discharge, INTEGRATED `lean/Erdos470/PmaxInst.lean`, build 8741):
  Theorem P hypotheses NOT dischargeable for arbitrary admissible M as hoped — Nagura
  sequential thresholds over seg29, m=35 isolates: intended-admissible support with NO
  decomposition satisfying (C)∧(H-corebig), d(seg29)≈10^397 ⇒ wave9 §4 implication is
  m=1-only. Corrected dichotomy: m=1+σ-gap⇒d=1 (GEND proved W8#02); m=1+product-gap⇒
  d∈{1,2,3}; all-G product-gap⇒d<5m+2. Proved: Extension Lemma (chain breaks only k=2),
  Lemma T localisation (thresh-1 ∀j≥m+2 conditional (C)+(Hmass)), (H-Acap) modulo emergence
  A≤11p₁, (H-Σ) REFUTED (seg29+{2999} 77038<86971) → (H-ΣB), (H-E2jump) via small-a lemma
  exact 176 segments. Lean Pmax instantiation (centre_of_propagated_Pmax_J, axioms ok).
- W10 #05 (q-prime a≥2 rest, INTEGRATED `lean/Erdos470/L42A2Rest2.lean`, build 8740):
  dichotomy restated (general-a conditional either/or; (B) m≥10 route invalid as briefed;
  ρ=0 excluded by re_small_cases ρ odd). **(7,4) e≥4,a≥6,f≥3 CLOSED** (key-E identity ⇒
  S=1,f=3 ⇒ (D−1)(K−1)=3ρ≤33 ⇒ 7^{e+1}≤68<7^5; Lean w905_*). f=2 reduced: parity S≥4 even,
  sandwich 7^{e+1},3^{a+1}≤l²−2l+34, min=1⇒l≤133 finite-checked (900 combos 0 solutions);
  residual f=2,l>133. (A) a=2ω≥5 NOT closed (correct-direction deficit insufficient; needs
  fixed-ω=5 generation + uniform ω≥6 tail); (C) gcdCK=2·gcd(σ(3^a),q)∈{2,2q} under 3∤m,
  no a-bound yet.

- W10 #01 (PRES ω=5 strip finish, math+computation snapshot 23:04): rem1 Bx solver COMPLETE
  both kinds (pres6 93 units/488536 checks, pres18 92/486493, 0 hits/anomalies; validated vs
  brute + 300-case algebra selftest). Residual: 3 rem≥2 Bx branches/kind ((3,7,13,19) units
  154/169/208, Σπ(Qx)~1–2.4×10⁸ — rem2 solver strip-termination flaw caught+documented, NOT
  claimed; bounded-scan coverage only). Parallel driver still running background at snapshot
  (pres6 (3,7,11,29) 82/83 tasks; checkpoints persist in /tmp — RELOCATE to SCRATCH_wave10
  on resume). ω≥6: exact peel table (pres6 348 states/192 leaves, pres18 138/98, no P1=2
  resonances, worst Xmax 3830079), leaf solver Ic≤1.99 partial, bounded scan 0 hits.
- W10 #07-analytic (PRES session pivot): succ-swap proves exactly Δ_C-density (sharp in
  general); NEW obstruction: fixed-k residue skew (all elements≡a mod ℓ≥3 ⇒ k-sums≡ka ⇒
  gaps≥ℓ; verified primes≡1(3)≤200,k=8 all sums≡2(3) gap6) — E2-type equidistribution
  NECESSARY, multiplicity counting alone insufficient. Hseg-mid∞ stands mod E1/E2 (residual:
  effective constants/G₀ + residue-skewed segments). Hpre-scale reduced: succ-swap gives
  ℓ(S)≳c(θ)ΣS−Δ_S, hover/budget at θ=0.389 bottleneck = same E1/E2 equidistribution for
  prefix sums. No elementary closure; obstruction stated exactly. Report in SCRATCH_wave10/.

## Wave-12 log (2026-12-26, continuation; compute discipline: ≤1 heavy core, persistent scratch)

- W12 #02 (residue-skewed emergence, INTEGRATED `lean/Erdos470/ResidueCore.lean`, build 8745):
  **Theorem D (all ℓ≥3):** all support primes in one narrow skewed segment [G,H]
  (5H+1<6G, 6H+1<7G, t≥14) ⟹ B1(H)={1}∪C, 6-sum range residue-isolated (j=6 only,
  residues {6a,6a+1}) ⟹ hole near M₆ in every centred interval with A≤pmax: A*>pmax provably.
  But I(M)≤e^{0.086}<1.10 by counting (t≤0.151G/ℓ+1 + squeeze) ⟹ inadmissible; squeeze forces
  prefix reciprocal mass ≥0.553 (ℓ=3). **Theorem E (completed segment):** Lemma U + bound (i)
  Δ*≤G unconditional ⇒ wave11 A′ at k₀=1 reduces to datum L₀≥G−1 + size A₀≤H−G; exchange
  lemma reduces datum to initial-segment finite checks. Exact computations (bitset DP
  cross-validated): pure ≡1(3)/≡1,2(5) first-149/200: A*=302/1192/768≤pmax (inadmissible
  controls I_sup<1.52); segment-only G=50021,t=345: A*=2,172,519=37.8·pmax (Thm D witness);
  exactly admissible completed family (full prefix 29..937 + 149 primes ≡1(3) in
  [20011,23029], I=1.9999132474 exact, q=23039): A₀*=88, Δ*=20011≤L₀+1 (margin ×770),
  A_new=20099≤pmax, full A*=88; pure ≡1(3) crossing family (pmax=1380889 admissible):
  A*≤302 via all-fit divisor propagation. Lean arithmetic cores only (hole_near_top3,
  hole_in_centered, datum_of_L0, anew_le — axioms ok, coordinator compile EXIT0).
  Residual: closed-form datum L₀≥G−1 arbitrary prefixes (R1), wide segments unchanged.

## Wave-11 log (2026-12-26, continuation; compute discipline: ≤1 heavy core, persistent scratch)

- W11 skeptic #09 (coordinator rerun hpre2 PASS): H11 powerful hunt complete-in-box
  (ω=4,5, N≤10¹², I∈(2,2.2]: 2241 candidates, 0 hits); residue emergence no A*>pmax (exact
  A* at X=pmax/10⁶ all skewed families + 5 admissible tuned A*=88≤pmax); GrowthM box complete
  (1169 feasible M, 24280 evals, 0 hits, tightest slack 106@(1125,7,375) A=24);
  **Hpre HIT (prime-only reading only):** sparse-gap prefixes X=10000 (W=153314) + X=50000
  (W=3680594): centred-ℓ=0<2152 under S={1}∪primes convention (bitset exact, rerun PASS);
  ℓ_max survives (2588/17087) and B1(P0) reading NO hit (A*=88, ℓ=1458012/6376132).
  COORDINATOR RULING: operative Hpre-scale is B1-divisor form (wave11#03 v2 + wave12#02
  Theorem E datum Δ*≤L0+1) — stands; prime-only centred-ℓ statement false for sparse
  prefixes (already superseded, cf. wave10#02 residue obstruction). No action needed.
- W11 #02 (residue-skewed seed, INTEGRATED `lean/Erdos470/ResidueCore.lean`, build 8745):
  **Theorem D (all ℓ≥3):** narrow skewed segment [G,H] (5H+1<6G, 6H+1<7G, t≥14) ⟹
  B1(H)={1}∪C, 6-sum residue-isolated ({6a,6a+1}) ⟹ hole in every centred interval A≤pmax:
  A*>pmax provably — but I(M)≤e^{0.086}<1.10 ⟹ inadmissible; squeeze forces prefix mass
  ≥0.553 (ℓ=3). **Theorem E (completed segment):** Lemma U + bound (i) Δ*≤G unconditional ⇒
  wave11 A′ at k₀=1 reduces to datum L₀≥G−1 + size A₀≤H−G; exchange lemma ⇒ datum reduces to
  initial-segment finite checks. Exact: pure ≡1(3)/≡1,2(5) first-149/200 A*=302/1192/768≤pmax
  (inadmissible controls I_sup<1.52); segment-only G=50021,t=345: A*=2172519=37.8·pmax (Thm D
  witness); admissible completed family (prefix 29..937 + 149 primes ≡1(3) in [20011,23029],
  I=1.9999132474 exact, q=23039): A₀*=88, Δ*=20011≤L₀+1 (×770), A_new=20099≤pmax, full A*=88;
  pure ≡1(3) crossing (pmax=1380889 admissible): A*≤302. Lean arithmetic cores only
  (hole_near_top3, hole_in_centered, datum_of_L0, anew_le — coordinator compile EXIT0 +
  axiom spot-checks). Residual: closed-form datum L₀≥G−1 arbitrary prefixes (R1).
- W11 #04 (GrowthM assembly, INTEGRATED `lean/Erdos470/GrowthM2.lean`, build 8744): below-q
  GrowthM DISCHARGED from 4 corrected Props (w8F1/w8F2/w9LiftCorr/w9StepCorr) + admissibility
  + Base47′ mass (w11_growthM_below_q_of_T2a; D≤47 batch mass, 47<D<q via
  w9_Rmax71_forall_corr + slack_ge_iff_Psi_ge). Exceptional A=27/26: slack71 short by 2A−48;
  transfer w11_slackM_below_q_of_slackMq (Fit77/75 ⟹ exc slack). Large range q≤D<M: NOT
  implied by Rmid71* (qΨ′ term double-counted in w904 decomp) — residual hlargeSlack
  (Ψ′-alone/direct71 form) via w112Direct71Large (>1081 incl >1e8 gap, wave8#01 form) +
  w112Direct71Cap (T0, q≤D≤1081; Cap276 needs D<q). Full assembly w11_growthM_of_T2a_direct +
  w11_growthN_of_T2a_direct plug into w904 verbatim. Compile catch: generalised Ψ′ hyp needs
  2D+2A≤Ψ′+1 (D+2A form short by D). 12 thms axioms ok (coordinator rerun EXIT0 niced).

- W11 #05b (q-prime a=1 three-prime strip, INTEGRATED into `lean/Erdos470/ThreeStrip.lean`
  appended theorems, build 8748): Pattern 19 (nonsquares=three largest primes, ω=6) CLOSED
  (δ(prefix)>0 removes C2; prime-5 enumeration 2670 tuples — 1099 A-finite excluded outright,
  remaining 1,521,371 pair tuples decided by exact §3 solver 0 solutions/boundaries; Lean
  three-prime strip identities compiled EXIT0 + axioms ok). General ≥3-nonsquare remains
  open (obstruction: near-boundary gap −3.5×10⁻⁹, tail primes ~10⁸, core exponents unbounded
  by window alone — finish must be core₄+hyperbola per core, not yet run). Transplant note:
  scratch file self-imported Erdos470.ThreeStrip (extension design); restored HEAD original +
  appended 4 new theorems (a4477_three_prime_mod_strip/iter/pow_dvd/prod), build green.
- W11 #08 (F2 plug, INTEGRATED `lean/Erdos470/F2Plug.lean`, build 8748): w8F2 discharged
  unconditionally (forms identical Pi-type to w11_f2_recursion, direct application);
  headline w12_Rmax71_forall plugs into w9_Rmax71_forall_corr ⇒ Rmax71 modulo only w8F1 +
  w9LiftCorr + w9StepCorr (F2 debt closed). Literal w8_Rmax71_forall also proved (its
  Lift/Step Props false per F1F2 §1-2, flagged). 6 thms axioms ok.
- W11 #05 (q-prime a=1 ≥3 nonsquare, INTEGRATED `lean/Erdos470/ThreeStrip.lean`, build 8743):
  ω=6 exactly-three-nonsquare NOT closed — obstruction quantified: near-boundary subset limit
  (5²,19³,367^sup,29179^sq) gap −2075/586006292208≈−3.5×10⁻⁹ to 21/16 (66 primes gap<10⁻⁶);
  tail primes ~10⁸, core exponents α₁₉,α₃₆₇ unbounded by window alone — prime-to-p₆ DFS
  explodes; finish must be core₄+hyperbola divisor per core (Template F (S)/(X) reconstruction),
  not yet run. Proved: generalised two-prime strip arbitrary tail exponents b,c≥1 (Lean,
  axioms ok), mod-strip s∣16σ(C)−7, s≤16σ(C)−7 ∀three largest prime powers, fixed-prime-tuple
  exponent theorem + exact solver (0 solutions in window tuples ≤61). Load discipline kept
  (only sub-second probes until load<3.5).
- W11 #04 (GrowthM assembly, INTEGRATED `lean/Erdos470/GrowthM2.lean`, build 8744): below-q
  GrowthM DISCHARGED from 4 corrected Props (w8F1/w8F2/w9LiftCorr/w9StepCorr) + admissibility
  + Base47′ mass (w11_growthM_below_q_of_T2a; D≤47 batch mass, 47<D<q via
  w9_Rmax71_forall_corr + slack_ge_iff_Psi_ge). Large range q≤D<M: NOT implied by Rmid71*
  (qΨ' term double-counted in w904 decomp) — residual hlargeSlack (Ψ′-alone/direct71 form)
  via new explicit hyps w112Direct71Large (>1081 incl >1e8 gap, wave8#01 form) +
  w112Direct71Cap (T0, q≤D≤1081; Cap276 needs D<q). Exceptional A=27/26: slack71 short by
  2A−48, transfer w11_slackM_below_q_of_slackMq (Fit77/75 ⟹ exc slack). Full assembly
  w11_growthM_of_T2a_direct + w11_growthN_of_T2a_direct plug into w904 verbatim. Caught at
  compile: generalised Ψ′ hyp needs 2D+2A≤Ψ′+1 (D+2A form short by D). 12 thms axioms ok.
- W11 #02 (residue-skewed seed, math; Lean UNCOMPILED parse error Σ binder): residue skew does
  NOT obstruct emergence via mixed-k union coverage; singleton σ-gap segment is exact boundary.
  Lemma U (union over k gaps≤Δ* unconditional via exists_kSum_Ioc; level gaps≤G pairing,
  ≤G−k(H−G)+Δ_Ck²); Theorem A′ (shift-chain emergence Anew=A0+m_{k0}≤pmax under datum
  Δ*≤L0+1+size; corollaries A1 k0=1 σ(U) close G, A2 overlap regime); Theorem B (mass
  propagation to B1(pmax), t≥4 suffices; narrow B1(H)=S⊎C exact); Theorem C (singleton
  {H>σ(U)+1}: gap⇒A*>pmax counterexample under weak admissibility, intended q>pmax forces
  d_U=1 by GEND ⇒ reduces to odd-almost-perfect). Residuals: Hpre-scale (W11#03), Δ*≤L0+1 in
  AP datum, per-family size A0+s0≤pmax. Lean glue uncompiled (Σ token parse error line34).
- W12 #01 (powerful ω≥4 H11, INTEGRATED `lean/Erdos470/Powerful4.lean`, build 8747):
  **ω=4 divisor-minimal case CLOSED** (modulo verified exact computation): necessary conditions
  (M6) F2(S∖p)(1+1/p)<2, (M7) 2(p−1)/p<P_{S∖p}<2p/(p+1) ∀p + exponent-finiteness per support
  (compactness); ω=4 lock triples (3,5,r≤29)/(3,7,r≤13) → 8 triples (145 supports, 126
  M7-feasible) → closure-distance caps certify all 126 → 64 minimal vectors all K=24 band-pp
  (slackmin≥106, E≥69490; verified exact rationals). Lean w12_window/triple_lock/f_lt_sup/f_ge
  (axioms ok, coordinator compile EXIT0). ω≥5 residuals: (R5-batch) p₁≥53 (necessarily ω≥443)/
  sparse-small-support — w8_bandK inapplicable; (R5-slack) pattern lemma; (R-smallE-pow) +
  (PRES6-pow)/(PRES18-pow) strip equations (e.g. 5^α(5σ(M)−8M)=σ(M)+24).
- W11 #06/sq9 (math, checkpointed): **exponent correction** — certified ω=9 (7,13) residual is
  **398,908 core6** (exponent r+4, not wave10's r+3/257,888 uncertified sublist; validator match
  exact). Exact per-core strip finish: 57,128/398,908 DONE, 0 solutions/0 partial (3 en-route
  partials closed incl. full D₀ factorisation). Remaining 341,780 cores ≈60 days at Python rate
  — needs faster finish (interval/Pollard batch solver or Lean strip+decide batches, wave-15).
  ω=10: certified 548,431 core6, no finish run. ω≥11: depth-46 formal chain satisfies all
  prefix-local conditions ⇒ no local termination; exact final-step hit required.
- W12 #02/FitExc (INTEGRATED `lean/Erdos470/FitExc.lean`, build 8752): core-divisor route —
  cores 51051∣M (βa)/2206413∣M (βb), slack transfer D<q, slices slack≥77/75 for 47<D≤276
  D|M D<q (finite decide; unrestricted DFS fails at D=49, core sums supply it), propagation,
  q≤64/29 corollaries. **H2 reduced to single residual Prop `w12StepCostFit`** (276<D ∨ q≤D
  Alternate route INTEGRATED `lean/Erdos470/FitExcAlt.lean` (build 8762): capped-276
  classification (8/6 patterns) + kernel-decided D≤276 slice in ALL branches (minima
  Ψ′−2D=94/120), thr-53/51 lift via w508 at C=−53/−51; residual `w12StepCost53`
  (D>276 step-cost + sharp excess ≥27/26, python grid minima 29694/694062).
  W14-D: `w12StepCost53` strictly weaker (slack domain 276<D only) ⇒ correct target;
  excess partially closed analytically (E≤26 impossible for βb q∈{5,7,13}, βa q=5 via
  δ_q vs Σa_p; remaining βa q≥19/βb q=29 reduce to bounded grid by face argument).
  Slack D>276 = wave8-G assembly (lift compiled-reduced; Δ-split residual open).
  incl q∣D≤276 + σ-excess ≥27/26; wave8#07 step-cost math). Axioms ok, coordinator EXIT0.
- W12 #03/FamSlack (INTEGRATED `lean/Erdos470/FamSlack.lean`, build 8752): pairing route —
  μ-dominance (every abundant powerful triple dominates (2,2,2)@7/(3,2,2)@11/(3,3,2)@13/
  (4,2,2)@13), excess E≥921≥24 FULL, D≤276 via Cap276 q=277 FULL, D>276 via M-truncation +
  pairing Ψ'_M(D)=σ(M)−M·T interface `w1203_slack71_of_I_T`. Finite/BIG profile checks exact
  (margins ≥629 finite, ≥916 all-d; thresholds Tglob (5,3,3)/(6,4,3)/(7,5,3)). Residual:
  in-kernel formalisation of finite profile list (156 profiles) feeding interface.
  Bracket route INTEGRATED `lean/Erdos470/FamSlackBracket.lean` (build 8753): compiled
  EXIT0 (coordinator-verified), axioms standard-3; `w12_famCond_of_bracket : w12Bracket →
  w8FamCond` (full-layer contrib lemma correcting the false single-prime w508 lift base);
  bracket verified exact in Python (64 level-patterns×3r, min slack 141/143/141).
  **CORRECTION + CLOSURE (wave14#06, INTEGRATED `lean/Erdos470/FamCondFull.lean`, build 8763):**
  `w12Bracket` as integrated is FALSE (missing `276<D`, `2≤a,b,c`; counterexample D=49,
  exhaustive 807/5103 fail all D≤276) ⇒ `w12_famCond_of_bracket` vacuous (doc-noted in file).
  Corrected `w14Bracket` proved (argmax-prime strict set — per-prime fails 85 patterns;
  kernel decide over ℕ/ℤ j-sum form, 4608 instances; ℚ-decide/Nat.log don't reduce).
  **`w14_w8FamCond : w8FamCond` UNCONDITIONAL** (axioms standard-3, coordinator EXIT0).
  H10 row CLOSED.
- W14 #02/F1prime (compiled EXIT0 agent-side, coordinator verify queued behind H1): accumulator
  DFS′ with w14DFS'_eq_w9DFS (full Bool equality), soundness + transports into w13 interfaces.
  Honest verdict: ~100× speedup REFUTED (worst-D 180s vs w9CheckD 196s; op-ratios 1.4–3×);
  full evaluation ≈25h kernel (>24h, chunked-certificate plan ≤25k-node chunks in md §7;
  w13GenB generator (a) recommended over literal list). Residual = one Bool
  `w14CheckGen' 100000000 = true` — PAUSED under no-expensive-computation directive.
- **H2 phase 1 DONE** (INTEGRATED `lean/Erdos470/StepCost53.lean`, build 8766, commit aaa63e3):
  `w15_excess_betaA/B` proved unconditionally (γ⁺ face-gap → caps → 64-tuple kernel grid;
  coordinator EXIT0 + axioms standard-3 ×9). Slack modulo decomposed residual
  `w15ResidualDecomp` (adopted over lumped w15SlackResidual — single-cofactor antecedent
  false): exact-sum trio + assembly proved; Δ≤0 partial (slack≥24−Δ_G), Δ=1⇒all-even
  valuations proved. OPEN in decomp: mid (276<D≤10⁸) clause, StepData existence core,
  Δ=1 square exclusion, full Δ≤0 77/75. Phase-3 attack relaunched.
- **H2 phase 3 DONE** (INTEGRATED `lean/Erdos470/StepCost53b.lean`, build 8767, commit 4001a55):
  StepData algebra assembled (discreteness+Δ-split+φ/h forms, norm_num certs (53,2202)/(51,2122);
  existence core remains named), Δ≤0 reduced to σ-window `w16DeltaWindow`, Δ=1 assembled modulo
  `w16Delta1SquareExclusion`, mid clause exact-form checkers A/B stated+sound (evaluation paused).
  Headline `w16_w8FitExc` modulo exactly 5 sub-Props (ExactSumLift, MidCheckerA/B,
  StepDataExistence, Delta1SquareExclusion, DeltaWindow). Phase-4 relaunched (DeltaWindow
  vacuity via Ihi<2 first).
- **H2 phase 4 DONE** (INTEGRATED `lean/Erdos470/StepCost53c.lean`, build 8768, commit 248425c):
  DeltaWindow q∤D vacuity PROVED in Lean (I(D)≤I(M)<2 monotonicity — Ihi shortcut invalid
  since I(Mq) can exceed 2); q∣D → `w17DeltaWindowQ` (python γ⁺ grid 512 combos: zero hits
  D>10⁸, sole small hit D′=1683 E=18 ⇒ D≤10⁸ part belongs to MidChecker). μ certificates (15)
  compiled; Δ=1 slack≥23 proved; ExactSum σ≥2D+53 case proved → `w17ExactSumLiftSmallSigma`;
  Mid frontier lemma proved (τ-sum bounds βa 85.7M/βb 600M, evaluation paused).
  Headline modulo 6 sub-Props. Phase-5 relaunched.
- **H2 phase 5 DONE (descoped grid)** (INTEGRATED `lean/Erdos470/StepCost53d.lean` caps +
  `StepCost53e.lean` rest, build 8770, commit 4eb869c): generic caps assembly proved
  (w18_cap_gen bound-52 transform, combo_false, window_false_of_thr — no grid generation);
  StepData two-step construction modulo `w18StepGap` (probe: gap ≥2.2× incl worst shapes
  βa 7⁸/βb 3¹⁰); Δ=1 q∤D vacuity PROVED (I-bound), q∣D → `w18Delta1QD`; ExactSumCore isolated
  + assembly proved. Headline modulo 6 Props (DeltaWindowQ, ExactSumCore, MidCheckerA/B,
  StepGap, Delta1QD). Corrected python (c₃ bug fixed): 512 combos = 437 thr≥1 + 52 cap<LB +
  23 grids, zero hits D>10⁸. Phase-6 relaunched.
- **Claim D CLOSED** (INTEGRATED `lean/Erdos470/WindowGrid0-7.lean`, build 8825): all 21 grid
  combos excluded analytically (Φ₅ B&B, 202 leaves, norm_num corner certs), `w17DeltaWindowQ`
  unconditional (coordinator EXIT0 per module + axioms std-3). **Claim A CLOSED** (StarFin):
  ★-FIN in-Lean (1741-case checker, 26 chunk decides PASS), CoreR unconditional.
  H2 remains modulo: six Checker′ tuple cores (§11 formalization dispatched) — CoreR &
  DeltaWindowQ now dischargeable in final assembly (dispatched). PDF regenerated (7pp),
  C++ demo fixed+verified honestly (commit 838bd96).
- **CoreR restated + FAM-APP proved** (INTEGRATED `lean/Erdos470/ExactSumFinal.lean` +
  `FamApp.lean`, build 8816, commit 224ee9c): native `w18ExactSumCoreR` (K=53 both β,
  D>276, supp antecedent; abstract form refuted for p>51051), ★ certificate PASS external
  (1741 cases, 0 failures, min margin 615/319), FAM-APP assembly proved. Residual: in-Lean
  ★ formalization (dispatched). Coordinator EXIT0 all three files.
- **H2 CLOSED** (INTEGRATED `lean/Erdos470/FinalFitExc.lean` `w23_w8FitExc : w8FitExc`
  UNCONDITIONAL + `Cores0–34` grouped modules (per-file splits for namespace-colliding
  groups 12/19, dead replay_h18/h24 excluded), full build 8869 EXIT0, axioms standard-3
  coordinator-verified). Four tuple cores + CoreR + DeltaWindowQ + Delta1QD all discharged.
  Capstone now: H1, H2, H10 closed (3/11). STOP per halt order — no further H started.
- **H2 final assembly** (INTEGRATED `lean/Erdos470/FinalAssembly.lean` + `CheckerPrime.lean` +
  `CheckerPrimeFull.lean`, build 8828, commit a960e38): CoreR discharged definitionally
  (StarFin), DeltaWindowQ discharged (WindowGrid7), Delta1′ cores PROVED via I-sentinel
  bound (gaps 263/8640, 251/3840 beaten by D>276). Headline `w22_w8FitExc_of_gap_window`
  modulo EXACTLY FOUR cores: Tuple{Gap,Window}{A,B}′ (§11 formalization dispatched, narrowed).
- **Claim C CLOSED** (INTEGRATED `lean/Erdos470/Delta1QD.lean`, build 8814, commit 03e9f1b):
  `w18Delta1QD` proved by v_q cap (q∤M ⇒ v_q(D)≤1 vs q∣D+even valuation); coordinator EXIT0.
  H2 remains modulo: native CoreR (★-FIN cert + FAM-APP), six Checker′ tuple cores,
  DeltaWindowQ (21 grid combos Σ-intervals). Wave18_04/13/15/16 compile errors reported to
  owning agents (fix rounds running); wave18_05 EXIT0 but abstract shape REFUTED (p>51051)
  — superseded by A1-native, do not integrate.
- **Sequential reorder (2026-12-28, user):** after H2, blocker H5′ Centre goes FIRST
  (emergence + E1/E2 analytic inputs + mixed GEND leaf), then H3/H6′/H7/H4/H8/H9/H11.
- **H2 phase 6 DONE** (INTEGRATED `lean/Erdos470/StepCost53f1–f8.lean` cap<LB chunks +
  `StepCost53g.lean` rest, build 8779, commit 9a51bc9; coordinator sequential builds EXIT0,
  duplicate `w19GridResidualA/B` abbrevs disambiguated per chunk): 52 cap<LB window combos
  PROVED (generated γ⁺ lemmas per q-chunk, βa p*=3 ratio≥9 via w18_combo_false); StepGap
  reduced to pairing lemma (`w19_Psi_ge_pairing` proved) + numeric `w19PairingNumeric`;
  grid combos (437 thr≥1 + 23) deferred to `w19GridResidualA/B` per chunk (no grid proofs,
  directive). Headline `w19_w8FitExc_of_pairing` modulo exactly: GridResidualA/B,
  ExactSumCore, MidCheckerA/B, PairingNumeric, Delta1QD. Phase 7 (analytic) queued.
- W14 #04/StepCostFit (compiled EXIT0 agent-side, H2-queue): assembly modulo single residual
  `w14StepCostResidual` (6 components/pattern) via integrated core route; D≤276 incl q∣D
  kernel-decided; KEY FINDING single-cofactor lift base FALSE (15≪75 at D=539; fails
  2759/5712) ⇒ exact-sum-over-scales residual form (277k python instances, margins ≥1679).
  At H2-target time: compare w14StepCostResidual vs W15-A w15SlackResidual/w12StepCost53.
- W15 #03/sq9-speed (math pivot, directive-compliant): profiled finish (`any(genexpr)` 42%,
  gcd 10%, check_z 6.5%); proved optimizations (gcd-drop, D₀%A₈ survivor, isqrt ymax);
  honest speedups Python ≈4× / C++ ≈23× matched-contention (uncontended unmeasured).
  Lean strip residual identity written (2 compile errors fixed by inspection, recompile
  gate-pending). Residual idle-reported: DONE 57,158 cores, remaining 341,750 exact list
  + resume command, NOT run per directive.
- W16 #02/Rmid71-D (INTEGRATED `lean/Erdos470/Rmid71D2.lean`, build 8764): e>10⁸ branch q-free
  proved (lift/step data minus D<q via w508 lift + w12_w8F2), margin47 assembly; headline
  `w16_w8FitMain_of_F1 : w8F1 → w9LiftHypCorr → w9StepCostHypCorr → w16RmidEnumProp → w8FitMain`
  (axioms 10/10 standard-3, coordinator EXIT0). Residual = single named Prop `w16RmidEnumProp`
  (Ecap/Edfs/Elarge/Etop/EmarginSmall finite slicings, shapes from wave10/11 reports).
- W15 #05/H4 (compiled EXIT0 agent-side, coordinator integration pending H1 slot): GrowthM
  large-range dummy-q discharge (`w15_growthM_point_of_dummy` via w12_Rmax71_forall at q:=D+1)
  + predecessor propagation; exact residual `w15LargeResidual` (q≤D, I(M)≤2(D+1)/(D+2)) with
  verified counterexample (M=1875) showing BaseEnum richness needed. BoundaryN FULL discharged
  (`w15_boundaryN_full`: size clause, PB2/PB3/PBw vacuity, βa E≠26 mod-3/13 forcing proved).
- W16 #01/PRES-resid (written, compile gate-pending): PRES-TOP modulo `2A≤dnat M`; PRES-E/J
  → support-forcing+mid presence; PRES-t(b) → w12Support88; branch identities + σ-cofactor
  congruence proved. Headlines modulo CENTRE-M + narrowed residuals.
- W17 #04/kernel-conv (designs, compile gate-pending): checker+soundness for w12Enum6138
  (11,520 raw / 1,126 necessary instances, band24-failures exactly the 8 exceptional) and
  w16RmidEnumProp components. Key: Edfs 38.4M raw → **250 maximal frontier patterns**
  (monotonicity pivot; feasible only as frontier certificate). Elarge/Etop NOT finite
  (per-instance parts proved; analytic reduction needed); EmarginSmall split q≤47/q>47.
  10 small decide samples only; full evaluations not run (directive).
- W17 #02/T7-rem (math pivot): 2012 → 1764 genuine; 248 proved vacuous (191 by δ/gcd
  valuation, 25+2 by window, 32 by phase-2 small-band m-interval). Obstruction proved:
  genuine states have nonempty alive band + gcd-compatible r, so sup/min+gcd cannot kill
  them — discrete strip equation genuinely needed. Residual exact list (1764 jsonl), unrun.
- W17 #01/batch-prime (math pivot): mod-p₁ hole obstruction REFUTED (digit decomposition with
  carries; σ(A)≫p so GEND uniqueness fails; holes only below b_{x mod p}). Sparse p₁≥53 case
  (Thm 3/4, two-block identity 2r/(r+1)) reduced to exactly two residuals: (CENTRE-A)
  emergence for ω≥442 deficient powerful A + (SMALL-E-sparse) below-threshold E∈Σ.
  No counterexample found. Lean digit components written, compile gate-pending.
- W16 #03/Pow5-closure (math pivot, directive-compliant): ω=6 lock PROVED by hand (exact
  fractions): p₁=3, {3,5,7} excluded, q≤11, 19 cores with s-ranges; t-bounds → named
  δ₄/δ_Q residuals. ω=5 closure remainder inventoried exactly: 169 quadruples (idx123–291,
  δ not recorded by W13 stdout-only runs — runner checkpointed, unrun per directive).
  Lean `wave16_03_lock.lean` (sup antitone, frac checks) compile-pending gate.
- W16 #05/qprime-tails (math pivot, directive-compliant): unified strip U1–U6 all a;
  β≥7,m>100: ω≤2 CLOSED, ω=3 → 10 triples (5,7,p≤43) with explicit m-ranges; ω=4⇒p₁=5;
  uniform-ω window obstruction proved. Residuals idle-reported exact lists (no runs).
- W15 #06/a1-patterns (math pivot): Pattern 19 CLOSED (prior); 18/15 prime-5 complete
  (residual v-tuples 23.5M/78.1M + 16/61 overflow tuples exact); 9 branch bounds; 16 patterns
  multi-axis residual; ω=7 untouched. Designed limit-v strip finish smoke-validated, not run.
- W16 #04/strip (paused per directive): harvest final — rem2 DONE units, OMEGA6LEAF V2 DONE,
  T7 OMEGA5 DONE (residual 2012), all ckpts hits=0; 2 pres18 cycles resumable, paused.
- W11 #07/PRES-tails (math+computation, session done): rem≥2 Bx branches COMPLETE (356,875
  checks/kind, 0 hits, terminating per-strip-bound solver); ω=6 leaves Ic≤1.99 COMPLETE both
  kinds (106 pres6+27 pres18, 0 hits/resonances); Ic>1.99 remaining 116 leaves exact residual
  (pres6 41/86 done; pres18 0/71; slowest exceed 540s slices — within-leaf x-slicing needed).
  T7 ω(s)=5: support bound p4≤2000 PROVED, 875 supports, 445 leaves complete 0 hits,
  2,012 rem-states exact residual.
- **USER DIRECTIVE 2026-12-27 ~02:00: NO EXPENSIVE COMPUTATION** — all enumeration cycles
  paused (strip, sq9 finish, leaf, closure, pattern DFS); launchers killed by coordinator;
  agents pivoted to math/Lean bounds + idle-reported exact residual lists. Enumerative rows
  (H8 sq9 341k cores, H9 PRES ω≥6 116 leaves/2 cycles, H11 closure 169 quadruples) remain
  open finite residuals until directive lifted or math shortcut found.
- W12 #06/skeptic (math, clean): powerful ω=5: 267 in-window all E∈Σ 0 hits; ω=6 box-empty
  except class-C N>10¹² residual (named). Residue: A* exact at B1(pmax)/B1(10⁶), none >pmax;
  new admissible pure ≡1(3) instance A*=146. Hpre: no ℓ<2152 pressure (sparse A*=88,
  ℓ≥1.45M); ≡1(5)≥29 prefix incomplete at 400k flagged open (mass 0.3396). GrowthM: M≤10¹⁰
  complete 114,236 pairs 0 negative.
- W12 #04 (H6/H7, INTEGRATED `lean/Erdos470/T4Char.lean`, build 8750): **H6 as stated in
  Final was FALSE** — general-d sliver `cap≤E<M, E≥841, d≥2` refuted all 3 disjuncts
  (exact cert: 157 primes ≥29 + 101², q₀=16529>pmax=983, Lean `w12_04_H6_disj_false`).
  Final `w8T4Char` REPAIRED to H6′ (5 disjuncts: +top-mixed, +general sliver `cap−E`
  presence); adapter `w8_hT4_of_char` extended (`w8_mem_of_gensliver` transplanted,
  complementation in Σ(M)); `w12_04_w8T4Char_of_residuals` discharges H6′ modulo
  CENTRE-M/PRES-E/PRES-J/PRES-TOP (axioms ok). H7: compiled parity/classification/
  24-bad-t nonexistence; `w8SmallTPres` modulo PRES-t(a) bad-t nonexistence +
  (b) good-t support forcing (exact residuals in T4Char.lean).
- W12 #05/BoundaryN (INTEGRATED `lean/Erdos470/BoundaryN.lean`, build 8750): PBexcl
  unconditional (`capM<E<q` impossible), PBmixed from centre-M, PB2⇔E∈Σ(M), PBw⇔E−q∈Σ(M)
  (4 values→2); PB1 per-family (βa 24=11+13, 25=1+3+21 modulo E≠26; βb 24=1+23 modulo
  E≠25). Residual: 4 small E-values avoid missing sets (mod-σ forcing) + size
  `(q+1)A≤capM+q`.
- **H1 CLOSED** (INTEGRATED `lean/Erdos470/EnumProp.lean`, build 8765, commit 2a09628):
  `w14_w8BaseEnum : w8BaseEnum` UNCONDITIONAL (coordinator EXIT0 + axioms standard-3;
  finite checks propext-only). Route: factorization determination + 768-code kernel decide
  + analytic prime extension + Nat bitset DP band check. H1 row CLOSED.
- W12 #01/BaseEnum (INTEGRATED `lean/Erdos470/BaseEnum.lean`, build 8757): compiled EXIT0
  (coordinator-verified, axioms standard-3 ×9). βa band-27 + βb q=29 band-26 unconditional;
  generic case isolated in single named decidable Prop `w12EnumProp` (pattern-code B47
  determination + band check); Python: 1126 filtered pattern-q cases, band-24 failures
  exactly βa/βb. **H1 reduced to `w12EnumProp`.** Alternate session (same path collision,
  INTEGRATED `lean/Erdos470/BaseEnumAlt.lean`, build 8760): residual `w12Enum6138`
  (bounded β × 15 qr-reps × rational I-windows, genuinely finite) + unconditional
  `w12_B47_eq_pattern`; `w12_w8BaseEnum_of_enum`. W14-C redirected to decidable form.
- W13 #03/GEND (INTEGRATED `lean/Erdos470/GendCentre.lean`, build 8757): **centre_hypothesis
  (ht88 `A≤pmax` form) is FALSE on GEND instances** (conditional on odd almost-perfect U,
  the d_U=1 case GEND forces): Σ(U·p^α) is digitwise Minkowski (base-p digits in S0(U)),
  x≡2 (mod p) always a hole ⇒ 2A ≥ capM−p+2. Proxies verified (d_U=6 family; A*/pmax up to
  1.3M). **Repaired H5 defined**: `w13CentreTopJ'` (¬GENDend antecedent) + `w13GENDdirect`
  W15-D verdict: `w13CentreTopJ'` NOT falsified by W13-D family (¬GENDend, ¬INT, q=3:
  TopJ data exists with X=pmax, A≈7–11G≪dq≈0.24M — B1 hole kills only A≤pmax, TopJ needs
  only A≤dq,t; TopJ⇔centre equivalence; INT decision `w13CentreTopJ' ↔ w14CentreTopJ2 ∧
  w15CentreNotINT`, ¬INT leaf by same skeleton). Skeleton modulo named inputs (AP),(Δ-gap
  BHP),(E1 VV),(E2 SW),(ΨG) exact Props in wave15_04_centretopj.md; Lean compile gated-pending.
  **W17-C: `w13GENDdirect` is FALSE as stated** (digit0 criterion: dq∈Σ(M) iff base-p digits
  in S0(U); q=2,3 families e.g. (1155,7001,2) satisfy all antecedents but digit0=p−Qσ(U)∈(σ(U),p)
  hole). Repair: conditional digit leaf `w17GENDdirectCond` + mixed leaf `w17GENDmixed`
  (E=s1+q·s2) + INT variant flagged; surgery list wave17_03 §6.4. ⇒ composed capstone
  `w14_no_odd_weird_of_H5'` H5-GEND hypothesis must be replaced at H5-target time.
  (wave14 surgery DONE stages 1–3: defs moved into Final §6; new pp-slot chain
  `main_lemma_of_regimes_pp` (Assembly) → `w606_main_lemma_of_regimes_pp` (Discharge) →
  `w14_main_lemma_of_all`/`w14_no_odd_weird_of_all` (Final, hCentrePP hypothesis) composed in
  `H5Restructure.w14_no_odd_weird_of_H5'` (axioms ok); v2 capstone deprecated, false
  `w8CentreTopJ` hypothesis retained only for Wiring v1 chain. Open: INT (q>pmax) clause
  decision (S4 ¬INT leaf if adopted) + w13CentreTopJ' discharge itself (seed emergence).
  (R-C: dq∈Σ(M) point membership) + R-B window criterion (full-batch seed, size side proved;
  prime-in-window existence open). TODO wave-14: capstone restructure — Final `w8CentreTopJ`
  is false as stated; replace by `w13CentreTopJ'` + GEND-direct hypothesis, case-split adapters.
- W12 #04-alt (INTEGRATED `lean/Erdos470/T4CharAlt.lean`, build 8759): independent presence
  taxonomy compiled EXIT0 (coordinator-verified): <88 prime-sum iff (`w12_pres_iff_support88`),
  pres⇒s=1∨≥29, centre-cover⇒presence; conditional `w12_w8T4Char_of_centre` /
  `w12_w8SmallTPres_of_centre` from residuals (w12T4CentreResid/w12TinyPresResid/
  w12D1PresResid/w12SmallTCentreOrSupport). Flags: centre-at-t vacuous for H7 (A≥88 barrier,
  support form effective); mixed route proves pp not H7-presence. Independently re-ran sliver
  cert: PASS.
- W13 #04/MIDmix (INTEGRATED `lean/Erdos470/MidMix.lean` gap lemmas, build 8759): horn (a) —
  verified counterexample family A*(B1(pmax))>pmax with m_low=0.304 (A*/pmax=14.0) UNDER the
  integrated admissibility (w606Adm/w8CentreTopJ have NO q>pmax clause). Under strengthened
  (INT) q>pmax all hunt families pass (A*≤88/336/59). ⇒ repaired H5 also needs (INT) clause
  (or B1(P0²) seed + TopJ bridge; conditional (SEED)+(DATUM)+(SIZE)+(THR)⇒emergence proved,
  gap datum σ(U)≥2G−H). Repaired Prop (MID_P^mix-B1-R) in report.
- W13 #02/F1 (INTEGRATED `lean/Erdos470/F1Gen.lean`, build 8757): CORRECTIONS — `w8F1` is the
  M-form slack statement (not σ-form; that's w8F2, closed); deficient count is **8,623**
  (not 1,843) odd 23-smooth D≤10⁸, all pass DFS replica (5.38M nodes). Proved: generic
  completeness `w13GenB_complete` (induction), cheap σ `w13SigmaP8_eq`, transports reducing
  w8F1 to one Bool evaluation (`w13F1_of_checkGen/list/chunks`). Kernel decide infeasible
  as-is (196s worst D, ~27h projected) ⇒ route (c): accumulator DFS′/certificate-tree
  equivalent to w9DFS, plugging into proved interfaces. Hypothesis of w9F1_of_w9Check verified
  TRUE in Python.
- W13 #01 (powerful ω≥5, INTEGRATED `lean/Erdos470/PowGe5.lean` bandKX lemma, build 8754):
  ω=5 quadruple lock PROVED (exact Fractions EXIT0): R∈{(3,5,11,s≤283),(3,5,13,s≤401),
  (3,5,r≥17≤43,s≤509),(3,7,r,s≤47),(3,11,13,17)} — 292 quadruples; p₁=3 for ω=5,6;
  generalised band Lemma G (w13_bandKX, axioms ok), full-layer Lemma F, p-adic small-E
  Lemma P, {3,5,7} exclusion. Closure chunks 0–123 CERTIFIED (rest pending load).
  Residuals: (O5-closure/O6-lock) per-quadruple enumeration; (R5-batch-prime) p₁≥53
  ω≥443 sparse with band obstruction PROVED (needs non-band route); (R-smallE-pow≥6,
  PRES6/18-pow*) pattern-absent strip equations (pattern-present pp-sufficient).
- W13 launched: A powerful ω≥5, B F1 certificate route, C GEND d_U=1 centre truth test,
  D (MID_P^mix-B1); W12 #03 FamSlack second compile pending load (bracket verified exact,
  single-prime lift corrected to full-layer lemma).
- W11 #08 (F2 recursion, INTEGRATED `lean/Erdos470/F2Rec.lean`, build 8747): **F2 fully proved**
  (w11_f2_recursion: no odd 23-smooth D>10⁸ with σ(D)=2D−1, citing w9_support_mem_twelve;
  bootstrap bounds contradict 11 supports, {3,7,13,19} closed by 6-case split on
  (a₁₉,a₁₃,a₃); 40 product inequalities pre-verified Python exact Fractions — coordinator
  compile EXIT0 + axiom spot-check). Plugs into w8F2 (Trichotomy discharge).
- W11 #03 (Hpre-scale, math+exact DP coordinator-rerun PASS): θ=0.389 is ABSOLUTE reciprocal
  mass from 29 (fraction reading impossible: ΣP≤960<2152); wave10 §C b≈θΣS formulas invalid.
  ℓ=2152 resolved: S={1}∪primes≤151 (divisor prefix), centred [88,2240], b−a=2152 (primes-only
  2116). Correction: wave10 "ℓ(S)≳cΣS−Δ_S" false as interval length (residue AP counterex:
  Δ-dense, ℓ=1); correct content = Theorem U (mixed-k Δ-net, explicit overlap p_{k+1}≤W_k+Δ_P)
  from integrated exists_kSum_Ioc. Dense case proved modulo E1/E2 (MID_P + block B joint
  conditions ΣB≥ΣP−2b+2s₀−1, G_B≳P₀/C₀). ℓ≥2152 verified exact DP pmin≥29 classes (full 2153;
  ≡1(3) 143071@P₀=2029; ≡2(3) 87013); false without pmin≥29 (≡1(3) from 7: ℓ_max=4).
  **Universal joint hover/budget FALSE**: sparse/huge-segment family (low 29..149 + primes in
  (X,Y], ΣP~ρ₀X²) empty band (2177,X) forces hover-or-budget failure. Residual: Regime-II
  split ⇒ joint ΣB/G_B conditions (open hypothesis (MID_P^mix)).
  **UPDATE (W11 #03 v2, SCRATCH_wave11_03_hprescale2, coordinator rerun PASS 1.6s):** intended
  S is divisor batch B1 (not prime set P); carrier = integrated fit engine
  (extend_step_of_fit/coverage_list_of_prefix_fit). Hpre-scale PROVED for full-low-part
  admissible prefixes in B1-divisor form: regimes R1 (finite low check e₂=2260123 hand-verified),
  R2a-c (X≥2·10⁷ elementary ΣH≥ρ₀X², pair-product), R3 (X<2·10⁷ exact e₄/e₅/e₆ constants;
  empty band filled by low pair/mixed products, A₀≤88≤pmax via squeeze pmax≥P_sq). §4 sparse
  family proved INADMISSIBLE as remaining block (mass→0 by Chebyshev, contradicting squeeze;
  exchange lemma ⇒ actual remaining block μ∈[0.25,0.329] has ΣB≫Σ𝒫). General case reduced to
  finite (LOW-SEED)+(LOW-FIT); false for tiny L (L=∅ counterex) leaving exactly (MID_P^mix-B1).

## Wave-9 log (2026-12-26, continuation)

- W9 #02 (Adaptive Top, INTEGRATED `lean/Erdos470/AdaptiveTop.lean`, build 8734): circularity
  resolved — mass condition ΣB1(X₀)≥X_top+2A−1 retired (false at emergence by ~35 orders,
  m=4); fit on (P₂^max(C),X_top] from core term alone Ψ_M(D)≥E_k(C)+E_{k−1}(C)≥D+2A−1,
  k∈[2,|C|−2]; Theorem P: seed@X₀+(C)chain-valid+(Hmass)(H-Acap)(H-Σ)(H-E2jump)(H-corebig)
  ⟹ seed@X_top=P_{m+2}^max same A; H-top_{m+3} by level mass; chain≥m+3 inheritance.
  (H-corebig) necessary: failure forces d(C)<4 (σ-gap/GEND regime). Lean 6 thms axioms ok;
  scripts rerun PASS (seg29 m=0–4, seg53 m=2 corebig ratio 2^4572).
- W9 #04 (GrowthN/BoundaryN, INTEGRATED `lean/Erdos470/GrowthN.lean`, build 8734): GrowthN
  PROVED modulo GrowthM+overlap+top: Ψ*_N(D)=Ψ*_M(D)+qΨ*_M(⌈D/q⌉) exact decomposition
  (Lean w904_growthN_of_growthM); D=M remains ceil-growth (TopJ-at-cutoff; 0 failures/748
  pairs min slack 101). Correction: SeedN A_N=(q+1)A_M not A_M. BoundaryN reduced: centre-M
  closes E∈[A,capM−A]; residual PB1/PB2/PB3small/PBw small values + mixed E>capM+q
  (δ(q−1)<A(q+1)−2q); capM<E<q impossible (proved). 109 hunt cases all centre-closed.
- W9 #01 (Hseg-tiny, INTEGRATED `lean/Erdos470/KsumStep.lean`, build 8734): **(Hseg-tiny) as
  stated FALSE whole-range** (Δ^(k)=4–22>2 at k=8..16 every dense segment; 0/2024 exhaustive
  segments whole-range 2-dense). Correct form MIDDLE 2-density verified exhaustively
  (central-50% gaps≤2, all k=8..16, 2024+627 segments 0 failures; edge gaps>2 only, trim≤152).
  Trimmed emergence completed post-gap families (symmetric trim≤36, s₀′≤11G margins 737@1009,
  9495@10007). δ_G<1/4 closed via segment-extremal S_pre≥2327+Δ_cl≤154 sieve<10⁷. Lean
  exists_succ_swap (axioms ok). Residuals (Hseg-mid∞) G>20000, (Hpre-int) non-initial pre.
  NOTE: KsumStep imports full Mathlib (jobs inflated 3179→8733, artifact only).
- W9 #03 (Rmid71-D tail, INTEGRATED `lean/Erdos470/Rmid71DTail.lean`, build 8736): **(Rmid71-D)
  CLOSED modulo finite enumerations + cited wave4/wave6 step-cost components** (final: pure gap
  inequality FALSE as stated (Lean counterexamples); corrected by support split Se⊊Sb β₀-block
  Pareto descent (5730 checks min margin 2965/57967) + Se=Sb μ₀-log/Padé + first-step F_Q
  (651 checks); lift e>10⁸ cap-276 Θ-enumeration 2,612,835 triples crossing max 2205 (wave6
  minimiser cross-check), 61 S≤2 triples all resolved (49 infeasible E₁≤361, 12 β=v crossing
  ≤153, Σ≠∅: 0) — coordinator verified liftTheta EXIT:0.).
- W9 #08 (F1/F2 Lean, INTEGRATED `lean/Erdos470/F1F2.lean`, build 8738): **w8LiftHyp/
  w8StepCostHyp FALSE as stated** (no admissibility context; M=D counterexamples proved
  w9_not_w8LiftHyp @3^18, w9_not_w8StepCostHyp generic + D0=3·5·11·13·17⁴). Corrected
  w9LiftHypCorr/w9StepCostHypCorr with full discharge w9_Rmax71_forall_corr (modulo F1,F2 +
  2 corrected Props; unconditional lift slice w9_liftBase_of_prodcond 47<d≤276). **F2 support
  list PROVED** (w9_support_mem_twelve: σ(D)=2D−1,D>10⁸⇒exponents even≥2, support∈explicit12;
  kernel decide 256 subsets); recursion over 12 supports remains w8F2 debt. F1 infrastructure:
  w9DFS+w9DFS_sound+w9F1_of_w9Check; w9CheckAll_500 decide passes (~70s); kernel decide to
  10⁸ infeasible — checker evaluation is honest F1 residue. Axioms ok (coordinator rerun).
- W9 skeptic #09 (scripts rerun pres6 PASS earlier; reports in outputs): ZERO counterexamples
  all six searches — direct71 doubling DFS M≤10¹⁵ min +4623; Hseg true A*/G≤2.21 (22.4 was
  first-fit artifact, inadmissible family); MID-top+ fixed-scale dead (adaptive X* stands:
  seg29 X*₃=255337 exact); GrowthN 0 failures (margins ≥1.5·10¹⁰, counterex1 exhaustive
  D≤10¹²); BoundaryN census 82,234 pairs 16,390 in [24,A_N) all E∈Σ(N) 0 hits; PRES6 ω≥5
  341M trials 0 hits. Freak: 0 hits; recommends ht:LB(pmin)≤t over flat 88.
- W9/W11 #06-07 (PRES tails FINAL, Lean = integrated `PresTails.lean` modulo rename):
  **PRES6/PRES18 ω=5 FULLY CLOSED** (52/52 cores clean via sup-peel + rem1 solvers, recreated
  post-wipe and rerun identical results, backups in /home/aditya/wave9_06_backup/);
  ω=4 tails + (3,7,13,19) q≥10007 closed; T7 ω≤4 tails/large-q closed incl (3,5,t)@11,13
  analytic bounds; ω≥6 reduced to two-strip peel states (0-hit bounded scan, residual stated);
  PRES-t forcing lemmas + ω≥149 + 0-hit search primes≤10000 (residual unchanged form).
  No PRES counterexample (odd weird) anywhere.
- W9 #07 (tiny PRES tails, INTEGRATED `lean/Erdos470/PresTails.lean`, build 8737): **PRES6/
  PRES18 ω=4 tails CLOSED** (α=1/α≥2 peel + unique-candidate lemma; (3,7,13,19) q≥10007
  closed r=3,9 ⇒ PRES ω=4 fully closed) + **T7 ω≤4 tails closed** ((3,5)@13 ω=3, (3,5,11)/
  (3,5,13) ω=4 large-q, ω=4 tails x≥211). ω≥6 reduced to core4 two-strip peel states (0 hits
  bounded scan). PRES-t: gcd∣t + mod-P congruences Lean (prest_dvd/prest_modEq), ω≥123 q≥31,
  segment search 0 candidates t<88. ω=5 strip STILL RUNNING (pres6 core 3/38, pres18 queued).
  Name collision sigma_prime_pow_ge renamed presT_ (build fix a7dbb26).
- W9 #06 (q-prime a≥2 rest, INTEGRATED `lean/Erdos470/L42A2Rest2.lean`, build 8736):
  Dichotomy restated (general-a conditional either/or; (B) m≥10 route invalid as briefed;
  ρ=0 excluded by re_small_cases ρ odd). **(7,4) e≥4,a≥6,f≥3 CLOSED completely** (key-E
  identity ⇒ S=1,f=3 ⇒ (D−1)(K−1)=3ρ≤33 ⇒ 7^{e+1}≤68<7^5 contradiction; Lean w905_*).
  f=2 reduced: parity S≥4 even, sandwich 7^{e+1},3^{a+1}≤l²−2l+34, min=1⇒l≤133 finite-checked
  (900 combos 0 solutions, script rerun PASS); residual f=2,l>133. (A) a=2ω≥5 redo NOT closed
  (correct-direction deficit insufficient; needs fixed-ω=5 generation + uniform ω≥6 tail);
  (C) gcdCK=2·gcd(σ(3^a),q)∈{2,2q} under 3∤m, no a-bound yet.
- W10 #02 (Hseg-mid/Hpre-int, INTEGRATED `lean/Erdos470/KsumHpre.lean`, build 8741):
  **(Hseg-mid∞) PROVED for full segments** modulo E1 (Vinogradov–Vaughan) + E2
  (Siegel–Walfisz) named inputs: major arcs R_k(n)≥c'_k t^k/G (singular series 𝔖_k≥2c_k>0,
  σ_ℓ≥1−(ℓ−1)^{1−k}), minor arcs sup^{k-2}t; distinctness transfer via uniform
  R_{k-2}≤C_{k-2}t^{k-2}/G. Retained start 10.15G, trim E≤0.15G, A≤11G when a≤0.85G.
  Exhaustive G∈(20000,30000]: 983/983 central gap=2 all k=8..16 (coordinator rerun PASS);
  sampled to G=999983 pass. Sparse/refutation: mod-3 residue clusters fail (fixed-k gap 6,
  combined >2 to ~78G) — fullness/equidistribution is right hypothesis; residue-skewed
  clusters residual (A≤pmax size-route remark). (Hpre-int): Lean corollaries package
  non-initial form (emergence_centered_of_noninitial_pre, exists_kSum_Ioc iterated Lemma 2.1);
  ℓ=2152 proved when mass-0.389 prefix ends ≤151; general reduced to (Hpre-scale).
  Residuals: effective G₀ vs (10⁶,G₀), (Hpre-scale), residue-skewed clusters.
- W10 #06 (q-prime a≥2 rest, INTEGRATED `lean/Erdos470/L42A2Rest2.lean`, build 8740):
  Dichotomy restated exactly (general-a conditional either/or; (B) m≥10 route invalid as
  briefed; ρ=0 excluded by re_small_cases ρ odd). **(7,4) e≥4,a≥6,f≥3 CLOSED completely**
  (key-E identity ⇒ S=1,f=3 ⇒ (D−1)(K−1)=3ρ≤33 ⇒ 7^{e+1}≤68<7^5; Lean w905_*). f=2 reduced:
  parity S≥4 even, sandwich 7^{e+1},3^{a+1}≤l²−2l+34, min=1⇒l≤133 finite-checked (900 combos
  0 solutions; script rerun PASS). (A) a=2ω≥5 redo NOT closed (correct-direction deficit
  insufficient; needs fixed-ω=5 generation + uniform ω≥6 tail); (C) gcdCK=2·gcd(σ(3^a),q)
  ∈{2,2q} under 3∤m, no a-bound yet. Wave7 ω≥5 flaw reconfirmed.
- W10 #05 (q-prime squarefree ω≥8, math+computation; coordinator rerun check_node PASS):
  **squarefree ω=8 FULLY CLOSED** (exact core6 generation 342,684 nodes — wave9 float
  explorer's r+2 break unsound, corrected r+3; two-prime strip finish all cores, certified
  PARI factorizations (523,285 MR13 + 63,848 APRCL), 7,759,754 divisors tested, 0 completions;
  wave9 obstruction node cross-checked identical). ω=9: (7,31) 0 cores + (7,19) 442 cores
  closed; (7,13) OPEN residual 257,888 gcd-filtered core6 (gcd(A,B)=7 necessary proved;
  u₁-MITM trick caught false & discarded). ω=10: (13,*) 0 cores, (7,19) 19,719 + (7,31) 9
  cores closed; (7,13) blocked same node. ω≥11: size alone bounds no W (prompt sketch
  corrected); (7,13) obstruction applies all W≥9.
- W10 #04 (q-prime a=1 nonsquarefree general, math+computation; coordinator rerun PASS):
  **Template F CLOSED**: exactly two nonsquare primes, ω=4,5, arbitrary RE exponents
  (extends wave-9 Template E exp=2 to exp≥3 for p≡1(3) / exp≥4 for p≡2(3), any positions):
  64 patterns, 0 solutions (prime DFS (Jmin)/(B)/(S)/(X) with effective sup over exponent
  assignments prefix<21/16; two-prime hyperbola leaves; last-E patterns by t<f(eff) enumeration
  or divisor bound (16S₁−MV)|Db; boundary cases recorded, none occurred). Residuals:
  exactly-two ω≥6, ≥3 nonsquare primes, unique-nonsquare ω≥8, 5^α α≥4, β≥7.
- W9 #05 (q-prime a=1, INTEGRATED `lean/Erdos470/TwoPrime.lean`, build 8734): ω=8 (7,13)
  obstruction node CLOSED exactly (two-prime strip identity Lean; D₀ divisor check 0
  completions, coordinator rerun PASS). Template E closed: exactly-two-squares ω=4,5,6
  (31 patterns DFS 0 solutions). Residuals: rest of (7,13) branch (163896 core6 nodes float
  explorer only), ω≥9, two-squares ω=7 node, exponent≥3/≥4, ≥3 nonsquare primes, β≥7.

## Wave-7 log (2026-12-26, continuation; checkpoint 805be3b)

- W7 #04 (MID-chain J, INTEGRATED `lean/Erdos470/TopJ.lean`, build 3161): **j=4 failure
  constructed** seg29∪{7867,5000011,138418649} (ratios j=2,3,4: 0.000129/0.010680/0.439124;
  coordinator rerun PASS) — H-chain≥4 as stated FALSE. General-J Top theorem proved
  (pure-small ΣB1≥P_{J+1}^max+2A−2 + chain≥J+1; mixed bridge form; Lean arbitrary-J).
  Bridge3: MID-top+₃ alone ⇏ bridge3 (abstract counterex ratio 0.182); proved under
  core-density Hcore3 (m=2 ×40.91, m=3 ×1.70). Isolated count m<L₀(pmax+1), no absolute bound.
- W8 #03 (TopShift, INTEGRATED `lean/Erdos470/TopShift.lean`, build 3171): **H-bridge3 general
  FALSE even admissible** (m=4 seg29∪{7867,5000011,138418649,1123124208048497} ratio 0.078831;
  MID-top+₃ holds ×543 there). Correct route = Adaptive Top_{m+2} (pure-small, no bridges):
  X=P_{m+2}^max automatic H-top_{m+3} + chain≥m+3 inheritance over chain-valid core (Lean
  E_le_sum_batch/E_shift_ge/mul_partial3_le_partial4). Bridge3 proved under Hcore3 (m=2 ×40.91,
  m=3 ×1.70). Coordinator rerun PASS.
- W8 skeptic #10 (coordinator rerun pres6 script PASS, 0 counterexamples): direct71 doubling
  DFS M≤10¹⁵ min slack71 +4623 (no falsification); Hseg max TRUE A*/G=2.21 admissible (22.4
  first-fit artifact corrected: A_Y→10145 ratio 2.03 by Y=10007, family inadmissible as built);
  **GEND independently proved impossible for 2≤d_U≤100** (B<2 kills d=2, B<3 kills d≥3 U≥200,
  finite U<200 + census ≤3·10⁸) — corroborates #02; PRES6 ω≥4 census M≤3·10⁸ (11 E=6 pairs all
  5∣M∨q=5) + 81.5M generation trials 0 hits; Fit27a/26b D∈(276,10⁶] minima slack_N 1756/2156
  ≫ thresholds 77/75.
- W8 #04 (q-prime a=1 nonsquarefree, INTEGRATED `lean/Erdos470/Strip4477.lean`, build 3176):
  CLOSED: unique-nonsquare-largest ω=4–7 (Template A DFS 163922 cores@ω7, 0 solutions);
  5²‖n rest-exp1 ω=4–6 (Templates B/C); squarefree ω=8 reduced to (7,13) branch only (p₁=7
  forced also ω=9; p₂∈{13,19,31}, 19/31 branches closed). Correction: RE forbids α=2 for
  p≡1(3). Lean strip formula/interval for largest prime power (axioms ok; DFS rerun PASS).
  Residual: squarefree ω=8 (7,13) obstruction node δ=234763949; ω≥9; unique-nonsquare ω≥8;
  5²ω≥7; 5^α α≥4; ≥2-nonsquare general; β≥7 m>100.
- W8 #02 (Hseg/GEND, INTEGRATED `lean/Erdos470/GendHseg.lean`, build 3175): **(GEND) PROVED
  completely** (admissibility⇒d_U(p+1)<4U; p≥2U−d_U+2 cases d=2,3,≥4 impossible ⇒ d_U=1;
  Lean gend_d_eq_one_int). Conditional counterexample family M=U·p made unconditional given U
  (no centred interval for B1(pmax)) — subcase ≡ odd-almost-perfect nonexistence (OPEN;
  prefix batch must be used there). (Hseg) proved as Thm Hseg-Δ (k-sum Δ lemma + two-interval
  mirror shift-chain Lean; literal A≤11G FALSE — seg[1009,1153] alone no centred interval);
  residual (Hseg-tiny) ℓ+1<Δ: k-sum 2-density at k≈10. (Hpair) discharged (Ψ-fit re-proved).
- W8 #07 (Base47′/T2b, INTEGRATED `lean/Erdos470/Base47Prime.lean`, build 3174): **Fit27a/Fit26b
  proved ∀D>47** (βa/βb cap-47 patterns ⇒ q≤61/q=29 via I_hi<2, Branch A vacuous D>276; DFS to
  10⁸ 0 violations mins 120/137 βa, 145 βb; lift cap-276 trunc; residual step-cost thr53/51
  μ₀=41/20 Δ-split 2202/2122). T2b: Lean `w807_assemblyN_of_seed_growth_boundary` (ThmR for N +
  boundary E<A leaf) + `w807_seedN_of_seedM` (B_M∪q·B_M overlap q≤W−2A+1). Residuals GrowthN/
  BoundaryN (naive E≥24 target false, counterex1-type E∈[24,A) genuine). Axioms ok.
- W8 #01 (Rmid71-D, INTEGRATED `lean/Erdos470/Rmid71D.lean`, build 3173): **closed for
  e≤10⁸** via stronger Ψ'_M(e)≥2e+47 (non-top e>1081, any co/doubling; 3.83M param values
  0 failures min +356; β=v(e) excluded ∀e sentinel+40-case table; exact DFS 8512 candidates
  0 failures — coordinator rerun sentinel PASS, Lean axioms ok). Residual e>10⁸: one explicit
  gap inequality max(μ₀log(T₀/y),1/23,3(y−1))≥2−y+47/e + cap-276 lift enumeration at T₀.
- W8 #05 (q-prime a≥2 rest, INTEGRATED `lean/Erdos470/L42A2Rest.lean`, build 3172): dichotomy
  restated exactly (∀ splits gcd(σ(u),q)∣r; q∣σ(u)⇒(4,7,7) general a — brief's either/or was
  inverted, Case-B a=2 selects q∤σ(3²) forcing no split, (i) m≥10 stays open). Closed (ii):
  pmin=5,m=4 (all a≥3) + pmin=5,m=7 (a≥5) via I(n)≥31/25 vs ≤189/160 resp ≤3159/2548 (Lean
  w805_cell_m4/m7_false, axioms ok; script rerun PASS). (iii) f≥2: mod9 eliminates no class;
  T-lower vacuous; σ(7^e)∣3^a·l^f+r corollaries. **Wave7 flaw:** §2 Π≥ at smallest primes wrong
  direction (counterexample 7,19,10007,10009,10037: Π≈1.2319<1.3779) — wave7 ω≥5 deficit
  subcase REOPENED (ω=4 generation unaffected).
- W8 #09 (final assembly, INTEGRATED `lean/Erdos470/Final.lean`, build 3171): capstone v2
  `w8_no_odd_weird_of_all`, 22 thms axioms ok. Ledger 11 hyps: H6-H11 tractable (T4 char,
  small-t, lemma42_re, PRES-ish, FamSlack, PowGe4)... exact: H1 Base47′ enum, H2 Fit27/26,
  H3 fit trio, H4 T2b, H5 Centre TopJ data, H6 T4 char, H7 small-t presence, H8 lemma42_re,
  H9 tiny residual, H10 FamSlack, H11 w7PowGe4. Discharged in-file: Cap276 D≤276, variable-K′
  band, Rmid71* k1/floor, MID-top range, T4 implications, PRES ω≤2. Corrections: literal
  Rmid71/band24 false (repairs used); Wiring hFam unconditional false (abundance antecedent).
- W8 #08 (trichotomy Lean, INTEGRATED `lean/Erdos470/Trichotomy.lean`, build 3171): Rmax71
  assembly formalized: step-cost ℚ algebra UNCONDITIONAL, w8_trichotomy (lift∨residual),
  w8_rmax71_of_cap_and_stepcost, w8_Rmax71_forall modulo w8F1/w8F2/w8LiftHyp/w8StepCostHyp.
  Corrections: lift needs cofactor base ineq (Cap276 can't supply for A since I(A)≤I(M));
  residual condition σ(D)<2D (Δ=1→F2, Δ≥2→StepCost), valid D>10⁸ only; D∈(276,10⁸] via F1.
- W7 #09 (assembly Lean, INTEGRATED `lean/Erdos470/Wiring.lean`, build 3167): hdup ELIMINATED
  (pseudoperfect_mul_right inapplicable — deficient⟹¬pp proved; repaired peel w7_pp_aux) →
  single residual w7Powerful; hbase PROVED (ω≤2 never abundant I≤15/8; ω=3 locked to
  {3,5,7/11/13}, powerful families via finite decide bands) → w7_hbase exact Assembly shape.
  Capstone w7_no_odd_weird_of_all = Discharge plug-in + powerful discharge, 18-item ledger
  (16 wave-6 components + w7FamSlack + w7PowGe4). 20 thms axioms ok (coordinator rerun).
- W7 #01 (Rmid71, INTEGRATED `lean/Erdos470/Rmid71.lean`, build 3167): literal (Rmid71)∀e≥q
  FALSE at e≤47 ((135,7,9) slack71=−40) — correct (Rmid71*) restricts e>47. Proved modulo
  finite computations: propagation71 + ratio≤23 ⇒ first-step e≤1081 (34020 patterns, min +23
  at (11781,19,51)) + top71 (γδ≤I(co) + extra-divisor/σ(co) cases, F2 exhaustive top min +154)
  + doubling targets co≤23. SOLE residual (Rmid71-D): direct71 at doubling targets
  1081<e<M, co>23 (tested min +845). Lean 10 thms axioms ok.
- W7 skeptic #10 (coordinator rerun pres18/margin scripts PASS): Base47 K=24 FALSE independently
  (7 certificates, 1801/4608 pattern pairs fail, 2 realized — matches #02); H-chain≥4 FALSE
  universal (4 triples ratio 0.439@j=4); MID-top+₄@10⁷ short by ~10¹⁰ (adaptive X* stands);
  top71 min 154@(135,7), effective slack71 min 23 — no falsification; PRES 0 counterexamples;
  seed A*≤pmax all families (pinned 88…20715). Suggests K=27,B0=49 repair (untested).
- W7 #07 (tiny PRES, INTEGRATED `lean/Erdos470/Pres.lean`, build 3164): **PRES6/PRES18
  failures force ω(M)≥4** (proved ω≤3: PRES6 ω=3 via 11 (q,support) pairs emptied by exact
  bound-propagation; PRES18 ω≤3 via abundancy+pattern failures, 5∧9 disjunct unneeded;
  coordinator rerun pres18 script PASS). Census M≤3·10⁸: 32 tiny pairs, 0 PRES failures.
  Residual: ω≥4 PRES (odd-weird strength), T7/T9′/PRES-t open.
- W7 #06 (q-prime cells, INTEGRATED `lean/Erdos470/L42Cells2.lean`, build 3165): Option A
  CLOSED: a=2,ω≥4,m=4,pmin=7,q₂≥19 impossible (ω≥5 deficit D*≥0.120727>Σδ≤0.068633;
  [ω≥5 part REOPENED by W8 #05: Π≥ wrong direction, counterex Π≈1.2319<1.3779; ω=4 stands];
  ω=4 generation 75,419 supports/1.5M nodes 0 solutions; peeling lemma I(core)<63/52).
  Remaining: m≥10, pmin≥11 (m=4), a≥3ω≥3, (7,4)f≥2.
- W7 #03 (seed emergence, INTEGRATED `lean/Erdos470/ShiftChain.lean`, build 3163): NO
  unconditional A≤pmax proof, NO admissible counterexample (362 families, max A/pmax=0.1473;
  geometric non-admissible controls have A>pmax — admissibility load-bearing). Proved squeeze
  0.639≤s≤0.718, superincreasing σ-gap chain, Mertens δ_G≥¼⇒pmax≥2G; reduction to TWO
  residuals: (Hseg) dense-cluster k-fold emergence A≤11G, (GEND) σ-gap-at-end ⇒ d_U=1 prefix
  (conditional B1(pmax) counterexample family M=U·p). Lean shift-chain emergence lemmas
  (axioms ok). δ_G<¼ traded vs pre-mass leaving finite range.
- W7 #05 (q-prime a=1 PrimDiv, INTEGRATED `lean/Erdos470/PrimForcing.lean`, build 3162):
  squarefree (4,7,7) CLOSED ω=4–7 (strip-largest DFS exact: ω=4:1, ω=5:10, ω=6:354,
  ω=7:213502 cores, 0 solutions; coordinator rerun squarefree script PASS); PrimDiv forcing
  for EVERY α≥2 in Lean (2-power primitive divisor ∃s∣σ(p^α),s≡1 mod 2^k — covers Φ₄/Φ₈
  cases PrimDiv.lean missed; odd-ℓ via exists_prime_modEq_one_dvd_sigma_of_odd integrated).
  Remaining a=1: nonsquarefree ω≥4 (congruences only, e.g. 5²‖n⇒C≡19 mod31), squarefree
  ω≥8 (DFS explosion), β≥7 m>100 (location forcing only).
- W7 #02 (Base47, INTEGRATED `lean/Erdos470/Base47.lean`, build 3161): **Base47 (band₂₄)
  FALSE** — 8 bad-and-necessary cases, 2 patterns: β_a=(1,0,1,1,1,1,0,0) (M=3930927,q=29,
  26∉Σ(N); pair still pseudoperfect) + β_b=(3,0,0,1,0,1,1,1)@q=29 (missing {25,W0−25}).
  Repair Base47′: band₂₄ except those (band₂₇/₂₆; Fit27/26 verified D≤276 + 8 completions;
  #01w7 steer-note (rerun PASS): exceptional tops huge (βa top71=21839960), binding D=49/51
  never e=M; K(β) parameterization (27/26/24) recorded; D>276 βa/βb Fit = named residual;
  D>276 general Fit residual). 2363 other band-fails killed by I_hi≤L. Slack276 min=4@D=49.
  Steered #01 (Rmid71: incl β_a/β_b checks, K-parameterize) + #09 (assembly: Base47′ cases).
  #09 steer-audit: AssemblyT2 band lemmas are K-general (instantiate K=24/27/26, thresholds
  71/77/75, margins 47/53/51 — no new glue needed); E=24 direct from S0 both exceptions;
  β_a E=26,q>26 nonexistence residual flagged.

- W7 #08 (cap-276 Lean, INTEGRATED `lean/Erdos470/Cap276.lean`, build 3168): base slices
  formalized ZERO native_decide (EXIT0 own rerun; decide thms axioms ⊆[propext,Quot.sound]):
  `w7_slack71_of_le_276` (47<D≤276⇒slack≥71) + `w7_slack_nonneg_of_le_276` (D≤276⇒slack≥0)
  under odd pmax≤23 D|M D<q 2q/(q+1)<I(M) (bare ∀M false: M=D=49 slack −17). Method:
  Ψ'≥σ(D) + kernel-decide classifiers (45 bad-71 D, first 49) + per-D pruned DFS (w7CheckD×45).
- WAVE-7 FREEZE (2026-12-26, commit a4e9f2d): build 3168 jobs, 61 modules, exactly 10 sorry.
  Wave-8 targets: (i) centre seed emergence general (Hseg/GEND discharge) + H-bridge3 general
  + freak/BND restatement t≥LB(pmin); (ii) (Rmid71-D) direct71 doubling targets co>23;
  (iii) Base47′ D>276 general Fit27/26 + T2b Assembly-N leaf; (iv) q-prime remaining cells
  (a1 nonsquarefree ω≥4 + squarefree ω≥8 + β≥7m>100; a2ω≥4 rest; a≥3ω≥3; (7,4)f≥2);
  (v) tiny PRES ω≥4 + T7/T9′/PRES-t; (vi) Lean: Rmax71 cap-trichotomy + wave4 case assembly
  formalization, Wiring ledger discharge (w7FamSlack/w7PowGe4).

## Wave-6 log (2026-12-26, external-theory incorporation)

- W6 #08 (Lean, INTEGRATED `lean/Erdos470/PrimDiv.lean`, build 3152): prime-index primitive
  divisor ELEMENTARY (no BHV needed): odd prime ℓ ⇒ σ(p^α) (ℓ∣α+1) has prime divisor
  q≡1 mod ℓ unconditional (`exists_prime_modEq_one_dvd_sigma_of_odd`); ℓ=2 sole exception
  p+1=2^k sharp. Mathlib has no Zsigmondy (grep pinned tree). 8 thms axioms ok (rerun).
  BHV #02 steered: composite index n>30 only if proof needs prime ≡1 mod n itself.

- W6 #04 (MID-top+, INTEGRATED `lean/Erdos470/TopScale.lean`, build 3156): Theorem Top
  (squarefree) modulo (H-seed)(H-X:ΣB≥X+2A−1)(MID-top+₃)(H-bridge3)(H-chain≥4): trichotomy
  D≤X automatic under H-X; j≤2 B1-small (no chain input); j=3 partial-E₄ bridge; j≥4 Ψ≥E_j.
  Lean general-j E_le_Psi_of_primes + two-level sums + centre_of_topScale_growth (axioms ok;
  scripts rerun PASS: seg29∪{7867} ΣB1 LB reproduced, MID-top+ ×65.3, bridge ×11.90).
  Residuals: H-seed propagation to X_top, H-bridge3 not implied by MID-top+₃, H-chain≥4
  predicted false at j=4 with 3 isolated primes (unconstructed).
- W6 #07 (tiny leaves, INTEGRATED `lean/Erdos470/TinyLeaves.lean`, build 3156): T8-necessity
  Lean (five_dvd_of_six_mem, eighteen_disj_of_mem) + sufficiency witnesses incl. missing
  1+17,3+15,5+13; q=5/E=6 CLOSED; square E=0 conditional T7. Residuals PRES6/PRES18/T7/T9′/
  PRES-t (S-unit-type; abundancy+mod5 forcing insufficient — proved by sup-products/box counts).
  Census 28 tiny pairs M≤3·10⁷ all presence holds.
- W6 #06 (assembly discharge, INTEGRATED `lean/Erdos470/Discharge.lean`, build 3156): T2a
  discharge with full sorted-prefix glue (w606_prefix_sum_eq_Psi, M/q branch fits ⟹
  ExcessReprN) modulo T2b leaf (¬pmax≤23); hcentre verbatim adapter w606_centre_iff;
  tiny skeleton w606_htiny_of_lemma42re_and_witnesses (L2 r∈{3,9} genuinely proved).
  20 thms axioms ok. Ledger: hRegimeI→Base47+Rmax71+Rmid71+margin47+T2b; htiny→42re+W6+W18+T7+T0a/b/c+T6.
- W6 #03 (S-unit stubborn, INTEGRATED `lean/Erdos470/Sunit74.lean`, build 3156): S-unit route
  does NOT close (7,4) uniformly (ESS bound 2^336140 per fixed l — astronomically worse than
  elementary). Elementary pivots: star1 factorisation identity + mod9 f=1 restriction (Lean,
  axioms ok); a=5 CLOSED (500 combos); e=3 re-verified. Residual a≥6,e≥4,f=1,l≡1(3):
  genuine exponential Diophantine for BHV angle.
- W6 #02-steer (BHV): composite index needed for NO current cell (all prime-index Φ_ℓ forcing
  via PrimDiv.lean); Voutier (p,1) degenerate to Bang — exceptions exactly (2,6),(Mersenne,2);
  ℓ=2 dead cell p≡1(3),α=1,Mersenne p identified, α≥3 rescued via Φ₄. Main BHV task running.

- W6 #05 ((Rmax71), INTEGRATED `lean/Erdos470/Rmax71.lean`, build 3159): **(Rmax71) PROVED**
  modulo 3 finite computations (coordinator rerun mu_check 64/64 PASS; Lean quant lemmas
  w606_* axioms ok): reduction to deficient-relaxed (R71*) via prod_lo≤I(M)<2 (plain relaxed71
  FALSE at D=8925 — essential); D≤10⁸ DFS 1843 deficient D 0 bad; D>10⁸ lift cap-276 trichotomy
  at +47 (27 D-values ≤2205); residual step-cost μ₀=41/20 strengthened + Δ-split 1962 + Padé
  φ≥0.016/h≥0.038; δ=−1 excluded >10⁸ by 12-support recursion. Tight: actual slack_M(49)=75.
  Lean debt remaining: cap-276 enumeration formalization (computation now in Lean-checked form
  partially via RmaxLift general-C lift).
- W6 #02 (BHV cells, INTEGRATED `lean/Erdos470/BhvLoc.lean`, build 3158): a=2,m=4,pmin=7,
  q≥19,ω≥5 CLOSED (deficit D*≥0.120727 vs Σδ≤0.068633 exact) + ω=4,e₇≥3,q∈{19,23} closed.
  BHV: n>30 primitive divisors (Crelle 539 (2001) 75–122); for (p,1) classical Zsigmondy
  suffices (BHV tables never needed; Mathlib 0 hits). Lean location lemmas σ(p^α)∣A·C+B·p +
  prime-index classification (axioms ok, script rerun PASS). Remaining: ω=4 q≥19 general,
  (4,7,7) balanced, (7,4) f≥2. (Session may still run background check; deliverables verified.)
- W6 #01 (Lev centre, INTEGRATED `lean/Erdos470/Disjoint.lean`, build 3157): **Lev/Green–Ruzsa
  route DEAD** (proved obstruction): density holds (N/√X≥5.07) but Lev start A_L≍l²/N exceeds
  pmax by 5.24×–110339× and true A by up to 9.86×10⁶×; hA⇒Σ conversion false ({0,1,l});
  disjoint-partition repair Lean-proved but unusable (N≥2l−2 needed vs N≤l). Seed gap remains
  ThmE-div remainder (δ_G<¼, Hg/Hlayer/Hwidth, Hpair). Coordinator rerun PASS.
- W6 #02-steer (BHV): composite index needed for NO current cell; prime-index forcing via
  PrimDiv.lean suffices (steered; main BHV task still running).

- W6 skeptic #09 (coordinator rerun bhv script PASS): Lev dead corroborated (F1 A_L=4900@X=101
  vacuous kmin>N; true intervals = emergence not Lev). MID-top+ fixed-scale DEAD (fails X=pmax
  by 1e-7..1e-3 everywhere; BIGISO ΣB1(4.8·10¹²)≤1.27·10²³≪P₃ᵐᵃˣ=2.2·10²⁹) — adaptive X*_3
  rescue stands (seg29 255337, seg53 1633909, seg29+7867 1026379 exact). BHV exceptions exactly
  Mersenne ℓ=2 (3,7,31,127), composite only (2,6). (Rmax71) unrestricted false (D=33/35/39,
  outside T2a); T2a-range slack71<0 impossible D≤10⁸ (all relaxed hits F-type I(D)>2, no
  deficient multiple; actual minima slack71 4–8 at D=49). Freak 0 hits; truncated sparse
  prefixes have no E≥M branch after any C·P extension (Q<2).
- WAVE-6 FREEZE (2026-12-26): build 3159 jobs, 52 modules, exactly 10 sorry. External-theory
  verdicts: Lev/Green–Ruzsa DEAD for seed emergence (location+distinctness obstructions proved);
  BHV prime-index elementarized+Lean (PrimDiv), composite BHV unnecessary for current cells;
  S-unit bounds useless vs elementary (quantified); (Rmax71) PROVED math-level (T2a range);
  MID-top+ adaptive-X* rescue (fixed-scale dead). Wave-7 targets: centre seed emergence
  general proof (ThmE-div discharge: δ_G<¼, Hg/Hlayer/Hwidth, Hpair + H-seed propagation to
  X_top), MID-chain j≥4 (H-chain) + H-bridge3 general, (Rmid71 incl e=M) + R1**/non-top-A1/
  direct-at-R general, q-prime remaining cells (a1 balanced ω≥4, a2ω≥4 rest, a≥3ω≥3, (7,4)f≥2),
  tiny PRES6/PRES18/T7/T9′/PRES-t, T2a assembly (Rmax71 done; Base47+Rmid71 owed), Lean debt
  cap-276 enumeration formalization.

## Wave-5 log (2026-12-26, continuation)

- W5 #01 (MID-chain, math+Lean INTEGRATED `lean/Erdos470/Esymm.lean`, build 3040): **universal
  MID-chain thresh-1 FALSE at top scale j=2** (seg29∪{7867}: ratio 0.43673<1; seg53∪{24967}:
  0.99965<1; holds j≥3 even A=pmax; coordinator rerun PASS). Lemma T localisation (m isolated
  primes ⇒ only j≤m+1 fail; Lean E_insert/E2_insert). Centre survives via B1-small (MID-top+
  ΣB1≥P₃^max repair). j≥3 universality open (2-isolated-prime test → skeptic #10).
- W5 #09 (assembly Lean, INTEGRATED `lean/Erdos470/Assembly.lean`, build 3040): conditional
  `main_lemma_of_regimes` (case tree E≤22×RegimeI/II×E≷M via RegimeII_mainLemma) +
  `no_odd_weird_of_mainLemma` (strong induction, expansion step PROVED pseudoperfect_mul_right)
  + tiny Σ lemmas (6=1+5, 18=1+3+5+9/7+11). 8 thms axioms ok. Remaining hyps ledger:
  hRegimeI, hcentre(ht88), hT4, hSmallT (E≥M∧t<88 NEW), htiny, hmain, hbase, hdup (q∣M₀ branch:
  05§4 j≥2 identity false there). Odd-q needed for E-parity (assembly = odd-N regime).
- W5 #07 (assembly math, INTEGRATED `lean/Erdos470/AssemblyT2.lean`, build 3040): **T2 as
  previously stated insufficient**: symmetric band needs slack_N(D)≥2K+23=71 (K=24), not ≥0
  (abstract counterexample S={1,3,5,7,9,15,21,80} slack≥0+low band but gap at 62).
  Corrected T2a (pmax≤23) = Base47+(Rmax71)+(Rmid71 incl e=M)+(margin47) ⟹ E≥24 (tested mins
  98/94/92; unproved). T2b (pmin≤23<pmax): false inputs (K(N)>24) → Assembly-N target.
  Tiny: T8 witness classification PROVED (E=6⟹5∣N; E=18⟹17∣N∨15∣N∨5∧13∨7∧11∨5∧9);
  T5 needed only L2/L4-via-T6; square leaf T7; q=3 T0a. 315/103 re-verified σ=624,d=6,E=6.

- W5 skeptic #10 (coordinator rerun margin1 script PASS): MID-chain j=3 FAILURE confirmed
  two-isolated seg29∪{7867,9651361} (ratio₃=0.43793, fails exactly j=2,3); MID-top+ holds at
  X*=2.589·10⁹ on #01 families (centre survives via partial-level mass, chain route doesn't).
  margin1: knapsack q≤1913, 44k actual-M patterns to q=10⁶ 0 negatives (min slack 99).
  (4,7,7): ω(C)≤3 to 10⁷, ω(C)=4 to 10⁶, 0 hits. Freak: 168k+161k trials 0 hits; recommends
  LB(pmin)≤t over flat ht:88 (adopted as wave-6 restatement candidate).
- W5 #05 (q-prime a=1, INTEGRATED `lean/Erdos470/L42Bal2.lean`, build 3150): simultaneous-split
  identities (δ,β>0 on unitary divisors), mod-3 filters, cross-prime p∤σ(n) (p≠7), forbidden
  pairs at all exponents; ε-product lemma closes ω=4 pmin=11 unconditionally (forced
  (11,13,19,23) then ε-sum contradiction). Multi-strip resolved NEGATIVELY (k<0 compatible:
  C=7,X=91,k=−100 example). Remaining: (4,7,7) balanced ω≥4 (116 sets≤500, primes>500, ω≥5),
  β≥7 m>100 balanced. Axioms ok (coordinator spot rerun).
- W5 #08 (Rmax Lean debt, INTEGRATED `lean/Erdos470/RmaxLift.lean`, build 3149): relaxation
  truncation `w508_Psi_eq_capped` (constant-free) + general-constant lift
  `w508_slackC_lift_general` + 71-instantiation + Ψ'≥2D+47 form; step-cost algebra/Padé.
  89 thms axioms standard-3 (coordinator rerun). FLAG: wave-3 lift `d_p<12p⇒slack≥0` is the
  cap-276 pattern enumeration, NOT an (L′) consequence — finite check + wave4 case assembly
  remain Lean debt (relaxation/lift-algebra now formalized).
- W5 #02 (seed/boundary, math+scripts coordinator-rerun PASS): boundary freak ⟺ Q=⌊cap/d⌋
  prime ∧ f=cap mod d∈[88,LB(pmin)) (interval length <1; per-core P≤Bcore finiteness);
  complete scans seg37/47/41 to Bcore + seg53/61/101 to 2·10⁶: 0 hits; LB(2003)=4259 new.
  Seed: B1(pmax) emergence A≤pmax verified all tested families (ThmE-div conditional: block
  hyps+δ_G≥¼+Mertens). Joint (chain j=2)∨MID-top+ adopted; NEW j=3 failure two-isolated
  seg29∪{7867,5000011} rescued by MID-top+ at X*=4.8·10¹² (×31 margin).
- W5 #06 (q-prime cells, INTEGRATED `lean/Erdos470/L42Cells.lean`, build 3149): cell (i)
  a=2,ω≥4,m=4 subcases CLOSED: pmin=5 (absolute deficit Σδ≤1/125+(2/25)(47/403)) and
  pmin=7,q∈{11,13,17} matched method. script rerun PASS. Remaining: m≥10; m=4 pmin=7 q≥19;
  m=4 pmin≥11; (ii) a≥3ω≥3 untouched; (iii) only (7,4)e≥4a≥5.
- W5 #03 (margin1, INTEGRATED `lean/Erdos470/Margin1.lean`, build 3149): margin1 proved
  q≤1049 (exact-cross knapsack, interval search 0 ambiguous to 1049) + full-pmin q>97
  (Lemma S/T smooth-pair/tail bounds); K=0 unconditional (Lean); 1≤K<pmin failure ⟺
  d(M)∈{1,2}∧M=q+2-ish characterizations (Lean). **margin47**: Ψ'_M(q−1)≥q+47 unconditional
  41≤q≤1049 + full-pmin >997; failures only q<41 patterns (batch-exempt). Residual (R1**):
  α_{pmin}≤t_{pmin}−1 ∧ ⌊M/q⌋≥pmin. Closes Rmid71 BASE e₀<2q (not e=M: needs R2-top71).

- W5 #04 (Rmid JUMP-A1/block, INTEGRATED `lean/Erdos470/JumpA1.lean`, build 3151):
  (R2) top case CLOSED in needed form: direct-top qΨ'_M(⌊M/q⌋)≥d(M)−24 proved (complement
  identity + γδ≤I(co) gap analysis; scan min margin 225 at (135,7)); wave-4 top JUMP form
  unnecessary (Rmid range e<M). **A1⇒top FALSE** (623 admissible non-top; minimal
  M=9561123=3²·11·13·17·19·23,q=29,pair (M/9,M/3), margin +12162147) — residual = non-top A1
  with extras. (R3) canonical JUMP form FALSE (Lean counterexample σ(A)=2A−1,ℓ=4A−3,q=4A−1,
  R=ℓ², fails by 4A²−11A−18; direct bound holds) — correct residual direct-at-R (Lean
  rmid_canonical_direct, Psi_ge_sigma_mul_Psi_div; proved R=p²,p^α; general R/C = gap ineq
  at threshold R/(Aq) resp Cp/q).
- WAVE-5 FREEZE (2026-12-26): build 3151 jobs, 44 modules, exactly 10 sorry.
  Wave-6 targets: (i) centre B1-route: MID-top+/partial-level bridge for j=2,3 failures,
  seed emergence general proof, ht→LB(pmin) restatement + freak existence; (ii) T2a proofs:
  (Rmax71) Ψ'≥2D+47 under pmax≤23 (71-version of wave-4 closure — NOT implied by 24-grace),
  (Rmid71 incl e=M; needs R2-top71), Base47/margin47 (margin47 done 41≤q≤1049+full-pmin);
  (iii) Rmid residuals R1**/non-top-A1/direct-at-R general; (iv) q-prime remaining cells;
  (v) tiny per-leaf lemmas (T5/T6/T7/T0a) + Assembly.lean hypothesis discharge;
  (vi) Lean debt: Rmax cap-276 enumeration + wave4 case assembly formalization.

## Wave-4 log (2026-12-26, continuation)

- W4 #04 (Rmid residuals, INTEGRATED `lean/Erdos470/RmidResid.lean`, build 3037): (R1) margin1
  failure ⇒ Σ_{p|M}p≤q, σ(p^j)≤q+1 ∀pp<q (Lean); margin1 proved all admissible q≤97 (exact-cross
  knapsack); residual q>97 ω≥3 crossing (large-q failure forces d(M)=1). (R2) JUMP-A1: top case
  reduces (Lean canonical identity) to qΨ'_M(⌊M/(bq)⌋)≥d(M)−24 + A1⇒top classification.
  (R3) block decomposition + self-similarity Lean-proved; dichotomy: σ-cap failure + admissibility
  + p>2A+2 ⇒ d(A)=1 (odd almost-perfect); 0 admissible A>1 hard instances in scans.
- WAVE-4 FREEZE (2026-12-26): build 3037 jobs, 36 modules, exactly 10 sorry (unchanged set).
  (R_max) closed at math level (relaxation+lift Lean debt remains). Centre: divisor-batch B1
  route + MID-chain residual + freak/BND (t≥LB(pmin) restatement candidate). q-prime cells left:
  a=1 balanced ω≥4 + β≥7 m>100; a=2 ω≥4; a≥3 ω≥3; (7,4)e≥4a≥5. Rmid (R1)(R2)(R3) residuals
  above. T4-tiny*/d1top leaves. Assembly/tiny T2/T5–T8/T0 untouched this wave.
- W4 skeptic #08 (coordinator rerun of 477 script PASS; certificates in outputs): centre
  falsification NONE — segment freak hunt 87 cores/118,198 pairs t∈[88,300] 0 hits; sparse
  directive hunt 16,804 P-values t∈[88,40000) 0 candidates; F1/F2003 recomputed w/ divisor
  batch at q_max (holes match #01 exactly; t_q0<0 T4 leaf confirmed). NEW universal floor
  LB(pmin): 88 (≤31), 94 (≥37), 227 (≥101), 2230 (≥1009) — flat ht:88 understates except
  pmin≤31 (wave-5 restatement candidate t≥LB(pmin)). (R_max) residual empty to 10¹² (49,832 D,
  relaxed ≥30, suffix-base prune cross-validated). (4,7,7): 310,598 cores ≤10⁶, α≥2 0 hits.
- W4 #03 ((R_max) residual cell, math; scripts coordinator-rerun PASS): residual cell closed
  analytically for D>10⁸ modulo wave-2 relaxation + wave-3 lift (prior verified inputs, math):
  σ(D) is σ of D itself (δ=σ(D)−2D≤5); step-cost μ=c/(Dx)>2 except adding-3 step-0
  (μ=9(I−1), closed by I=57/50 split + Padé log bounds). Combined with lift theorem +
  D≤10⁸ relaxed slack≥30 computation, **no (R_max) cell remains** (math-level; Lean
  formalization of relaxation+lift still outstanding). Residual D≤10¹⁶ characterised:
  all δ≤−16254 (closest D=364508991), 0 near-perfect; relaxed slack ≥119196 certified there.
- W4 #02 (Ψ*-middle, math+scripts coordinator-rerun PASS): restated for divisor batch B1(X)
  (tail=0 outside B1, Ψ-alone proves (G) there; top scales k'=ω−1,ω absorbed under MID-top
  ΣB1−2A+2≥P₂^max). Mirror ⟺ exact MID-scale T(y)≤2−2/y−(d+2A−1)/M; H-chain failure at j ⟺
  thresh-1 failure at co-scale k'=ω−j: e_{k'}Q_{k'−1}≥1+(2A−1)/P^max (exact identity).
  Residual named **MID-chain** (k'∈[κ−1,ω−2]) — wave-5 target. Verified seg29/seg53 all
  scales; F1/F2003 satisfy MID-chain via #01 AM–GM; crude C(cnt,r)/X^r insufficient.
- W4 #01 (sparse centre, INTEGRATED math+`lean/Erdos470/Mirror.lean`, build 3036): corrected
  centre HOLDS on sparse families (no refutation; coordinator rerun of sparse script PASS):
  F1/F2003 proved with A=10362/33010 via divisor batch B1={d≤10⁷} (holes ≤10⁶ force
  A≥2087/4090); size A≤dq,t ∀E-branch q; at q_next>pmax both maximal families have t<0
  (T4 leaf, outside corrected statement). Ψ* sparse failure = prime-batch artefact
  (completion-low fills holes to 20714). New: Bridge Lemma (partial pairs), Chain Lemma
  E_j≥C(ω,j)G^j (AM–GM; margins ≥1.91/4.56, exact 6.96 at j=ω−2), mirror theorem in Lean
  (`psiStarGrowth_iff_mul_gFun`: (G) at D ⟺ Mg(M/D)≥d+2A−1−tail_B(D)). Residual: H-chain
  failure = exact middle; 10007-completion not certified.
- W4 #06 (q-prime a≥2, INTEGRATED `lean/Erdos470/L42Next.lean`, build 3036): **a=4,ω(n)=2
  CLOSED completely**; uniform a≥4,ω=2 reduced to (7,m=4),e≥4,a≥5 (+a=4 closed there too).
  General-a t-equation t·B=R + monotonicity of T=R/B (Lean, axioms ok; script rerun PASS).
  Remaining W-D: a=1 balanced ω≥4; a=2 ω≥4; a≥3 ω≥3; (7,4) e≥4 a≥5.
- W4 #05 (q-prime a=1 balanced, INTEGRATED `lean/Erdos470/L42A1Bal.lean`, build 3034):
  (4,7,7) ω=2 excluded unconditionally (sign classification + signed-divisor check, 0 hits);
  β∈{1,5} ω=3 excluded unconditionally (extends BetaA1 ω≤2; coordinator rerun PASS);
  strip iteration barrier shown by explicit example (δ(77)=81,δ(1771)=327,k=−246).
  Remaining a=1: (4,7,7)/β∈{1,5} balanced ω≥4 (cores>3·10⁸), β≥7 m>100.
- W4 #07 (T4 leaves, INTEGRATED `lean/Erdos470/T4Leaves.lean`, build 3033): T4-tiny* reduced —
  `gcd_eq_one_of_small_residue` (r<29⇒gcd=1), `tiny_char_lt_sixty` (even E<60 representable
  ⟺ (E−1)∣M; good E∈{30,32,38,42,44,48,54}, 22 bad E = pair-non-existence); 71,884-pair exact
  search 0 hits (coordinator rerun PASS). d1top corrected: divisor version (D) unrestricted vs
  prime version (P) needs pmin≥29 (j=4⟺3∣M, j=6⟺5∣M in Lean); only ℓ=3 excludes (j≡2 mod3).
  Support forcing: 3∤M⇒ω≥7; abundancy forces no small prime. Axioms ok.
- W4 #09 (Lean, INTEGRATED `lean/Erdos470/BatchCentre.lean`, build 3032): divisor-batch centre
  v2 — ThmR PsiStar was already batch-general; added W-form/fit-form
  `centre_of_divisorBatch_and_growth`, `growth_iff_fit_divisorBatch`, batch monotonicity,
  `LargeRangeGrowth`/`GrowthBelowThreshold` split + centre corollary, Lemma-3 mirror
  `psiStarGrowth_of_gFun_coDivisor`, `divisorBatchLE {d|M:d≤X}`. 16 thms axioms ok (rerun).
  Remaining hyps: (S) batch seed for chosen B, (G) Ψ*_B growth (sparse/middle), (Sz) size.

## Wave-3 log (2026-12-26, continuation)

- W3 #09 (Lean, INTEGRATED `lean/Erdos470/ThmR.lean`, build 3026): Theorem R assembly —
  `PsiStar M B D = Psi M D + Σ_{s∈B,s≥D}s`, `fit_iff_psiStar` translation to extend_list fit,
  `interval_of_batch_and_growth`, `centre_of_batch_and_growth` (batch witness A, size hyps),
  j=2 pairs bound `2e₂=A²−Q`. 16 thms axioms standard-3 (coordinator rerun). Remaining hyps
  exactly: (S) batch seed, (G/MID) Ψ*-middle, (Sz) size incl. A≤cap−dq (stronger than ht:29≤t).

- W3 #01 (Ψ*-middle math, scripts coordinator-rerun PASS): large range extended D≥M/p₁ →
  D≥M/μ₁₆ (μ_J=min{f|M:Ω(f)>J}; factor ≥29¹⁶) via Lemma-3 smoothing e_r≥C(19,r)/29^r
  (bootstrap s>0.6738, exact-checked); prime-mass extension of small range. Remaining middle:
  D>S_B+P_{<D}−2A+2, D<M/μ₁₆, pairs/j-fold failing; uniform-cap smoothing barrier at r=18.
- W3 #04 (Rmid BASE/JUMP, INTEGRATED `lean/Erdos470/RmidBase.lean`, build 3028): BASE⟺
  Ψ'_M(q−1)+qΨ'_M(⌊e₀/q⌋)≥e₀−24; BASE closed for e₀≤2q+26 modulo margin1 Ψ'_M(q−1)≥q+2
  (margin1 sharp: min 0 at (135,7) — so margin1 as stated is the exact residual (R1));
  unconditional BASE when ⌊e/q⌋≥2 divides M; JUMP⟺Ψ'_N(s)≥e−24; gcd scaling + reduction to
  M/g. Residuals: (R1) margin1 prime-power trade-off, (R2) JUMP-A1 (a=1), (R3) block p>2A+2.
- W3 #02 (seed emergence, INTEGRATED `lean/Erdos470/SeedEmergence.lean`, build 3028):
  Theorem E: emergence A<3G/2≤4G under explicit block hyps (Hg/Hlayer/Hwidth — discharging
  for arbitrary admissible support OPEN); interval-merge Lean lemmas (axioms ok). Freak leaf:
  0 hits in 48 segment cores (16,519 (core,P) pairs, exact); universal A≥88 (87∉Σ ∀pmin≥29,
  Lemma 3 math) ⇒ centre_hypothesis ht strengthened 29→88 in Regime2.lean. Existence of
  t∈[88,A*) freak pair over all M remains open.

- W3 #07 (T4 micro-leaves, INTEGRATED `lean/Erdos470/T4Tiny.lean`, build 3029): tiny window
  E<A ⟺ I−2q/(q+1)<A/(M(q+1)); `gcd_dvd_residue` (tiny ⇒ gcd(M,σM)≤420 for squarefree ≤1
  witness pair — but gcd=1 admissible pair EXISTS (ω=898), so no contradiction); `tiny_char`
  (E∈Σ ⟺ E or E−1 prime subset sum), `tiny_E_le_28` (E≤28 never represented);
  `d1top_equiv` (d=1: representable ⟺ gap j=q−M (or j−1) prime subset sum; NOT equivalent to
  odd-almost-perfect nonexistence except j≤28 subcase). No tiny counterexample (180 core+q
  pairs, 0 hits). Axioms ok. Residuals T4-tiny*, d1top j∈{4,6,...,28} mod-3 leaves.
- W3 skeptic #08 (coordinator rerun EXIT0, certificates in outputs): **seed A≤4Gσ FALSE**
  (admissible M support {29,101}+segment 1009..582937, ω=47642, Gσ=101, A*>1008 ratio>9.98;
  band-gap mechanism unbounded); **Ψ*-middle FALSE for sparse-core batches** (slack*−189622
  at A=1, D=290203=29·10007, Ψ=100582; segment controls pass to 10⁷). Centre route repair
  needed (wave-4): batch beyond primes / A≤pmax not 4Gσ / segment-density hypothesis is NOT
  available (segment theorem gives sparse admissible M too). (R_max): relaxed min 42 to 2·10⁶,
  ≥100 else, no straddle leaf <100. q-prime RE: 4332 cores ≤10⁹ complete m-enum (9.8M) 0 hits.
  (Rmid) BASE admissible min 31, e₀≥2q rare (15/51072, min 67).
- W3 #06 (q-prime a≥2, INTEGRATED `lean/Erdos470/L42A2.lean`, build 3030): **a=2,ω(n)=3
  subcell CLOSED** (756 candidates→109 survivors→m≤2131 bound→23 triples limit class, 16
  exceptional pairs; exact check script coordinator-rerun PASS, 0 solutions) + (11,17) ω=2
  stubborn family all a. Lean identities (omega_three_a2_*) axioms ok. Remaining W-D:
  a=1 ω≥4; a=2 ω≥4; a≥3 ω≥3; a≥4 ω=2 other stubborn families.
- W3 #03 (R_max large-D): gaps (a)(b)(c) CLOSED as computations+algebra: P_j^trunc≥2−24/(p^j d)
  all j (235,380 triples, J(pattern)=0); straddle Jlast=−1 (7,616 triples); L<2 ⇒ q<L/(2−L)
  (Lean `w303_q_lt_of_L_lt_two` appended to Rmax.lean, build 3031; max q-bound 28695);
  combined lift theorem (some p|D with D/p^{v_p(D)}<12p ⇒ slack≥0); relaxed min ≥30 certified
  D≤10⁸ (coordinator rerun partial script PASS). Residual: D>10⁸ ∧ σ(D)<2D+6 ∧ d_p≥12p ∀p|D.
- W3 #05 (q-prime a=1, INTEGRATED `lean/Erdos470/StripBeta.lean`, build 3031): AP route vacuous
  for β≥7 (m=m₀ forced); correct identity q=(2σ(n)−r)/β. Case-B extinct a=1 ⇒ only (4,7,7)
  exception (passes mod filters, killed only in searched cores: 3,874,466 cores ≤3·10⁸, 0 hits,
  e=1∧e≥2; fixed-m≤100 e=1 0 hits). Strip formula β(C)=β(n)+kσ(p^f) (Lean, axioms ok).
  Remaining: balanced a=1 (all stripped cores >3·10⁸), β≥7 m>100 / e≥2 10≤m≤100 outside
  cores, β∈{1,5} unconditional ω≥3.
- WAVE-3 FREEZE: build 3031 jobs, 27 modules, 10 sorry unchanged. Centre route REPAIR needed
  (sparse Ψ* false, A≤4Gσ false): wave-4 targets = sparse-batch centre reformulation,
  Ψ*-middle residual (D<M/μ₁₆), R_max residual cell, Rmid (R1)(R2)(R3), q-prime remaining cells,
  T4-tiny*/d1top mod-3 leaves, assembly/tiny.

Build: `lake build` green, **3025 jobs**, 24 modules in `lean/Erdos470/`. Placeholder scan:
exactly **10 `sorry`** (Lemma42.lean×6: lemma42, lemma42_re, beta_one, beta_five, r0_large,
lemma42_a1 — all now q-prime forms; Main.lean×3: tiny_pair_excess (+Odd q), main_lemma,
no_odd_weird; Regime2.lean×1: centre_hypothesis, E≥M∧t≥29 branch). No new module carries sorry;
every integrated module axiom-audited (standard 3 only) by coordinator rerun.

Wave-2 chair verdicts (prosecution /tmp/opencode/wave2_01_prosecution.md, coordinator-rerun
P-A2: min S_trunc = 352/175 > 2 over 2,512,344 triples; skeptic wave2_02_skeptic.md):
most-reducing single lemma family = Ψ*-growth (BatchSeed+Middle-G) — closes W-C, most of W-E,
and W-F E≥24 assembly bypassing W-A/W-B there. Believed false: W-C with only ht:29≤t
(freak leaf t∈[29,A*) construction sketched by prosecution; skeptic concurs plausibly false).

Exact remaining gaps (wave-3 targets, each a named new lemma):
1. W-A (R_max): large-D sup-I bound (D>200000; prosecution gaps (a) partial sums P_j j≤J,
   (b) straddle patterns L_lo<2≤L_sup, (c) L<2 bounded-j; P-A2 proved for L_lo≥2,d<12p).
2. W-B (Rmid): BASE at first divisor ≥q + JUMP consecutive steps (propagation proved).
3. W-C centre: (E) batch-seed emergence A≤4Gσ after σ-gap, (MID) Ψ*-middle subrange,
   (BND) t≥A window; ht-only form plausibly false.
4. W-D q-prime Lemma42_RE: a=1 ω≥4 (β/r0), a=2 ω≥3, a≥3 ω≥3, a≥4 ω=2 stubborn families
   (mod filters provably insufficient; must use q=2m−1 prime essentially).
5. W-E/T4: T4-tiny (E<A) + T4-d1top (d=1) modulo interval H.
6. W-F: assembly T2 ((★_N) via R_max+Rmid+repaired §1.2a) + tiny T5–T8/T0.
Refuted-and-corrected statements this campaign: (R)@pmin≤23, (Rdef), centre (E<M and t<29
forms), startup divisibility, B′⇒growth, tied doubling, Tenenbaum localization,
Lemma42 (q-composite), lemma42_re (m<3 and q-composite), tiny_pair_excess (q=2),
§1.2a margin, inventoryClaim. Scratch: /tmp/opencode/{debate470.md,swarm470_*,wave2_*}.

## Method stance

Proof only. No heavy computation and no `native_decide` scaffold may carry a theorem.
Computation is permitted solely as a *diagnostic*, never as the reason a statement is true.
Every step is derived from first principles and then machine-checked in Lean.
