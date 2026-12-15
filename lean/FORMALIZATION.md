# Erdős #470 — formalisation status (Lean 4)

This directory machine-checks the *elementary and structural* part of the research
notes in `../research/`.  It is **not** a complete proof of Erdős #470: the
non-elementary inputs are still isolated as explicit `sorry`s, and two of them are
open in the research notes themselves.  The purpose of the development is to make
the reduction chain, the definitions, and every elementary lemma precise, and to
stop false intermediate statements from entering the chain.

Build with

```bash
cd lean
./check.sh
```

Current result: **0 errors, 10 `sorry`** (`Lemma42` 6, `Main` 3, `Regime2` 1).
`Parity` and `QuasiMiss` have **0 `sorry`** (previously 1 + 2).

## Module map

| module | content | status |
|---|---|---|
| `Erdos470/Defs.lean` | `sigma`, `deficiency`, `Deficient`, `I`, `Pseudoperfect`, `Weird`, `QuasiMiss` | proved |
| `Erdos470/Sigma.lean` | elementary `σ`, multiplicativity, `σ(3n) = 4σ(n)` | proved |
| `Erdos470/Parity.lean` | Lemma 2.1: for odd `n`, `σ(n)` odd ⇔ `n` is a square (both directions) | **proved** |
| `Erdos470/QuasiMiss.lean` | quasi-miss identities, `a₁ = 1` reduction, and the congruences F1/F2 | **proved** |
| `Erdos470/Fringe.lean` | coverage core, exact excess identity, complement trick | proved |
| `Erdos470/Regime1Base.lean` | `ω(M) = 1, 2` exclusions, `(★)` base cases | proved |
| `Erdos470/Omega3.lean`, `Omega4.lean` | `ω(M) = 3` divisor bands (support classes `{3,5}`, `{3,7}`, `{5,7}`) | proved |
| `Erdos470/Lifting.lean` | lifting inequality `(L′)` | proved |
| `Erdos470/Regime2.lean` | subset-sum machinery; `centre_hypothesis` | 1 `sorry` |
| `Erdos470/Lemma42.lean` | Lemma 4.2 and the `a₁ = 1` sub-goals | 6 `sorry` |
| `Erdos470/Main.lean` | Theorem 5.1 (tiny pairs), Main Lemma, final statement | 3 `sorry` |
| `Erdos470/Contradiction.lean` | the `(R)` proof-by-contradiction scaffolding | proved, with `inventoryClaim` as a hypothesis |

## What was newly formalised

* `sigma_odd_iff_square` (Lemma 2.1, converse).  An odd product has all factors
  odd, and the prime-factor product formula for `σ` makes oddness equivalent to
  every exponent `v_p(n)` being even; then `n = (∏ p^{v_p(n)/2})²`.
* `divisor_congr` (F1): for a prime `p`, `d(M) + σ(M/p^{v_p(M)}) ≡ 0 (mod p)`.
  Proof: `M = p^a·u` with `u = M/p^a`, `σ(M) = σ(p^a)σ(u)`, and `σ(p^a) ≡ 1`.
* `residue_congr` (F2): if `3^{a+1} ∣ M` then `r ≡ m·σ(M/3^a) (mod 3)`.
  Proof: `σ` on the `3`-part of `M` is `≡ 1 (mod 3)`, and `3 ∣ M` kills the
  `(2m−1)M` term.
* `quasiMiss_of_almostPerfect`, `quasiMiss_of_almostPerfect_m` (`Lemma42`):
  an odd almost-perfect `M ≥ 8` (`σ M = 2M − 1`) is a quasi-miss with `r = 5`,
  `m = M − 5 ≥ 3`.
* `lemma42_unrestricted_forbids_odd_almost_perfect` (`Lemma42`): the *unrestricted*
  Lemma 4.2 would rule out every odd almost-perfect number `> 1`, so it cannot be
  proved with current mathematics.  This justifies the corrected hypotheses.
* `deficiency_one_imp_square` (`Lemma42`): deficiency `1` on odd `M` forces
  `M = s²` (via `sigma_odd_iff_square`).
* `a1_eigen` (`Lemma42`): the `a₁ = 1` eigen-relation
  `n·(4m − 6) = 8m·(σ n − n) − 2r`, equivalent to `a1_master`.

## Statement corrections (important)

While formalising, several skeleton statements turned out to be **false as written**
because hypotheses present in the prose were missing.  They have been corrected;
the counterexamples live in the docstrings.

| declaration | missing hypothesis | counterexample to the old form |
|---|---|---|
| `divisor_congr` | factorization arguments swapped | old `M / p^{p.factorization M}` was not the `p`-complement |
| `lemma42`, `lemma42_re` | `Odd M`, `3 ∣ M`, `Even (deficiency M)` | `M = 8, m = 3, r = 5`; `M = 4, m = 4, r = 0`; and the `d = 1` branch embeds the **open** odd-almost-perfect problem (see `lemma42_unrestricted_forbids_odd_almost_perfect`) |
| `beta_five` | base condition `m0 ≥ 3` (`6β ≤ 3n`) | `n = 7` (`β = 5`, `3n mod 10 = 1`, `m0 = 2`) |
| `r0_large` | base condition `m0 ≥ 3` (`6β ≤ 3n`) | `n = 13` (`β = 11`, `r0 = 17`, `m0 = 1`) |
| `tiny_pair_excess` | `Odd M` and tiny bound `E ≤ 22` | `M = 4, q = 3` (`E = 4`); `M = 135, q = 7` (`E = 30`) |
| `main_lemma` | `Odd M` | required by the reduction in `05 §4` |
| `centre_hypothesis` | all of its hypotheses were dropped | `M = 9`, `A = 0`: `2 ∉ Σ{1,3}` |

With the corrected hypotheses the statements agree with the exhaustive scans
recorded in the research notes.

## What is still open (and why #470 is not proved here)

The remaining `sorry`s are exactly the inputs that the research notes mark as open
or as verified-only:

1. `Lemma42`: the **corrected** Lemma 4.2 (`r ∉ {5,7,11}` for odd, `3`-divisible,
   non-square deficient `M`, `m ≥ 3`).  The notes prove only the `ω(M/3^a) ≤ 3` part;
   `ω ≥ 4` and the `3 ∤ M` branch are open (`20_lemma42_omega4.md`).  The unrestricted
   form is *not* a valid obligation — it is equivalent to the open odd-almost-perfect
   problem (`lemma42_unrestricted_forbids_odd_almost_perfect`).
2. `beta_one`, `beta_five`, `r0_large`: the `a₁ = 1` sub-goals.  `r0_large`
   (Conjecture S1) is explicitly a conjecture, verified to `n < 10⁸`.
3. `Regime2.centre_hypothesis`: the Regime-II divisor-density estimate
   (`p_min(M) ≥ 29`); the notes call it "hard (real analysis)".
4. `Main.tiny_pair_excess` and `Main.main_lemma`: the assembly steps depending on
   the above.
5. GAP 3–GAP 6 of `PROOF_STATUS.md` are not yet separate Lean declarations.

Consequently `Erdos470.no_odd_weird` remains a `sorry`-terminated theorem.  A
`sorry` in Lean is an unchecked assumption, so **the build does not certify
Erdős #470**; it certifies the surrounding elementary development and records the
exact frontier.
