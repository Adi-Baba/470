import Erdos470.Defs
import Erdos470.Sigma
import Erdos470.Parity
import Erdos470.QuasiMiss
import Erdos470.Fringe
import Erdos470.Lemma42

/-!
# Main Lemma and final statement — with the explicit list of open steps

`18_gap6.md` closes the reduction chain:

> **Main Lemma.** `M` odd deficient, `q` prime `∤ M`, `2q/(q+1) < I(M) < 2`
> ⟹ `Mq` pseudoperfect.

and with `05 §4` (reduction to the Main Lemma) plus `07 T3` (`k ≤ 3` prime factors)
this yields *no odd weird number exists* (Erdős #470).

In Lean only the elementary layer is proved so far; the statements below are
`sorry` and constitute the formalisation backlog, in dependency order.

| # | statement | status | `todo.md` |
|---|---|---|---|
| 1 | `sigma_odd_iff_square` (Lemma 2.1, converse) | **proved** | #2, #5 |
| 2 | `divisor_congr` (F1), `residue_congr` (F2) | **proved** | #5 |
| 3 | `beta_one`, `beta_five`, `r0_large` | `sorry` | #1, #5b |
| 4 | `lemma42`, `lemma42_re`, `lemma42_a1` | `sorry` | #1 |
| 5 | `GAP3` (`13 §1` band) | not yet a Lean declaration | #5 |
| 6 | `GAP4` (`16`, `E = 2` impossible) | not yet a Lean declaration | #5 |
| 7 | `GAP5` (`17`, `K ≤ 23`, incl. the `5 ∤ M` rows) | not yet a Lean declaration | #3, #5 |
| 8 | `GAP6` (`18`, tiny pairs) | not yet a Lean declaration | #5 |
| 9 | `tiny_pair_excess` (`Theorem 5.1`, `E ∈ {6, 18}`) | `sorry` | #1, #2 |
| 10 | `main_lemma` → `no_odd_weird` | `sorry` | #5 |
| 11 | `Regime2.centre_hypothesis` (Regime II) | `sorry` | #2 |

Total: **10 open `sorry` declarations** (`Lemma42` 6, `Main` 3, `Regime2` 1);
everything else in the package is proved.

**Corrections made while formalising.**  Several skeleton statements were missing
hypotheses and were literally false; they now carry the hypotheses that the research
text uses:

* `short_hyp` F1 had the factorization arguments swapped (fixed in `QuasiMiss`);
* `lemma42`/`lemma42_re` need `Odd M`, `3 ∣ M` **and** `Even (deficiency M)`:
  without the last two they are equivalent to the **open** odd-almost-perfect
  problem (`20_lemma42_omega4.md §1`; Lean
  `Lemma42.lemma42_unrestricted_forbids_odd_almost_perfect`).  `beta_five`/`r0_large`
  need the base condition
  `6β ≤ 3n`, `tiny_pair_excess` needs `Odd M` and the tiny bound `E ≤ 22`,
  `main_lemma` needs `Odd M`;
* `centre_hypothesis` had dropped *all* of its hypotheses and was false for e.g.
  `M = 9`; it now states the intended existence of the centre interval under
  oddness, deficiency, `p_min ≥ 29` and admissibility.
-/
namespace Erdos470

/-- `18_gap6.md §5`, Theorem 5.1: every tiny pair has excess `6` or `18`.

The oddness and the *tiny* bound `E ≤ 22` are essential: e.g. `M = 4`, `q = 3` has
`E = 4`, and `M = 135`, `q = 7` has `E = 30`.

**Correction 2026-12-26 (wave-2 skeptic chair, exact):** oddness of `q` is also essential —
`M = 15, q = 2` satisfies every other hypothesis (`σ = 24, d = 6, 4/3 < I < 2`) but
`E = 12 ∉ {6, 18}` (in fact `M = 3p, q = 2` gives `E = 12` generally).  In the application
`N` odd forces `q` odd; hypothesis `hqodd` added. -/
theorem tiny_pair_excess (M q : ℕ) (hq : q.Prime) (hqodd : Odd q) (hqn : ¬ (q ∣ M)) (hM0 : 0 < M)
    (hM : Odd M) (hM1 : M ≠ 1) (hdef : 0 < deficiency M)
    (hIlo : (2 * q : ℚ) / (q + 1) < I M) (hIhi : I M < 2)
    (hE0 : 0 ≤ 2 * M - (q + 1) * deficiency M)
    (hE22 : 2 * M - (q + 1) * deficiency M ≤ 22) :
    2 * M - (q + 1) * deficiency M = 6 ∨ 2 * M - (q + 1) * deficiency M = 18 := by
  sorry

/-- The Main Lemma of `18_gap6.md`. -/
theorem main_lemma (M q : ℕ) (hq : q.Prime) (hqn : ¬ (q ∣ M)) (hM0 : 0 < M)
    (hM : Odd M) (hdef : 0 < deficiency M) (hIlo : (2 * q : ℚ) / (q + 1) < I M)
    (hIhi : I M < 2) :
    Pseudoperfect (M * q) := by
  sorry

/-- Erdős #470: no odd weird number. -/
theorem no_odd_weird (n : ℕ) (hn : Odd n) (hw : Weird n) : False := by
  sorry

end Erdos470
