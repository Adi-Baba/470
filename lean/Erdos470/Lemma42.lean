import Erdos470.QuasiMiss
import Erdos470.Parity

/-!
# Lemma 4.2 (`19_lemma42b.md`) — the one open lemma

**Lemma 4.2 (as first stated — but see the correction below).** If `M` is odd and
deficient, `d = 2M − σ(M)`, `m ≥ 3` and `M = m·d + r` (equivalently
`m·σ(M) = (2m−1)M + r`), then `r ∉ {5, 7, 11}`.  **This form is not provable** (it is
equivalent to an open problem); the corrected statement adds `3 ∣ M` and `Even (deficiency M)`.

The two forms that are actually needed downstream (`18_gap6.md`):

* `lemma42_re` — the *RE form*: if `3 ∤ m` and `3 ∤ deficiency M` then `r ≥ 13`.
  Together with `corollary_3_3` this closes the tiny pairs.
* `lemma42_a1` — the `a₁ = v₃(M) = 1` instance, which `19_lemma42b.md §4` reduces to
  the three sub-goals `beta_one`, `beta_five`, `r0_large` stated below.

Everything proved so far about that case (`Erdos470.QuasiMiss`):

* `beta n = 3n − 2σ(n)`, `deficiency (3n) = 2·beta n` (`a1_deficiency`),
* `2·beta n ∣ 3n − r`, i.e. `r ≡ 3n (mod 2·beta n)` (`a1_residue`),
* the master equation `4m·σ(n) = 3(2m−1)·n + r` (`a1_master`).

## The `ω ≥ 4` obstruction (audit, `20_lemma42_omega4.md`)

The *unrestricted* statement above — odd `M`, `m ≥ 3`, no other hypothesis — is
**not provable with current mathematics**: the `d = 1` branch is exactly the
classical *odd almost-perfect* problem (`σ(M) = 2M − 1`, `M` odd), which is open.
An odd almost-perfect `M ≥ 8` yields a quasi-miss with residue `5` and
`m = M − 5 ≥ 3` (`quasiMiss_of_almostPerfect`), so the unrestricted Lemma 4.2 would
imply that no odd almost-perfect number `> 1` exists
(`lemma42_unrestricted_forbids_odd_almost_perfect`).

The research notes thought to remove this branch with Theorem A1 (`09_last_two_lemmas.md`)
and Lemma 2.2′ (`18_gap6.md`), but **both proofs use the minimisation fallacy already
retracted as Tool 5.0** (`19_lemma42b.md §5`): `∏(1+1/p)` is *not* bounded below by its
value at the smallest primes, and `I(3²5²11²) = 1.9687 < 2 < I(3²5²7²)`. Lemma 2.2′ is
even false as stated: `M = 3003² = 3²7²11²13²`, `d = 819`, `r = 0`, `m = 11011` is an odd
square quasi-miss with `0 ≤ r ≤ 11`, `m ≥ 6`.

The obstruction is the *odd-deficiency* (`d` odd ⟺ `M` a square) case. Hence the honest,
self-contained core is obtained by requiring `Even (deficiency M)` (`M` not a square),
together with `3 ∣ M` (Lemma 4.1 of `18_gap6.md`). That is the form stated below; its
`ω ≤ 3` part is proved in `19_lemma42b.md §5.2–§5.5`, and its `ω ≥ 4` part is the genuine
remaining Diophantine gap (`20_lemma42_omega4.md §6`).

**Statement corrections (found by formalisation).**

* `lemma42` and `lemma42_re` need `Odd M`, `3 ∣ M` and `Even (deficiency M)` — without
  them they embed the open odd-almost-perfect problem (see above);
* `beta_five` and `r0_large` need the *base* condition `m0 ≥ 3`, encoded as `6β ≤ 3n`;
* `lemma42_a1` needs no extra parity hypothesis: for `M = 3n` with `3 ∤ n` one has
  `deficiency (3n) = 2·beta n`, automatically even, so no square/almost-perfect branch
  exists there.

With these hypotheses the statements are consistent with the exhaustive data.
-/
namespace Erdos470

/-- **Proposition 1.1 of `20_lemma42_omega4.md`.**  An odd almost-perfect number
`M` (`σ(M) = 2M − 1`) with `M ≥ 8` is a quasi-miss with residue `5` and `m = M − 5`.

This is the reduction that makes the *unrestricted* Lemma 4.2 at least as hard as the
open odd-almost-perfect problem. -/
theorem quasiMiss_of_almostPerfect {M : ℕ} (hM : Odd M) (h : sigma M = 2 * M - 1)
    (h8 : 8 ≤ M) : QuasiMiss M 5 (M - 5) := by
  refine ⟨by omega, ?_⟩
  rw [h]
  obtain ⟨t, ht⟩ : ∃ t, M = t + 8 := ⟨M - 8, by omega⟩
  subst ht
  have e1 : t + 8 - 5 = t + 3 := by omega
  have e2 : 2 * (t + 8) - 1 = 2 * t + 15 := by omega
  have e3 : 2 * (t + 3) - 1 = 2 * t + 5 := by omega
  rw [e1, e2, e3]
  ring

/-- The `m` of `quasiMiss_of_almostPerfect` is `≥ 3`. -/
theorem quasiMiss_of_almostPerfect_m {M : ℕ} (h8 : 8 ≤ M) : 3 ≤ M - 5 := by omega

/-- **Corollary 1.2 of `20_lemma42_omega4.md`.**  The *unrestricted* Lemma 4.2
(`3 ≤ m`, `Odd M`, conclusion `r ≠ 5`) would rule out every odd almost-perfect
number `> 1`.  Since their existence is open (MathWorld), the unrestricted form
cannot be proved; this is why `lemma42` below carries `3 ∣ M` and `Even (deficiency M)`. -/
theorem lemma42_unrestricted_forbids_odd_almost_perfect
    (h42 : ∀ M r m, QuasiMiss M r m → 3 ≤ m → Odd M → r ≠ 5)
    {M : ℕ} (hM : Odd M) (h : sigma M = 2 * M - 1) (h8 : 8 ≤ M) : False := by
  have hq := quasiMiss_of_almostPerfect hM h h8
  exact h42 M 5 (M - 5) hq (quasiMiss_of_almostPerfect_m h8) hM rfl

/-- **Proposition 1.3 of `20_lemma42_omega4.md`.**  Deficiency `1` on an odd `M` forces
`M` to be a square (the `d = 1` instance of `d` odd `⟺` `M` a square). -/
theorem deficiency_one_imp_square {M : ℕ} (hM : Odd M) (h : deficiency M = 1) :
    ∃ s, M = s ^ 2 := by
  have hz : (sigma M : ℤ) = 2 * (M : ℤ) - 1 := by
    unfold deficiency at h; linarith
  have hnat : sigma M = 2 * M - 1 := by omega
  have hodd : Odd (sigma M) := by
    rw [hnat]
    obtain ⟨t, ht⟩ := hM
    exact ⟨2 * t, by omega⟩
  exact (sigma_odd_iff_square M hM).mp hodd

/-- **The `a₁ = 1` eigen-relation** (`20_lemma42_omega4.md §6.1`): for `M = 3n`, `3 ∤ n`,
`n·(4m − 6) = 8m·(σ(n) − n) − 2r`.  This is the exact identity behind the `ω ≥ 4`
analysis; it is equivalent to `a1_master`. -/
theorem a1_eigen {n r m : ℕ} (h : QuasiMiss (3 * n) r m) (hn : ¬ (3 ∣ n)) (hm : 0 < m) :
    (n : ℤ) * (4 * (m : ℤ) - 6) = 8 * (m : ℤ) * ((sigma n : ℤ) - (n : ℤ)) - 2 * (r : ℤ) := by
  have hm1 := a1_master h hn
  have hcast : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : (1:ℕ) ≤ 2*m)]; push_cast; ring
  have key : 4 * (m : ℤ) * (sigma n : ℤ) = 3 * (2 * (m : ℤ) - 1) * (n : ℤ) + (r : ℤ) := by
    have hc : ((4 * m * sigma n : ℕ):ℤ) = ((3 * (2*m-1) * n + r : ℕ):ℤ) := by rw [hm1]
    push_cast at hc
    rw [hcast] at hc
    exact hc
  linarith

/-- **Lemma 4.2** (corrected, self-contained core): no quasi-miss residue in
`{5, 7, 11}` for an odd, **`3`-divisible, non-square** deficient `M` (`m ≥ 3`).

The `3 ∣ M` and `Even (deficiency M)` hypotheses are essential: without them the
statement embeds the open odd-almost-perfect problem (see
`lemma42_unrestricted_forbids_odd_almost_perfect`).  The `ω ≤ 3` sub-case is proved in
`19_lemma42b.md §5.2–§5.5`; the `ω ≥ 4` sub-case is the genuine open Diophantine core
(`20_lemma42_omega4.md §6`).

**Correction 2026-12-26 (wave-1 swarm #08, exact):** primality of `2m − 1` is also essential.
Counterexample to the previous form: `M = 3²·5²·11²·245023 = 6670751175`, `σ(M) = 13133041376`,
`d = 208460974` (even), `m = 32`, `r = 7`: `M = 32d + 7`, `ω(M) = 4`, but `2m − 1 = 63` is
composite.  In the application `m = (q+1)/2` with `q` prime (`Defs.lean` docstring), so the
hypothesis `hq : (2m − 1).Prime` is added; the q-prime variant remains open. -/
theorem lemma42 {M r m : ℕ} (h : QuasiMiss M r m) (hM : Odd M)
    (hM3 : (3 : ℕ) ∣ M) (hm : 3 ≤ m) (hde : Even (deficiency M))
    (hq : Nat.Prime (2 * m - 1)) :
    r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 := by
  sorry

/-- **Lemma 4.2, RE form** (corrected, `18_gap6.md` Lemma 4.2): for an odd,
**`3`-divisible, non-square** deficient `M`, if `3 ∤ m·d` then `r ≥ 13`.

The `3 ∣ M` and `Even (deficiency M)` hypotheses are essential: they isolate the
non-square core.  Without them the statement embeds the open odd-almost-perfect problem
(as `r = 5 < 13` would follow from any odd almost-perfect `M`).  The `3 ∤ M` branch is
*not* covered here: it is unprovable in general for the same reason
(`20_lemma42_omega4.md §1`).

The oddness hypothesis cannot be dropped: `M = 4`, `d = 1`, `m = 4`, `r = 0`
satisfies the quasi-miss equation with `3 ∤ m` and `3 ∤ d`.

**Correction 2026-12-26 (wave-1 swarm #07, exact):** the bound `3 ≤ m` is also essential —
as previously stated (only `0 < m`) the lemma is FALSE: `M = 21, m = 1, r = 11`
(`σ = 32, d = 10`) and `M = 1971 = 3³·73, m = 2, r = 7` (`σ = 2960, d = 982`) both satisfy
`3 ∤ m·d` with `r < 13`.  The hypothesis `hm3` below repairs that issue.

**Correction 2026-12-26 (wave-1 swarm #08, exact):** primality of `2m − 1` is essential too:
`M = 3²·5²·11²·245023`, `m = 32`, `r = 7` satisfies every other hypothesis (incl. `3 ∤ m·d`,
`3 ≤ m`) with `r < 13`, but `2m − 1 = 63` is composite.  Hypothesis `hq` added; in the
application `2m − 1 = q` is prime by construction. -/
theorem lemma42_re {M r m : ℕ} (h : QuasiMiss M r m) (hm : 0 < m) (hm3 : 3 ≤ m)
    (hq : Nat.Prime (2 * m - 1)) (hdef : 0 ≤ deficiency M)
    (hM : Odd M) (hM3 : (3 : ℕ) ∣ M) (hde : Even (deficiency M)) (h1 : ¬ ((3 : ℕ) ∣ m))
    (h2 : ¬ ((3 : ℕ) ∣ Int.toNat (deficiency M))) : 13 ≤ r := by
  sorry

/-! ### The `a₁ = 1` case: three open sub-goals (`19_lemma42b.md §4.3`) -/

/-- With `β = 1` one has `2σ(n) = 3n − 1`; the only `3`-free solution is `n = 1`,
which gives `m0 = 1 < 3`, so no residue `5, 7, 11` can wrap around. -/
theorem beta_one {n : ℕ} (hn : ¬ (3 ∣ n)) (h : beta n = 1) : sigma n = 1 := by
  sorry

/-- With `β = 5` one has `2σ(n) = 3n − 5`, and the residues `3n (mod 10) ∈ {1, 5, 7}`
cannot occur **at a base** (`m0 ≥ 3`, encoded as `6β ≤ 3n`).

The base hypothesis is essential: `n = 7` has `β = 5` and `3n mod 10 = 1`, but
`m0 = 2 < 3` (so it does not give a solution with `m ≥ 3`). -/
theorem beta_five {n : ℕ} (hn : ¬ (3 ∣ n)) (h : beta n = 5)
    (hbase : 6 * beta n ≤ (3 : ℤ) * n) :
    ¬ ((3 * n) % 10 = 1 ∨ (3 * n) % 10 = 5 ∨ (3 * n) % 10 = 7) := by
  sorry

/-- The minimal residue `r0 = 3n (mod 2β)` of an `a₁ = 1` base (`β ≥ 7`, `m0 ≥ 3`) is
never in `{1, 5, 7, 11, 13, 17, 19, 23}`; verified for all `n < 10⁸` (`a1mod`),
conjecturally `r0 ≥ 25` whenever `3 ∤ r0`.

The base hypothesis is essential: `n = 13` has `β = 11` and `r0 = 17`, but
`m0 = 1 < 3`; similarly `n = 19` (`r0 = 23`, `m0 = 1`). -/
theorem r0_large {n : ℕ} (hn : ¬ (3 ∣ n)) (hβ : 7 ≤ beta n) (hn0 : 0 < n)
    (hbase : 6 * beta n ≤ (3 : ℤ) * n) :
    ¬ ((3 * n) % (2 * beta n) = 1 ∨ (3 * n) % (2 * beta n) = 5
      ∨ (3 * n) % (2 * beta n) = 7 ∨ (3 * n) % (2 * beta n) = 11
      ∨ (3 * n) % (2 * beta n) = 13 ∨ (3 * n) % (2 * beta n) = 17
      ∨ (3 * n) % (2 * beta n) = 19 ∨ (3 * n) % (2 * beta n) = 23) := by
  sorry

/-- **Lemma 4.2 for `a₁ = 1`** (`M = 3n`, `3 ∤ n`): the instance analysed in
`19_lemma42b.md §4`.

No parity hypothesis is needed here: `deficiency (3n) = 2·beta n` (`a1_deficiency`) is
automatically *even*, and `3 ∤ n` makes `v₃(M) = 1` odd, so `M = 3n` is never a square.
Thus this case has no odd-almost-perfect branch, and the `m ≥ 3` form is honest.

**Correction 2026-12-26 (wave-1 swarm #08):** hypothesis `hq : (2m − 1).Prime` added to match
the application (`m = (q+1)/2`, `q` prime) and the corrected `lemma42`/`lemma42_re` above.
No `a₁ = 1` counterexample is known (β-scans to `10⁹` clean), but the q-prime hypothesis is
what downstream tiny-pair arguments actually have. -/
theorem lemma42_a1 {n r m : ℕ} (h : QuasiMiss (3 * n) r m) (hm : 3 ≤ m) (hn : ¬ (3 ∣ n))
    (hq : Nat.Prime (2 * m - 1)) :
    r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 := by
  sorry

end Erdos470
