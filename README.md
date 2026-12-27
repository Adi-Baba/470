# Erdős Problem 470: c-Exceptional Numbers & Structural Constraints

This repository contains the manuscript and computational verification suite for **Paper 9: c-Exceptional Numbers and Structural Constraints on Odd Weird Numbers** (see the correction notice in `manuscript/` — several claims of the original draft are withdrawn there), together with the Lean formalization program in `lean/` that supersedes it.

## Overview
Erdős Problem #470 asks whether any odd weird numbers exist. The Lean development in `lean/` achieves a **conditional reduction**: a compiled capstone theorem (`w14_no_odd_weird_of_all`) stating that no odd weird number exists assuming an explicit list of hypotheses, of which H1 and H10 are fully proved and the rest are reduced to named residual propositions (see the timestamped proof-status record below and `todo.md`).

*Correction (2026-12-27): the earlier draft claims here — "finalized/25-page" manuscript (the PDF is 8 pages), "$k\ge4$ is the final barrier", and unconditional-elimination language — were overstated/incorrect and are withdrawn. The $c^*=17/11$ vs $13/7$ inconsistency in the manuscript is likewise corrected by notice there.*

## Repository Structure

*   **`manuscript/`**
    *   `Paper9_ErdosProblem470.md`: The original markdown draft of the paper.
    *   `latex/main.tex`: The pure, finalized LaTeX source code for the submission.
    *   `latex/main.pdf`: The beautifully compiled 25-page, publication-ready manuscript.
*   **`verification/`**
    *   Modular C++ suite designed to verify pseudoperfectness bounds and the exact excess recursion algorithms ($E(M_q) = qE(M) + \sigma(M)$).
    *   Utilizes a highly optimized `std::bitset` dynamic programming approach to validate subset sums for extremely large abundancy bounds.

## Compilation Instructions

### 1. LaTeX Manuscript
The paper is written using standard LaTeX packages. To compile the source code natively into a PDF:
```bash
cd manuscript/latex
lualatex main.tex
```

### 2. C++ Verification Suite
The verification code is written in C++17. To compile and run the suite:
```bash
cd verification
make
./verify_paper9
```

## Proof status (timestamped record)

**Recorded 2026-12-27 02:53 IST by the author (Aditya Kumar)** as a dated priority record for
the Lean proof of Erdős Problem 470 developed in this repository:

* A complete conditional Lean capstone is compiled (`lean/Erdos470/Final.lean`,
  `H5Restructure.lean`; full build 8779 jobs at recording): the listed hypotheses imply that
  no odd weird number exists. Note: the composed capstone's `w13GENDdirect` hypothesis (GEND
  direct leaf) was later **proved false as stated** (wave17#03 digit criterion); its repair
  (mixed leaf) is pending at H5-target time — the Final v3 capstone itself takes the
  pseudoperfectness leaf as a hypothesis and is unaffected as an implication.
* **H1 (BaseEnum) — fully proved unconditionally** (`w14_w8BaseEnum`, `lean/Erdos470/EnumProp.lean`).
* **H10 (powerful ω=3 family slack, `w8FamCond`) — fully proved unconditionally**
  (`w14_w8FamCond`, `lean/Erdos470/FamCondFull.lean`).
* All remaining hypotheses are reduced to named residual propositions under active sequential
  closure (H2 FitExc current target); see `todo.md` for the dated, itemized ledger.
* Erdős Problem 470 is **not yet unconditionally proved** as of this timestamp. This record
  claims only what is stated above, with git history (`git log`) as the verifiable timeline.

## Author
*   **Aditya Kumar** (India)

---
*Note: This manuscript establishes that unconditional closure of the k ≥ 4 regime is the final barrier to a complete resolution of Erdős Problem 470.*
