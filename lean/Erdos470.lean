import Erdos470.Defs
import Erdos470.Sigma
import Erdos470.Parity
import Erdos470.QuasiMiss
import Erdos470.Fringe
import Erdos470.Regime2
import Erdos470.Regime1Base
import Erdos470.Lifting
import Erdos470.Lemma42
import Erdos470.Main

/-!
# Erdős Problem 470 — no odd weird numbers

Top-level module.  It only imports the layers below; the mathematics is in
`research/ANALYSIS_and_PROOF/` (`05`–`19`), the open steps are listed in
`Erdos470/Main.lean` and in `todo.md`.

Build/verify from `lean/`: `./check.sh` (uses `lake env lean` module by module,
because `lake build` is broken in this environment).
-/
