import Erdos470.Defs
import Erdos470.Sigma
import Erdos470.Parity
import Erdos470.QuasiMiss
import Erdos470.Fringe
import Erdos470.Regime2
import Erdos470.CentreBridge
import Erdos470.CentreNecessity
import Erdos470.BatchSeed
import Erdos470.ThmR
import Erdos470.BatchCentre
import Erdos470.Esymm
import Erdos470.Assembly
import Erdos470.AssemblyT2
import Erdos470.TopScale
import Erdos470.TinyLeaves
import Erdos470.Discharge
import Erdos470.Sunit74
import Erdos470.Disjoint
import Erdos470.BhvLoc
import Erdos470.Rmax71
import Erdos470.TopJ
import Erdos470.Base47
import Erdos470.ShiftChain
import Erdos470.Pres
import Erdos470.L42Cells2
import Erdos470.Wiring
import Erdos470.Rmid71
import Erdos470.Cap276
import Erdos470.TopShift
import Erdos470.Final
import Erdos470.Trichotomy
import Erdos470.L42A2Rest
import Erdos470.Rmid71D
import Erdos470.Base47Prime
import Erdos470.GendHseg
import Erdos470.Strip4477
import Erdos470.Pres4
import Erdos470.PresTails
import Erdos470.PmaxInst
import Erdos470.KsumHpre
import Erdos470.ResidueCore
import Erdos470.F2Rec
import Erdos470.L42A2Rest3
import Erdos470.GrowthM
import Erdos470.GrowthM2
import Erdos470.Powerful4
import Erdos470.ThreeStrip
import Erdos470.F2Plug
import Erdos470.F1F2
import Erdos470.AdaptiveTop
import Erdos470.GrowthN
import Erdos470.KsumStep
import Erdos470.TwoPrime
import Erdos470.Rmid71DTail
import Erdos470.L42A2Rest2
import Erdos470.Regime1Base
import Erdos470.Lifting
import Erdos470.Slack
import Erdos470.Lemma42
import Erdos470.MasterEq
import Erdos470.BetaA1
import Erdos470.Qprime
import Erdos470.L42A2
import Erdos470.StripBeta
import Erdos470.L42A1Bal
import Erdos470.L42Bal2
import Erdos470.PrimDiv
import Erdos470.PrimForcing
import Erdos470.L42Next
import Erdos470.Mirror
import Erdos470.Rmid
import Erdos470.RmidBase
import Erdos470.RmidResid
import Erdos470.JumpA1
import Erdos470.SeedEmergence
import Erdos470.Rmax
import Erdos470.RmaxLift
import Erdos470.Margin1
import Erdos470.L42Cells
import Erdos470.Vacuity
import Erdos470.T4
import Erdos470.T4Tiny
import Erdos470.T4Leaves
import Erdos470.T4Char
import Erdos470.BoundaryN
import Erdos470.FamSlack
import Erdos470.FamSlackBracket
import Erdos470.FitExc
import Erdos470.PowGe5
import Erdos470.BaseEnum
import Erdos470.BaseEnumAlt
import Erdos470.GendCentre
import Erdos470.F1Gen
import Erdos470.T4CharAlt
import Erdos470.MidMix
import Erdos470.H5Restructure
import Erdos470.FitExcAlt
import Erdos470.FamCondFull
import Erdos470.Rmid71D2
import Erdos470.EnumProp
import Erdos470.StepCost53
import Erdos470.StepCost53b
import Erdos470.StepCost53c
import Erdos470.StepCost53d
import Erdos470.StepCost53e
import Erdos470.Main

/-!
# Erdős Problem 470 — no odd weird numbers

Top-level module.  It only imports the layers below; the mathematics is in
`research/ANALYSIS_and_PROOF/` (`05`–`19`), the open steps are listed in
`Erdos470/Main.lean` and in `todo.md`.

Build/verify from `lean/`: `./check.sh` (uses `lake env lean` module by module,
because `lake build` is broken in this environment).
-/
