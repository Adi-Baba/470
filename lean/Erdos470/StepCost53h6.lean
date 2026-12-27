import Erdos470.StepCost53h0
import Mathlib.Tactic

namespace Erdos470



open Finset

theorem w20F_Bpvqd_0001 : w20Fprod ({7, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0002 : w20Fprod ({3, 7, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 7} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0003 : w20Fprod ({3, 7, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 7} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0004 : w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 7} : Finset ℕ)) = ((2304 : ℚ) / 1309) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0005 : w20Fprod ({3, 7, 11, 17, 19} : Finset ℕ) (w20Kappa 23 ({3, 7} : Finset ℕ)) = ((46080 : ℚ) / 24871) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20X_Bpvqd_0005 : w20Cross2 ({3, 7, 11, 17, 19} : Finset ℕ) 23 = ((481 : ℚ) / 4389) := by
  unfold w20Cross2
  rw [show ((({3, 7, 11, 17, 19} : Finset ℕ)) ×ˢ (({3, 7, 11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (7, 11), (7, 17), (7, 19), (11, 17), (11, 19), (17, 19)} from by decide]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20B_Bpvqd_0005 : w20Bval ({3, 7, 11, 17, 19} : Finset ℕ) ({3, 7} : Finset ℕ) 23 = ((130063 : ℚ) / 74613) := by
  unfold w20Bval
  rw [w20F_Bpvqd_0005, w20X_Bpvqd_0005]
  norm_num

theorem w20F_Bpvqd_0006 : w20Fprod ({11, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0007 : w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 13} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0008 : w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 13} : Finset ℕ)) = ((224 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0009 : w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 13} : Finset ℕ)) = ((4032 : ℚ) / 2431) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0010 : w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 23 ({3, 13} : Finset ℕ)) = ((80640 : ℚ) / 46189) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20X_Bpvqd_0010 : w20Cross2 ({3, 11, 13, 17, 19} : Finset ℕ) 23 = ((5630 : ℚ) / 46189) := by
  unfold w20Cross2
  rw [show ((({3, 11, 13, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 13, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 13), (3, 17), (3, 19), (11, 13), (11, 17), (11, 19), (13, 17), (13, 19), (17, 19)} from by decide]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20B_Bpvqd_0010 : w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({3, 13} : Finset ℕ) 23 = ((5770 : ℚ) / 3553) := by
  unfold w20Bval
  rw [w20F_Bpvqd_0010, w20X_Bpvqd_0010]
  norm_num

theorem w20F_Bpvqd_0011 : w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0012 : w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0013 : w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ)) = ((16 : ℚ) / 11) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0014 : w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({3, 29} : Finset ℕ)) = ((288 : ℚ) / 187) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0015 : w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({3, 29} : Finset ℕ)) = ((5760 : ℚ) / 3553) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0016 : w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0017 : w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({13} : Finset ℕ)) = ((56 : ℚ) / 33) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0018 : w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({13} : Finset ℕ)) = ((336 : ℚ) / 187) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0019 : w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 23 ({13} : Finset ℕ)) = ((6720 : ℚ) / 3553) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20X_Bpvqd_0019 : w20Cross2 ({3, 11, 13, 17, 19} : Finset ℕ) 23 = ((5630 : ℚ) / 46189) := by
  unfold w20Cross2
  rw [show ((({3, 11, 13, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 13, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 13), (3, 17), (3, 19), (11, 13), (11, 17), (11, 19), (13, 17), (13, 19), (17, 19)} from by decide]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20B_Bpvqd_0019 : w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({13} : Finset ℕ) 23 = ((7430 : ℚ) / 4199) := by
  unfold w20Bval
  rw [w20F_Bpvqd_0019, w20X_Bpvqd_0019]
  norm_num

theorem w20F_Bpvqd_0020 : w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0021 : w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({29} : Finset ℕ)) = ((52 : ℚ) / 33) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0022 : w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({29} : Finset ℕ)) = ((312 : ℚ) / 187) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Bpvqd_0023 : w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({29} : Finset ℕ)) = ((6240 : ℚ) / 3553) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20cert_Bpvqd_0001 : (41 / 20 : ℚ) * (2 - ((1105920 : ℚ) / 572033)) + 1 / 1000 ≤
    (3 : ℚ) * (((829440 : ℚ) / 572033) - w20Fprod ({7, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({7} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0002 : (41 / 20 : ℚ) * (2 - ((1105920 : ℚ) / 572033)) + 1 / 1000 ≤
    (11 : ℚ) * (((11059200 : ℚ) / 6292363) - w20Fprod ({3, 7, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 7} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0003 : (41 / 20 : ℚ) * (2 - ((1105920 : ℚ) / 572033)) + 1 / 1000 ≤
    (17 : ℚ) * (((17694720 : ℚ) / 9724561) - w20Fprod ({3, 7, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 7} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0004 : (41 / 20 : ℚ) * (2 - ((1105920 : ℚ) / 572033)) + 1 / 1000 ≤
    (19 : ℚ) * (((19906560 : ℚ) / 10868627) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 7} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0005 : (41 / 20 : ℚ) * (2 - ((1105920 : ℚ) / 572033)) + 1 / 1000 ≤
    (23 : ℚ) * (((2211840 : ℚ) / 1196069) - w20Bval ({3, 7, 11, 17, 19} : Finset ℕ) ({3, 7} : Finset ℕ) 23) := by
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Finset.sum_empty, w20B_Bpvqd_0005]

theorem w20cert_Bpvqd_0006 : (41 / 20 : ℚ) * (2 - ((1935360 : ℚ) / 1062347)) + 1 / 1000 ≤
    (3 : ℚ) * (((1451520 : ℚ) / 1062347) - w20Fprod ({11, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0007 : (41 / 20 : ℚ) * (2 - ((1935360 : ℚ) / 1062347)) + 1 / 1000 ≤
    (11 : ℚ) * (((19353600 : ℚ) / 11685817) - w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 13} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0008 : (41 / 20 : ℚ) * (2 - ((1935360 : ℚ) / 1062347)) + 1 / 1000 ≤
    (17 : ℚ) * (((30965760 : ℚ) / 18059899) - w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 13} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0009 : (41 / 20 : ℚ) * (2 - ((1935360 : ℚ) / 1062347)) + 1 / 1000 ≤
    (19 : ℚ) * (((34836480 : ℚ) / 20184593) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 13} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0010 : (41 / 20 : ℚ) * (2 - ((1935360 : ℚ) / 1062347)) + 1 / 1000 ≤
    (23 : ℚ) * (((3870720 : ℚ) / 2221271) - w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({3, 13} : Finset ℕ) 23) := by
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Finset.sum_empty, w20B_Bpvqd_0010]

theorem w20cert_Bpvqd_0011 : (41 / 20 : ℚ) * (2 - ((4147200 : ℚ) / 2369851)) + 1 / 1000 ≤
    (3 : ℚ) * (((3110400 : ℚ) / 2369851) - w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0012 : (41 / 20 : ℚ) * (2 - ((4147200 : ℚ) / 2369851)) + 1 / 1000 ≤
    (11 : ℚ) * (((41472000 : ℚ) / 26068361) - w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0013 : (41 / 20 : ℚ) * (2 - ((4147200 : ℚ) / 2369851)) + 1 / 1000 ≤
    (17 : ℚ) * (((66355200 : ℚ) / 40287467) - w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0014 : (41 / 20 : ℚ) * (2 - ((4147200 : ℚ) / 2369851)) + 1 / 1000 ≤
    (19 : ℚ) * (((74649600 : ℚ) / 45027169) - w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({3, 29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0015 : (41 / 20 : ℚ) * (2 - ((4147200 : ℚ) / 2369851)) + 1 / 1000 ≤
    (23 : ℚ) * (((8294400 : ℚ) / 4955143) - w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({3, 29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0016 : (41 / 20 : ℚ) * (2 - ((161280 : ℚ) / 81719)) + 1 / 1000 ≤
    (3 : ℚ) * (((107520 : ℚ) / 81719) - w20Fprod ({11, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0017 : (41 / 20 : ℚ) * (2 - ((161280 : ℚ) / 81719)) + 1 / 1000 ≤
    (11 : ℚ) * (((1612800 : ℚ) / 898909) - w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({13} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0018 : (41 / 20 : ℚ) * (2 - ((161280 : ℚ) / 81719)) + 1 / 1000 ≤
    (17 : ℚ) * (((2580480 : ℚ) / 1389223) - w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({13} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0019 : (41 / 20 : ℚ) * (2 - ((161280 : ℚ) / 81719)) + 1 / 1000 ≤
    (19 : ℚ) * (((2903040 : ℚ) / 1552661) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({13} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0020 : (41 / 20 : ℚ) * (2 - ((161280 : ℚ) / 81719)) + 1 / 1000 ≤
    (23 : ℚ) * (((322560 : ℚ) / 170867) - w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({13} : Finset ℕ) 23) := by
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Finset.sum_empty, w20B_Bpvqd_0019]

theorem w20cert_Bpvqd_0021 : (41 / 20 : ℚ) * (2 - ((4492800 : ℚ) / 2369851)) + 1 / 1000 ≤
    (3 : ℚ) * (((2995200 : ℚ) / 2369851) - w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0022 : (41 / 20 : ℚ) * (2 - ((4492800 : ℚ) / 2369851)) + 1 / 1000 ≤
    (11 : ℚ) * (((44928000 : ℚ) / 26068361) - w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0023 : (41 / 20 : ℚ) * (2 - ((4492800 : ℚ) / 2369851)) + 1 / 1000 ≤
    (17 : ℚ) * (((71884800 : ℚ) / 40287467) - w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0024 : (41 / 20 : ℚ) * (2 - ((4492800 : ℚ) / 2369851)) + 1 / 1000 ≤
    (19 : ℚ) * (((80870400 : ℚ) / 45027169) - w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Bpvqd_0025 : (41 / 20 : ℚ) * (2 - ((4492800 : ℚ) / 2369851)) + 1 / 1000 ≤
    (23 : ℚ) * (((8985600 : ℚ) / 4955143) - w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

end Erdos470
