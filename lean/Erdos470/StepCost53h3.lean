import Erdos470.StepCost53h0
import Mathlib.Tactic

namespace Erdos470



open Finset

theorem w20F_Apvqd_0001 : w20Fprod ({7, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 3 ({19} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0002 : w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 7 ({3, 19} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0003 : w20Fprod ({3, 7, 13, 17, 19} : Finset ℕ) (w20Kappa 11 ({3, 19} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0004 : w20Fprod ({3, 7, 11, 17, 19} : Finset ℕ) (w20Kappa 13 ({3, 19} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0005 : w20Fprod ({3, 7, 11, 13, 19} : Finset ℕ) (w20Kappa 17 ({3, 19} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0006 : w20Fprod ({7, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 3 ({23} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0007 : w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 7 ({3, 23} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0008 : w20Fprod ({3, 7, 13, 17, 23} : Finset ℕ) (w20Kappa 11 ({3, 23} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0009 : w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 13 ({3, 23} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0010 : w20Fprod ({3, 7, 11, 13, 23} : Finset ℕ) (w20Kappa 17 ({3, 23} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0011 : w20Fprod ({7, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0012 : w20Fprod ({3, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 7 ({3, 29} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0013 : w20Fprod ({3, 7, 13, 17, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0014 : w20Fprod ({3, 7, 11, 17, 29} : Finset ℕ) (w20Kappa 13 ({3, 29} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0015 : w20Fprod ({3, 7, 11, 13, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0016 : w20Fprod ({7, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 3 ({31} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0017 : w20Fprod ({3, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 7 ({3, 31} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0018 : w20Fprod ({3, 7, 13, 17, 31} : Finset ℕ) (w20Kappa 11 ({3, 31} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0019 : w20Fprod ({3, 7, 11, 17, 31} : Finset ℕ) (w20Kappa 13 ({3, 31} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0020 : w20Fprod ({3, 7, 11, 13, 31} : Finset ℕ) (w20Kappa 17 ({3, 31} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0021 : w20Fprod ({7, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 3 ({37} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0022 : w20Fprod ({3, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 7 ({3, 37} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0023 : w20Fprod ({3, 7, 13, 17, 37} : Finset ℕ) (w20Kappa 11 ({3, 37} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0024 : w20Fprod ({3, 7, 11, 17, 37} : Finset ℕ) (w20Kappa 13 ({3, 37} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0025 : w20Fprod ({3, 7, 11, 13, 37} : Finset ℕ) (w20Kappa 17 ({3, 37} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0026 : w20Fprod ({7, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 3 ({41} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0027 : w20Fprod ({3, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 7 ({3, 41} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0028 : w20Fprod ({3, 7, 13, 17, 41} : Finset ℕ) (w20Kappa 11 ({3, 41} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0029 : w20Fprod ({3, 7, 11, 17, 41} : Finset ℕ) (w20Kappa 13 ({3, 41} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0030 : w20Fprod ({3, 7, 11, 13, 41} : Finset ℕ) (w20Kappa 17 ({3, 41} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0031 : w20Fprod ({7, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 3 ({43} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0032 : w20Fprod ({3, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 7 ({3, 43} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0033 : w20Fprod ({3, 7, 13, 17, 43} : Finset ℕ) (w20Kappa 11 ({3, 43} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0034 : w20Fprod ({3, 7, 11, 17, 43} : Finset ℕ) (w20Kappa 13 ({3, 43} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0035 : w20Fprod ({3, 7, 11, 13, 43} : Finset ℕ) (w20Kappa 17 ({3, 43} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0036 : w20Fprod ({7, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 3 ({47} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0037 : w20Fprod ({3, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 7 ({3, 47} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0038 : w20Fprod ({3, 7, 13, 17, 47} : Finset ℕ) (w20Kappa 11 ({3, 47} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0039 : w20Fprod ({3, 7, 11, 17, 47} : Finset ℕ) (w20Kappa 13 ({3, 47} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0040 : w20Fprod ({3, 7, 11, 13, 47} : Finset ℕ) (w20Kappa 17 ({3, 47} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0041 : w20Fprod ({7, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 3 ({53} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0042 : w20Fprod ({3, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 7 ({3, 53} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0043 : w20Fprod ({3, 7, 13, 17, 53} : Finset ℕ) (w20Kappa 11 ({3, 53} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0044 : w20Fprod ({3, 7, 11, 17, 53} : Finset ℕ) (w20Kappa 13 ({3, 53} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0045 : w20Fprod ({3, 7, 11, 13, 53} : Finset ℕ) (w20Kappa 17 ({3, 53} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0046 : w20Fprod ({7, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 3 ({59} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0047 : w20Fprod ({3, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 7 ({3, 59} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0048 : w20Fprod ({3, 7, 13, 17, 59} : Finset ℕ) (w20Kappa 11 ({3, 59} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0049 : w20Fprod ({3, 7, 11, 17, 59} : Finset ℕ) (w20Kappa 13 ({3, 59} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0050 : w20Fprod ({3, 7, 11, 13, 59} : Finset ℕ) (w20Kappa 17 ({3, 59} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0051 : w20Fprod ({7, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 3 ({61} : Finset ℕ)) = (1 : ℚ) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0052 : w20Fprod ({3, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 7 ({3, 61} : Finset ℕ)) = ((4 : ℚ) / 3) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0053 : w20Fprod ({3, 7, 13, 17, 61} : Finset ℕ) (w20Kappa 11 ({3, 61} : Finset ℕ)) = ((32 : ℚ) / 21) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0054 : w20Fprod ({3, 7, 11, 17, 61} : Finset ℕ) (w20Kappa 13 ({3, 61} : Finset ℕ)) = ((128 : ℚ) / 77) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20F_Apvqd_0055 : w20Fprod ({3, 7, 11, 13, 61} : Finset ℕ) (w20Kappa 17 ({3, 61} : Finset ℕ)) = ((256 : ℚ) / 143) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]

theorem w20cert_Apvqd_0001 : (41 / 20 : ℚ) * (2 - ((92160 : ℚ) / 46189)) + 1 / 1000 ≤
    (3 : ℚ) * (((69120 : ℚ) / 46189) - w20Fprod ({7, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 3 ({19} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0002 : (41 / 20 : ℚ) * (2 - ((92160 : ℚ) / 46189)) + 1 / 1000 ≤
    (7 : ℚ) * (((552960 : ℚ) / 323323) - w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 7 ({3, 19} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0003 : (41 / 20 : ℚ) * (2 - ((92160 : ℚ) / 46189)) + 1 / 1000 ≤
    (11 : ℚ) * (((921600 : ℚ) / 508079) - w20Fprod ({3, 7, 13, 17, 19} : Finset ℕ) (w20Kappa 11 ({3, 19} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0004 : (41 / 20 : ℚ) * (2 - ((92160 : ℚ) / 46189)) + 1 / 1000 ≤
    (13 : ℚ) * (((1105920 : ℚ) / 600457) - w20Fprod ({3, 7, 11, 17, 19} : Finset ℕ) (w20Kappa 13 ({3, 19} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0005 : (41 / 20 : ℚ) * (2 - ((92160 : ℚ) / 46189)) + 1 / 1000 ≤
    (17 : ℚ) * (((1474560 : ℚ) / 785213) - w20Fprod ({3, 7, 11, 13, 19} : Finset ℕ) (w20Kappa 17 ({3, 19} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0006 : (41 / 20 : ℚ) * (2 - ((110592 : ℚ) / 55913)) + 1 / 1000 ≤
    (3 : ℚ) * (((82944 : ℚ) / 55913) - w20Fprod ({7, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 3 ({23} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0007 : (41 / 20 : ℚ) * (2 - ((110592 : ℚ) / 55913)) + 1 / 1000 ≤
    (7 : ℚ) * (((663552 : ℚ) / 391391) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 7 ({3, 23} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0008 : (41 / 20 : ℚ) * (2 - ((110592 : ℚ) / 55913)) + 1 / 1000 ≤
    (11 : ℚ) * (((1105920 : ℚ) / 615043) - w20Fprod ({3, 7, 13, 17, 23} : Finset ℕ) (w20Kappa 11 ({3, 23} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0009 : (41 / 20 : ℚ) * (2 - ((110592 : ℚ) / 55913)) + 1 / 1000 ≤
    (13 : ℚ) * (((1327104 : ℚ) / 726869) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 13 ({3, 23} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0010 : (41 / 20 : ℚ) * (2 - ((110592 : ℚ) / 55913)) + 1 / 1000 ≤
    (17 : ℚ) * (((1769472 : ℚ) / 950521) - w20Fprod ({3, 7, 11, 13, 23} : Finset ℕ) (w20Kappa 17 ({3, 23} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0011 : (41 / 20 : ℚ) * (2 - ((138240 : ℚ) / 70499)) + 1 / 1000 ≤
    (3 : ℚ) * (((103680 : ℚ) / 70499) - w20Fprod ({7, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0012 : (41 / 20 : ℚ) * (2 - ((138240 : ℚ) / 70499)) + 1 / 1000 ≤
    (7 : ℚ) * (((829440 : ℚ) / 493493) - w20Fprod ({3, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 7 ({3, 29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0013 : (41 / 20 : ℚ) * (2 - ((138240 : ℚ) / 70499)) + 1 / 1000 ≤
    (11 : ℚ) * (((1382400 : ℚ) / 775489) - w20Fprod ({3, 7, 13, 17, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0014 : (41 / 20 : ℚ) * (2 - ((138240 : ℚ) / 70499)) + 1 / 1000 ≤
    (13 : ℚ) * (((1658880 : ℚ) / 916487) - w20Fprod ({3, 7, 11, 17, 29} : Finset ℕ) (w20Kappa 13 ({3, 29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0015 : (41 / 20 : ℚ) * (2 - ((138240 : ℚ) / 70499)) + 1 / 1000 ≤
    (17 : ℚ) * (((2211840 : ℚ) / 1198483) - w20Fprod ({3, 7, 11, 13, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0016 : (41 / 20 : ℚ) * (2 - ((147456 : ℚ) / 75361)) + 1 / 1000 ≤
    (3 : ℚ) * (((110592 : ℚ) / 75361) - w20Fprod ({7, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 3 ({31} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0017 : (41 / 20 : ℚ) * (2 - ((147456 : ℚ) / 75361)) + 1 / 1000 ≤
    (7 : ℚ) * (((884736 : ℚ) / 527527) - w20Fprod ({3, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 7 ({3, 31} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0018 : (41 / 20 : ℚ) * (2 - ((147456 : ℚ) / 75361)) + 1 / 1000 ≤
    (11 : ℚ) * (((1474560 : ℚ) / 828971) - w20Fprod ({3, 7, 13, 17, 31} : Finset ℕ) (w20Kappa 11 ({3, 31} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0019 : (41 / 20 : ℚ) * (2 - ((147456 : ℚ) / 75361)) + 1 / 1000 ≤
    (13 : ℚ) * (((1769472 : ℚ) / 979693) - w20Fprod ({3, 7, 11, 17, 31} : Finset ℕ) (w20Kappa 13 ({3, 31} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0020 : (41 / 20 : ℚ) * (2 - ((147456 : ℚ) / 75361)) + 1 / 1000 ≤
    (17 : ℚ) * (((2359296 : ℚ) / 1281137) - w20Fprod ({3, 7, 11, 13, 31} : Finset ℕ) (w20Kappa 17 ({3, 31} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0021 : (41 / 20 : ℚ) * (2 - ((175104 : ℚ) / 89947)) + 1 / 1000 ≤
    (3 : ℚ) * (((131328 : ℚ) / 89947) - w20Fprod ({7, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 3 ({37} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0022 : (41 / 20 : ℚ) * (2 - ((175104 : ℚ) / 89947)) + 1 / 1000 ≤
    (7 : ℚ) * (((1050624 : ℚ) / 629629) - w20Fprod ({3, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 7 ({3, 37} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0023 : (41 / 20 : ℚ) * (2 - ((175104 : ℚ) / 89947)) + 1 / 1000 ≤
    (11 : ℚ) * (((1751040 : ℚ) / 989417) - w20Fprod ({3, 7, 13, 17, 37} : Finset ℕ) (w20Kappa 11 ({3, 37} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0024 : (41 / 20 : ℚ) * (2 - ((175104 : ℚ) / 89947)) + 1 / 1000 ≤
    (13 : ℚ) * (((2101248 : ℚ) / 1169311) - w20Fprod ({3, 7, 11, 17, 37} : Finset ℕ) (w20Kappa 13 ({3, 37} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0025 : (41 / 20 : ℚ) * (2 - ((175104 : ℚ) / 89947)) + 1 / 1000 ≤
    (17 : ℚ) * (((2801664 : ℚ) / 1529099) - w20Fprod ({3, 7, 11, 13, 37} : Finset ℕ) (w20Kappa 17 ({3, 37} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0026 : (41 / 20 : ℚ) * (2 - ((193536 : ℚ) / 99671)) + 1 / 1000 ≤
    (3 : ℚ) * (((145152 : ℚ) / 99671) - w20Fprod ({7, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 3 ({41} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0027 : (41 / 20 : ℚ) * (2 - ((193536 : ℚ) / 99671)) + 1 / 1000 ≤
    (7 : ℚ) * (((165888 : ℚ) / 99671) - w20Fprod ({3, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 7 ({3, 41} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0028 : (41 / 20 : ℚ) * (2 - ((193536 : ℚ) / 99671)) + 1 / 1000 ≤
    (11 : ℚ) * (((1935360 : ℚ) / 1096381) - w20Fprod ({3, 7, 13, 17, 41} : Finset ℕ) (w20Kappa 11 ({3, 41} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0029 : (41 / 20 : ℚ) * (2 - ((193536 : ℚ) / 99671)) + 1 / 1000 ≤
    (13 : ℚ) * (((2322432 : ℚ) / 1295723) - w20Fprod ({3, 7, 11, 17, 41} : Finset ℕ) (w20Kappa 13 ({3, 41} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0030 : (41 / 20 : ℚ) * (2 - ((193536 : ℚ) / 99671)) + 1 / 1000 ≤
    (17 : ℚ) * (((3096576 : ℚ) / 1694407) - w20Fprod ({3, 7, 11, 13, 41} : Finset ℕ) (w20Kappa 17 ({3, 41} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0031 : (41 / 20 : ℚ) * (2 - ((18432 : ℚ) / 9503)) + 1 / 1000 ≤
    (3 : ℚ) * (((13824 : ℚ) / 9503) - w20Fprod ({7, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 3 ({43} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0032 : (41 / 20 : ℚ) * (2 - ((18432 : ℚ) / 9503)) + 1 / 1000 ≤
    (7 : ℚ) * (((110592 : ℚ) / 66521) - w20Fprod ({3, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 7 ({3, 43} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0033 : (41 / 20 : ℚ) * (2 - ((18432 : ℚ) / 9503)) + 1 / 1000 ≤
    (11 : ℚ) * (((184320 : ℚ) / 104533) - w20Fprod ({3, 7, 13, 17, 43} : Finset ℕ) (w20Kappa 11 ({3, 43} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0034 : (41 / 20 : ℚ) * (2 - ((18432 : ℚ) / 9503)) + 1 / 1000 ≤
    (13 : ℚ) * (((221184 : ℚ) / 123539) - w20Fprod ({3, 7, 11, 17, 43} : Finset ℕ) (w20Kappa 13 ({3, 43} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0035 : (41 / 20 : ℚ) * (2 - ((18432 : ℚ) / 9503)) + 1 / 1000 ≤
    (17 : ℚ) * (((294912 : ℚ) / 161551) - w20Fprod ({3, 7, 11, 13, 43} : Finset ℕ) (w20Kappa 17 ({3, 43} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0036 : (41 / 20 : ℚ) * (2 - ((221184 : ℚ) / 114257)) + 1 / 1000 ≤
    (3 : ℚ) * (((165888 : ℚ) / 114257) - w20Fprod ({7, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 3 ({47} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0037 : (41 / 20 : ℚ) * (2 - ((221184 : ℚ) / 114257)) + 1 / 1000 ≤
    (7 : ℚ) * (((1327104 : ℚ) / 799799) - w20Fprod ({3, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 7 ({3, 47} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0038 : (41 / 20 : ℚ) * (2 - ((221184 : ℚ) / 114257)) + 1 / 1000 ≤
    (11 : ℚ) * (((2211840 : ℚ) / 1256827) - w20Fprod ({3, 7, 13, 17, 47} : Finset ℕ) (w20Kappa 11 ({3, 47} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0039 : (41 / 20 : ℚ) * (2 - ((221184 : ℚ) / 114257)) + 1 / 1000 ≤
    (13 : ℚ) * (((2654208 : ℚ) / 1485341) - w20Fprod ({3, 7, 11, 17, 47} : Finset ℕ) (w20Kappa 13 ({3, 47} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0040 : (41 / 20 : ℚ) * (2 - ((221184 : ℚ) / 114257)) + 1 / 1000 ≤
    (17 : ℚ) * (((3538944 : ℚ) / 1942369) - w20Fprod ({3, 7, 11, 13, 47} : Finset ℕ) (w20Kappa 17 ({3, 47} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0041 : (41 / 20 : ℚ) * (2 - ((248832 : ℚ) / 128843)) + 1 / 1000 ≤
    (3 : ℚ) * (((186624 : ℚ) / 128843) - w20Fprod ({7, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 3 ({53} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0042 : (41 / 20 : ℚ) * (2 - ((248832 : ℚ) / 128843)) + 1 / 1000 ≤
    (7 : ℚ) * (((1492992 : ℚ) / 901901) - w20Fprod ({3, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 7 ({3, 53} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0043 : (41 / 20 : ℚ) * (2 - ((248832 : ℚ) / 128843)) + 1 / 1000 ≤
    (11 : ℚ) * (((2488320 : ℚ) / 1417273) - w20Fprod ({3, 7, 13, 17, 53} : Finset ℕ) (w20Kappa 11 ({3, 53} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0044 : (41 / 20 : ℚ) * (2 - ((248832 : ℚ) / 128843)) + 1 / 1000 ≤
    (13 : ℚ) * (((2985984 : ℚ) / 1674959) - w20Fprod ({3, 7, 11, 17, 53} : Finset ℕ) (w20Kappa 13 ({3, 53} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0045 : (41 / 20 : ℚ) * (2 - ((248832 : ℚ) / 128843)) + 1 / 1000 ≤
    (17 : ℚ) * (((3981312 : ℚ) / 2190331) - w20Fprod ({3, 7, 11, 13, 53} : Finset ℕ) (w20Kappa 17 ({3, 53} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0046 : (41 / 20 : ℚ) * (2 - ((276480 : ℚ) / 143429)) + 1 / 1000 ≤
    (3 : ℚ) * (((207360 : ℚ) / 143429) - w20Fprod ({7, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 3 ({59} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0047 : (41 / 20 : ℚ) * (2 - ((276480 : ℚ) / 143429)) + 1 / 1000 ≤
    (7 : ℚ) * (((1658880 : ℚ) / 1004003) - w20Fprod ({3, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 7 ({3, 59} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0048 : (41 / 20 : ℚ) * (2 - ((276480 : ℚ) / 143429)) + 1 / 1000 ≤
    (11 : ℚ) * (((2764800 : ℚ) / 1577719) - w20Fprod ({3, 7, 13, 17, 59} : Finset ℕ) (w20Kappa 11 ({3, 59} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0049 : (41 / 20 : ℚ) * (2 - ((276480 : ℚ) / 143429)) + 1 / 1000 ≤
    (13 : ℚ) * (((3317760 : ℚ) / 1864577) - w20Fprod ({3, 7, 11, 17, 59} : Finset ℕ) (w20Kappa 13 ({3, 59} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0050 : (41 / 20 : ℚ) * (2 - ((276480 : ℚ) / 143429)) + 1 / 1000 ≤
    (17 : ℚ) * (((4423680 : ℚ) / 2438293) - w20Fprod ({3, 7, 11, 13, 59} : Finset ℕ) (w20Kappa 17 ({3, 59} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0051 : (41 / 20 : ℚ) * (2 - ((285696 : ℚ) / 148291)) + 1 / 1000 ≤
    (3 : ℚ) * (((214272 : ℚ) / 148291) - w20Fprod ({7, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 3 ({61} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0052 : (41 / 20 : ℚ) * (2 - ((285696 : ℚ) / 148291)) + 1 / 1000 ≤
    (7 : ℚ) * (((1714176 : ℚ) / 1038037) - w20Fprod ({3, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 7 ({3, 61} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0053 : (41 / 20 : ℚ) * (2 - ((285696 : ℚ) / 148291)) + 1 / 1000 ≤
    (11 : ℚ) * (((2856960 : ℚ) / 1631201) - w20Fprod ({3, 7, 13, 17, 61} : Finset ℕ) (w20Kappa 11 ({3, 61} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0054 : (41 / 20 : ℚ) * (2 - ((285696 : ℚ) / 148291)) + 1 / 1000 ≤
    (13 : ℚ) * (((3428352 : ℚ) / 1927783) - w20Fprod ({3, 7, 11, 17, 61} : Finset ℕ) (w20Kappa 13 ({3, 61} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

theorem w20cert_Apvqd_0055 : (41 / 20 : ℚ) * (2 - ((285696 : ℚ) / 148291)) + 1 / 1000 ≤
    (17 : ℚ) * (((4571136 : ℚ) / 2520947) - w20Fprod ({3, 7, 11, 13, 61} : Finset ℕ) (w20Kappa 17 ({3, 61} : Finset ℕ))) := by
  norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ,
    Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

end Erdos470
