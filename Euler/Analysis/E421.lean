/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E555
import Euler.Attr

@[expose] public section

/-!
# Euler, E421: two examples of a product of integrals (§ 21, p. 105)

Leonhard Euler, « Evolutio formulae integralis `∫ x^(f−1) dx (lx)^(m/n)` integratione a valore
`x = 0` ad `x = 1` extensa », Novi Commentarii academiae scientiarum Petropolitanae 16 (1772), pp.
91–139.

**What the page states.** The cube of `∫ dx (log 1/x)^(1/3)` is
`∫ dx (1 − x³)^(−2/3) · ∫ x dx (1 − x³)^(−2/3)`, and that of `∫ dx (log 1/x)^(2/3)` is `4` times a
similar product.

**What this file proves.** In the first the factor `1/3` is wanting (`page_105`), and in the second
`4` should be `8/3` (`second`). The integrals are reduced to the function `Γ` (`beta`).

**Limits.** `∫ dx (log 1/x)^s` from `0` to `1` is written as `Γ(s + 1)`.
-/

open Real MeasureTheory

namespace Euler.E421

/-- `∫ x^(p−1)(1 − xⁿ)^(q−1) dx` from `0` to `1`. -/
theorem beta {p q n : ℝ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x ^ n) ^ (q - 1) =
      Gamma (p / n) * Gamma q / Gamma (p / n + q) / n := by
  rw [← E555.integral_beta (p / n) q (by positivity) hq, eq_div_iff hn.ne',
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_mul_const]
  have h := integral_comp_rpow_Ioi_of_pos (p := n)
    (g := (Set.Ioc (0 : ℝ) 1).indicator fun t ↦ t ^ (p / n - 1) * (1 - t) ^ (q - 1)) hn
  have s : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]; tauto
  rw [setIntegral_indicator measurableSet_Ioc, s] at h
  have h2 : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (p - 1) * (1 - x ^ n) ^ (q - 1) * n =
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator
        (fun x ↦ x ^ (p - 1) * (1 - x ^ n) ^ (q - 1) * n) x := by
    rw [setIntegral_indicator measurableSet_Ioc, s]
  rw [← h, h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := hx
  have m : x ^ n ∈ Set.Ioc (0 : ℝ) 1 ↔ x ∈ Set.Ioc (0 : ℝ) 1 := by
    simp only [Set.mem_Ioc, hx0, rpow_pos_of_pos hx0, true_and]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ rpow_le_one hx0.le h1 hn.le⟩
    by_contra h2
    exact absurd h1 (not_le.2 (one_lt_rpow (not_le.1 h2) hn))
  by_cases hm : x ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem hm, Set.indicator_of_mem (m.2 hm), smul_eq_mul]
    rw [← rpow_mul hx0.le, show n * (p / n - 1) = p - n by field_simp,
      show p - 1 = (n - 1) + (p - n) by ring, rpow_add hx0]
    ring
  · simp only [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt m.1 hm), smul_zero]

/-- **§ 21, p. 105**: the first example, with the factor `1/3`. -/
@[euler "E421, 105"]
theorem page_105 : Gamma (1 / 3 + 1) ^ 3 =
    1 / 3 * ((∫ x in (0 : ℝ)..1, x ^ ((1 : ℝ) - 1) * (1 - x ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1)) *
      ∫ x in (0 : ℝ)..1, x ^ ((2 : ℝ) - 1) * (1 - x ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1)) := by
  rw [beta (by norm_num) (by norm_num) (by norm_num), beta (by norm_num) (by norm_num)
    (by norm_num), Gamma_add_one (by norm_num)]
  have h2 := (Gamma_pos_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)).ne'
  rw [show (1 / 3 + 1 / 3 : ℝ) = 2 / 3 by norm_num, show (2 / 3 + 1 / 3 : ℝ) = 1 by norm_num,
    Gamma_one]
  field_simp

/-- **§ 21, p. 105**: the second example, with the factor `8/3`. -/
@[euler "E421, 105"]
theorem second : Gamma (2 / 3 + 1) ^ 3 =
    8 / 3 * ((∫ x in (0 : ℝ)..1, x ^ ((2 : ℝ) - 1) * (1 - x ^ (3 : ℝ)) ^ ((2 / 3 : ℝ) - 1)) *
      ∫ x in (0 : ℝ)..1, x ^ ((4 : ℝ) - 1) * (1 - x ^ (3 : ℝ)) ^ ((2 / 3 : ℝ) - 1)) := by
  rw [beta (by norm_num) (by norm_num) (by norm_num), beta (by norm_num) (by norm_num)
    (by norm_num), Gamma_add_one (by norm_num)]
  have h2 := (Gamma_pos_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)).ne'
  rw [show (2 / 3 + 2 / 3 : ℝ) = 4 / 3 by norm_num, show (4 / 3 + 2 / 3 : ℝ) = 2 by norm_num,
    Gamma_two]
  field_simp
  norm_num

end Euler.E421
