/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr

@[expose] public section

/-!
# Euler, E189: the product `1·2·3···(x − 1)` (pp. 83–84)

Leonhard Euler, « De serierum determinatione seu nova methodus inveniendi terminos generales
serierum », Novi Commentarii academiae scientiarum Petropolitanae 3 (1753), pp. 36–85.

**What the pages state.** The series `1, 1, 2, 6, 24, …`, whose term at `x` is `1·2·3···(x − 1)`,
has for large `x` the general term `(x/e)ˣ√(2π)`, with a factor that tends to `1`.

**What this file proves.** Divided by the term, this formula grows without end (`page_84`). With
`√(2π/x)` in place of `√(2π)` the quotient tends to `1` (`corrected`).
-/

open Real Filter Topology

namespace Euler.E189

/-- The general term with the divisor `√x`. -/
@[euler "E189, 84"]
theorem corrected : Tendsto
    (fun x : ℕ ↦ (x / exp 1) ^ x * √(2 * π / x) / ((x - 1).factorial : ℝ)) atTop (𝓝 1) := by
  have h := (Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun n : ℕ ↦ by positivity)).1
    Stirling.factorial_isEquivalent_stirling.symm
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have h1 : (x.factorial : ℝ) = x * (x - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega)]; push_cast; rfl
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have h2 : √(2 * x * π) = x * √(2 * π / x) := by
    rw [show 2 * x * π = (x : ℝ) ^ 2 * (2 * π / x) by field_simp, sqrt_mul (sq_nonneg _),
      sqrt_sq hx0.le]
  have h3 : ((x - 1).factorial : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply, h1, h2]
  field_simp

/-- **pp. 83–84**: the printed general term is too great, and more and more so. -/
@[euler "E189, 84"]
theorem page_84 : Tendsto
    (fun x : ℕ ↦ (x / exp 1) ^ x * √(2 * π) / ((x - 1).factorial : ℝ)) atTop atTop := by
  have h := corrected.pos_mul_atTop zero_lt_one
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have h2 : √(2 * π) = √(2 * π / x) * √x := by
    rw [← sqrt_mul (by positivity)]; congr 1; field_simp
  simp only [Function.comp, h2]
  ring

end Euler.E189
