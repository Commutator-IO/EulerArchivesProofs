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
# Euler, E179: a very slow river (p. 340)

Leonhard Euler, « Recherches sur l'effet d'une machine hydraulique proposée par M. Segner »,
Mémoires de l'académie des sciences de Berlin 6 (1752), pp. 311–354.

**What the page states.** The effect of the machine is `2nbhh(e + x − √(x(e + x)))`, where `x` is as
the square of the speed. It vanishes, Euler says, when the machine turns infinitely fast.

**What this file proves.** The effect tends to `nbehh`, half of it, when `x` grows without end
(`page_340`).
-/

open Real Filter Topology

namespace Euler.E179

/-- **p. 340**: `K` is `nbhh`. -/
@[euler "E179, 340"]
theorem page_340 (K : ℝ) {e : ℝ} (he : 0 < e) :
    Tendsto (fun x ↦ 2 * K * (e + x - √(x * (e + x)))) atTop (𝓝 (K * e)) := by
  have h1 : Tendsto (fun x : ℝ ↦ e / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ 2 * K * (e - e / (1 + √(1 + e / x)))) atTop
      (𝓝 (2 * K * (e - e / (1 + √(1 + 0))))) := by
    have h3 : Tendsto (fun x : ℝ ↦ 1 + √(1 + e / x)) atTop (𝓝 (1 + √(1 + 0))) :=
      ((h1.const_add 1).sqrt).const_add 1
    have h4 : (1 : ℝ) + √(1 + 0) ≠ 0 := by positivity
    exact ((tendsto_const_nhds.div h3 h4).const_sub e).const_mul (2 * K)
  have e0 : 2 * K * (e - e / (1 + √(1 + 0))) = K * e := by
    rw [add_zero, sqrt_one]; ring
  rw [e0] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h5 : √(x * (e + x)) = x * √(1 + e / x) := by
    rw [show x * (e + x) = x ^ 2 * (1 + e / x) by field_simp; ring, sqrt_mul (sq_nonneg x),
      sqrt_sq hx.le]
  have h6 : √(1 + e / x) ^ 2 = 1 + e / x := sq_sqrt (by positivity)
  have h7 : 0 ≤ √(1 + e / x) := sqrt_nonneg _
  rw [h5]
  generalize √(1 + e / x) = r at h6 h7 ⊢
  have h8 : e = x * (r ^ 2 - 1) := by rw [h6]; field_simp; ring
  rw [h8]
  have : 1 + r ≠ 0 := by positivity
  field_simp
  ring

end Euler.E179
