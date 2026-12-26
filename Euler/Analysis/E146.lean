/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua

**No forces.** On p. 218 the case of no forces is said to give a maximum. It gives a straight line
described with a constant speed `u`, and `∫ u ds` is then a minimum (`page_218`, for a path of two
straight pieces).
-/
module

public import Mathlib
import Euler.Attr

@[expose] public section

/-!
# Euler, E146: an equilibrium that is not a minimum (§ XVII, p. 207)

Leonhard Euler, « Réflexions sur quelques loix générales de la nature qui s'observent dans les
effets des forces quelconques », Mémoires de l'académie des sciences de Berlin 4 (1750),
pp. 189–218.

**What the page states.** A point is drawn to fixed centres at the distances `v, v', …` by forces
`V, V', …`. Where it is in equilibrium, `∫ V dv + ∫ V' dv' + ⋯` is a minimum; Euler has shown it for
constant forces, and says that for forces depending on the distances there is now no doubt of it.

**What this file proves.** It is false for two equal centres that attract as `1/vv`, where the sum
is `−1/v − 1/v'`. The middle point is in equilibrium, but along the line of the centres the sum is
there a maximum (`section_17`).
-/

namespace Euler.E146

/-- The sum `−1/v − 1/v'` at the point `(x, y)`, for the centres `(1, 0)` and `(−1, 0)`. -/
@[euler "E146, 207"]
noncomputable def W (x y : ℝ) : ℝ := -1 / √((x - 1) ^ 2 + y ^ 2) - 1 / √((x + 1) ^ 2 + y ^ 2)

theorem W_line {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : W x 0 = -2 / (1 - x ^ 2) := by
  have e1 : √((x - 1) ^ 2 + 0 ^ 2) = 1 - x := by
    rw [show (x - 1) ^ 2 + 0 ^ 2 = (1 - x) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have e2 : √((x + 1) ^ 2 + 0 ^ 2) = x + 1 := by
    rw [show (x + 1) ^ 2 + 0 ^ 2 = (x + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h3 : 1 - x ≠ 0 := by linarith
  have h4 : x + 1 ≠ 0 := by linarith
  have h5 : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (x + 1) by ring]
    exact mul_ne_zero h3 h4
  rw [W, e1, e2]
  field_simp
  ring

/-- **§ XVII** is false for variable forces: at the middle point `(0, 0)` the forces are in
equilibrium, both derivatives of the sum being zero, but the sum is less at every other point
between the centres. -/
@[euler "E146, 207"]
theorem section_17 : HasDerivAt (fun x ↦ W x 0) 0 0 ∧ HasDerivAt (fun y ↦ W 0 y) 0 0 ∧
    ∀ x, x ≠ 0 → -1 < x → x < 1 → W x 0 < W 0 0 := by
  refine ⟨?_, ?_, fun x hx h1 h2 ↦ ?_⟩
  · have h : HasDerivAt (fun x : ℝ ↦ -2 / (1 - x ^ 2)) 0 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (-2 : ℝ)).div ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1)
        (by norm_num)).congr_deriv ?_
      norm_num
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with x hx
    exact W_line hx.1 hx.2
  · have e : (fun y ↦ W 0 y) = fun y ↦ -2 / √(1 + y ^ 2) := by
      funext y
      rw [W]
      norm_num
      ring
    rw [e]
    have h : HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 2)) 0 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)).congr_deriv (by norm_num)
    exact ((hasDerivAt_const (0 : ℝ) (-2 : ℝ)).div h (by norm_num)).congr_deriv (by norm_num)
  · rw [W_line h1 h2, W_line (by norm_num) one_pos]
    have h3 : 0 < 1 - x ^ 2 := by nlinarith
    have h4 : 0 < x ^ 2 := by positivity
    rw [div_lt_iff₀ h3]
    norm_num
    exact h4

/-- **p. 218**: where no force acts `u` is constant, and the sum of `∫ u ds` is `u` times the
length: over a detour by the point `Q` it is greater than along the straight line. -/
@[euler "E146, 218"]
theorem page_218 {u : ℝ} (hu : 0 < u) {A B Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : ¬ Wbtw ℝ A Q B) : u * dist A B < u * dist A Q + u * dist Q B := by
  rw [← mul_add]
  refine mul_lt_mul_of_pos_left (lt_of_le_of_ne (dist_triangle A Q B) fun h ↦ hQ ?_) hu
  exact dist_add_dist_eq_iff.1 h.symm

end Euler.E146
