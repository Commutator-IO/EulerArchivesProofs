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
# Euler, E814: a branch overlooked by Newton's ruler (IV.26, example 1, p. 391)

Leonhard Euler, « Institutionum calculi differentialis Sectio III », Opera postuma 1 (1862),
pp. 342–402.

**What the pages state.** The tangents at `x = 0` of the curve
`xx − xy + 2y³ + 2x⁴ − 3x³yy − 3xxy³ − 2xy⁴ + 4xxy⁴ − 2x⁵y + 5x⁴y³ − x⁵y⁴ + 4x⁴y⁵ = 0`
are found by laying a ruler on the parallelogram of Newton. It can be laid in three ways, giving
the line `x = y` and the hyperbolas `xy = 1` and `2x³y = 1`.

**What this file proves.** There is a fourth way, through `xy` and `y³`: the curve has at the origin
a branch on which `x` is as `2yy`, for `y` positive and negative (`branch`). It touches the axis of
the ordinates, and `x/y` tends to `0` on it, not to `1` (`not_the_line`).

**Limits.** Neither the three branches named by Euler nor the uniqueness of the fourth is treated.
-/

namespace Euler.E814

open Filter Topology Set

/-- The left side of the equation of the curve. -/
noncomputable def f (x y : ℝ) : ℝ :=
  x ^ 2 - x * y + 2 * y ^ 3 + 2 * x ^ 4 - 3 * x ^ 3 * y ^ 2 - 3 * x ^ 2 * y ^ 3 - 2 * x * y ^ 4 +
    4 * x ^ 2 * y ^ 4 - 2 * x ^ 5 * y + 5 * x ^ 4 * y ^ 3 - x ^ 5 * y ^ 4 + 4 * x ^ 4 * y ^ 5

/-- `f (k y², y) / y³`. -/
noncomputable def g (k y : ℝ) : ℝ :=
  2 - k + y * (k ^ 2 + 2 * k ^ 4 * y ^ 4 - 3 * k ^ 3 * y ^ 4 - 3 * k ^ 2 * y ^ 3 - 2 * k * y ^ 2 +
    4 * k ^ 2 * y ^ 4 - 2 * k ^ 5 * y ^ 7 + 5 * k ^ 4 * y ^ 7 - k ^ 5 * y ^ 10 + 4 * k ^ 4 * y ^ 9)

theorem f_eq (k y : ℝ) : f (k * y ^ 2) y = y ^ 3 * g k y := by
  unfold f g
  ring

/-- As near as one likes to `x = 2yy` there is a point of the curve, for every small `y`. -/
@[euler "E814, 391"]
theorem branch {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (0 : ℝ), ∃ x, f x y = 0 ∧ |x - 2 * y ^ 2| ≤ ε * y ^ 2 := by
  have hc (k : ℝ) : Tendsto (g k) (𝓝 0) (𝓝 (2 - k)) := by
    have h : Continuous (g k) := by unfold g; fun_prop
    simpa [g] using h.tendsto 0
  filter_upwards [(hc (2 - ε)).eventually_const_lt (u := 0) (by linarith),
    (hc (2 + ε)).eventually_lt_const (u := 0) (by linarith)] with y h1 h2
  have hk : ContinuousOn (fun k ↦ g k y) (Icc (2 - ε) (2 + ε)) := by
    unfold g; fun_prop
  obtain ⟨k, hk1, hk2⟩ := intermediate_value_Icc' (by linarith) hk ⟨h2.le, h1.le⟩
  refine ⟨k * y ^ 2, by rw [f_eq]; simp only at hk2; rw [hk2, mul_zero], ?_⟩
  rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg y)]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hk1.1], by linarith [hk1.2]⟩)
    (sq_nonneg y)

/-- On this branch `x/y` is as small as one likes: the tangent is not the line `x = y`. -/
@[euler "E814, 391"]
theorem not_the_line {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[≠] (0 : ℝ), ∃ x, f x y = 0 ∧ 0 < x ∧ |x / y| ≤ ε := by
  have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), 3 * |y| < ε := by
    have : Tendsto (fun y : ℝ ↦ 3 * |y|) (𝓝 0) (𝓝 (3 * |0|)) := by
      exact (Continuous.tendsto (by fun_prop) 0)
    rw [abs_zero, mul_zero] at this
    exact this.eventually_lt_const hε
  filter_upwards [(branch one_pos).filter_mono nhdsWithin_le_nhds,
    h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y ⟨x, hx, h⟩ h2 hy
  have hy1 : y ≠ 0 := hy
  have hy0 : 0 < |y| := abs_pos.2 hy1
  have hy2 : 0 < y ^ 2 := by positivity
  rw [abs_le] at h
  have hx0 : 0 < x := by linarith [h.1]
  refine ⟨x, hx, hx0, ?_⟩
  rw [abs_div, abs_of_pos hx0, div_le_iff₀ hy0]
  have : y ^ 2 = |y| * |y| := by rw [← sq, sq_abs]
  nlinarith [h.2]

end Euler.E814
