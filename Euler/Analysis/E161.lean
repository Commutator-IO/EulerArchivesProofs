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
# Euler, E161: when a pushed cone falls over (§ 22, p. 236)

Leonhard Euler, « De motu corporum super plano horizontali aspero », Commentarii academiae
scientiarum Petropolitanae 13 (1751), pp. 220–254.

**What the pages state.** A body pushed along a rough plane falls over if `AC/GC < F/P`, where `GC`
is the height of the centre of gravity, `AC` its distance from the edge and `F/P` the friction,
taken as `1/3`. A prism falls if its height is more than three times the diameter of its base; a
pyramid or a cone, if the ratio is greater than `9` to `2`.

**What this file proves.** The rule for the prism is right (`prism`). For the cone the centre of
gravity is at a quarter of the height (`centroid`), and the ratio is `6` to `1` (`cone`). A cone
five times as high as its base is wide does not fall, though `5 > 9/2` (`five`). The ratio `9` to
`2` belongs to a height of the centre of gravity of one third, as in a triangle (`triangle`).

**Limits.** The rule `AC/GC < F/P` is Euler's, from § 21.
-/

namespace Euler.E161

open intervalIntegral

/-- The height of the centre of gravity of a cone or pyramid of height `h`, whose section at the
height `z` is as `(1 − z/h)²`. -/
@[euler "E161, 236"]
theorem centroid (h : ℝ) (hh : 0 < h) :
    (∫ z in (0 : ℝ)..h, z * (1 - z / h) ^ 2) / (∫ z in (0 : ℝ)..h, (1 - z / h) ^ 2) = h / 4 := by
  have h1 : ∫ z in (0 : ℝ)..h, z * (1 - z / h) ^ 2 = h ^ 2 / 12 := by
    have hd : ∀ z ∈ Set.uIcc 0 h, HasDerivAt
        (fun z ↦ z ^ 2 / 2 - 2 / h * (z ^ 3 / 3) + 1 / h ^ 2 * (z ^ 4 / 4))
        (z * (1 - z / h) ^ 2) z := by
      intro z _
      refine ((((hasDerivAt_pow 2 z).div_const 2).sub
        (((hasDerivAt_pow 3 z).div_const 3).const_mul (2 / h))).add
        (((hasDerivAt_pow 4 z).div_const 4).const_mul (1 / h ^ 2))).congr_deriv ?_
      push_cast
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp
    ring
  have h2 : ∫ z in (0 : ℝ)..h, (1 - z / h) ^ 2 = h / 3 := by
    have hd : ∀ z ∈ Set.uIcc 0 h, HasDerivAt
        (fun z ↦ z - 2 / h * (z ^ 2 / 2) + 1 / h ^ 2 * (z ^ 3 / 3)) ((1 - z / h) ^ 2) z := by
      intro z _
      refine (((hasDerivAt_id' z).sub
        (((hasDerivAt_pow 2 z).div_const 2).const_mul (2 / h))).add
        (((hasDerivAt_pow 3 z).div_const 3).const_mul (1 / h ^ 2))).congr_deriv ?_
      push_cast
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp
    ring
  rw [h1, h2]
  field_simp
  norm_num

/-- The prism of height `h` and diameter `d` falls if and only if `h > 3d`. -/
@[euler "E161, 236"]
theorem prism (h d : ℝ) (hh : 0 < h) : d / 2 / (h / 2) < 1 / 3 ↔ 3 * d < h := by
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

/-- The cone falls if and only if `h > 6d`. -/
@[euler "E161, 236"]
theorem cone (h d : ℝ) (hh : 0 < h) : d / 2 / (h / 4) < 1 / 3 ↔ 6 * d < h := by
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

/-- A cone five times as high as wide does not fall, against the ratio `9 : 2`. -/
@[euler "E161, 236"]
theorem five (d : ℝ) (hd : 0 < d) : 9 / 2 * d < 5 * d ∧ ¬ d / 2 / (5 * d / 4) < 1 / 3 := by
  rw [cone _ _ (by positivity)]
  constructor <;> linarith

/-- The ratio `9 : 2` is got from a centre of gravity at a third of the height. -/
@[euler "E161, 236"]
theorem triangle (h d : ℝ) (hh : 0 < h) : d / 2 / (h / 3) < 1 / 3 ↔ 9 / 2 * d < h := by
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

end Euler.E161
