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
# Euler, E422: imaginary roots of `2^α = 2α` (§ 24, p. 156)

Leonhard Euler, « Problematis cuiusdam geometrici prorsus singularis evolutio », Novi Commentarii
academiae scientiarum Petropolitanae 16 (1772), pp. 140–159.

**What the page states.** `α = μ + ν√−1` with `μ = 4.0980836`, `ν = 7.51850` makes `2^α = 2α`.

**What this file proves.** `2ν = 2^μ sin (ν log 2)` is needed (`imaginary_part`), and
`sin (ν log 2)` is negative when `ν` is between `4.6` and `9`. So there is no root there, whatever
`μ` is (`no_root`).

**Limits.** The true roots are not computed.
-/

namespace Euler.E422

/-- **p. 156, § 24**: the second of the two equations of the page. -/
@[euler "E422, 156"]
theorem imaginary_part {μ ν : ℝ} (h : (2 : ℂ) ^ (μ + ν * Complex.I) = 2 * (μ + ν * Complex.I)) :
    2 * ν = 2 ^ μ * Real.sin (ν * Real.log 2) := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have e : (2 : ℂ) ^ (μ + ν * Complex.I) =
      Complex.exp (((Real.log 2 * μ : ℝ) : ℂ) + ((ν * Real.log 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero, h2, ← Complex.ofReal_log (by norm_num)]
    congr 1
    push_cast
    ring
  rw [e] at h
  rw [Real.rpow_def_of_pos (by norm_num)]
  generalize Real.log 2 * μ = A at h ⊢
  generalize ν * Real.log 2 = B at h ⊢
  have him := congrArg Complex.im h
  rw [Complex.exp_im] at him
  simp at him
  exact him.symm

/-- **p. 156, § 24**: `ν = 7.5185` is not the imaginary part of a root. -/
@[euler "E422, 156"]
theorem no_root {ν : ℝ} (h1 : 4.6 ≤ ν) (h2 : ν ≤ 9) (μ : ℝ) :
    (2 : ℂ) ^ (μ + ν * Complex.I) ≠ 2 * (μ + ν * Complex.I) := by
  intro h
  have hi := imaginary_part h
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hs : Real.sin (ν * Real.log 2) < 0 := by
    have e : Real.sin (ν * Real.log 2) = -Real.sin (ν * Real.log 2 - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [e, neg_lt_zero]
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · nlinarith [Real.pi_lt_d2]
    · nlinarith [Real.pi_gt_d2]
  have hp : (0 : ℝ) < 2 ^ μ := by positivity
  nlinarith [mul_neg_of_pos_of_neg hp hs]

end Euler.E422
