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
# Euler, E429: a root lost in an integration (§ 38, Exemplum, pp. 102–104)

Leonhard Euler, « De variis integrabilitatis generibus », Novi Commentarii academiae scientiarum
Petropolitanae 17 (1773), pp. 70–104.

**What the pages state.** For `dp/(1+pp)^{3/2} − n dx/√(xx+yy) = 0` with `dy = p dx`, put
`y/x = (p + q)/(1 − pq)`. The multiplier `M = q√(1+pp)/(q + n√(1+qq))` is said to give
`du = dp/(1+pp) + n dq/(q + n√(1+qq))`, whence the integral `u = b`.

**What this file proves.** The multiplier is right, but it gives
`dp/(1+pp) + n dq/((q + n√(1+qq))√(1+qq))` (`multiplier`). Along every solution this corrected sum
vanishes, and the printed one does not, wherever `n`, `q` and `dq` are not zero (`section_38`): so
`u = b`, as printed, is not an integral.

**Limits.** The variables are taken as differentiable functions of a parameter, with `x > 0` and
`pq < 1`. The values of `x` and `y` at the end of the example do not depend on the slip. -/

namespace Euler.E429

open Real

/-- The multiplier of p. 103 applied to the proposed formula. `x`, `y`, `p`, `q` are functions of a
parameter `t`, and the accented letters their derivatives. -/
@[euler "E429, 103"]
theorem multiplier (n : ℝ) (x p q : ℝ → ℝ) (t x' p' q' : ℝ) (hx : HasDerivAt x x' t)
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) (hx0 : 0 < x t) (hpq : 0 < 1 - p t * q t)
    (hq0 : q t ≠ 0) (hM : q t + n * √(1 + q t ^ 2) ≠ 0)
    (hy : HasDerivAt (fun s ↦ x s * ((p s + q s) / (1 - p s * q s))) (p t * x') t) :
    q t * √(1 + p t ^ 2) / (q t + n * √(1 + q t ^ 2)) *
      (p' / √(1 + p t ^ 2) ^ 3 -
        n * x' / √(x t ^ 2 + (x t * ((p t + q t) / (1 - p t * q t))) ^ 2)) =
      p' / (1 + p t ^ 2) + n * q' / ((q t + n * √(1 + q t ^ 2)) * √(1 + q t ^ 2)) := by
  have h := hy.unique (hx.mul ((hp.add hq).div ((hp.mul hq).const_sub 1) hpq.ne'))
  simp only [Pi.add_apply] at h
  have hP : 0 < √(1 + p t ^ 2) := by positivity
  have hQ : 0 < √(1 + q t ^ 2) := by positivity
  have hP2 : √(1 + p t ^ 2) ^ 2 = 1 + p t ^ 2 := sq_sqrt (by positivity)
  have hQ2 : √(1 + q t ^ 2) ^ 2 = 1 + q t ^ 2 := sq_sqrt (by positivity)
  have hr : √(x t ^ 2 + (x t * ((p t + q t) / (1 - p t * q t))) ^ 2) =
      x t * √(1 + p t ^ 2) * √(1 + q t ^ 2) / (1 - p t * q t) := by
    rw [← sqrt_sq (show 0 ≤ x t * √(1 + p t ^ 2) * √(1 + q t ^ 2) / (1 - p t * q t) by positivity)]
    congr 1
    rw [div_pow, show (x t * √(1 + p t ^ 2) * √(1 + q t ^ 2)) ^ 2 = x t ^ 2 *
      √(1 + p t ^ 2) ^ 2 * √(1 + q t ^ 2) ^ 2 by ring, hP2, hQ2]
    field_simp
    ring
  rw [hr]
  generalize √(1 + p t ^ 2) = P at *
  generalize √(1 + q t ^ 2) = Q at *
  generalize x t = X, p t = p, q t = q at *
  have hd := hpq.ne'
  -- the value of `x'`
  have hx' : x' * q * P ^ 2 * (1 - p * q) = -X * (p' * Q ^ 2 + q' * P ^ 2) := by
    rw [hP2, hQ2]
    have h' : p * x' * (1 - p * q) ^ 2 = x' * (p + q) * (1 - p * q) +
        X * ((p' + q') * (1 - p * q) + (p + q) * (p' * q + p * q')) := by
      rw [h]
      field_simp
      ring
    linear_combination -h'
  rw [← hP2]
  field_simp
  linear_combination (-n) * hx'

/-- Along a solution the corrected sum vanishes; the printed one, without the root, does not where
`n`, `q` and `dq` are not zero. -/
@[euler "E429, 103"]
theorem section_38 (n : ℝ) (x p q : ℝ → ℝ) (t x' p' q' : ℝ) (hx : HasDerivAt x x' t)
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) (hx0 : 0 < x t) (hpq : 0 < 1 - p t * q t)
    (hq0 : q t ≠ 0) (hM : q t + n * √(1 + q t ^ 2) ≠ 0)
    (hy : HasDerivAt (fun s ↦ x s * ((p s + q s) / (1 - p s * q s))) (p t * x') t)
    (hsol : p' / √(1 + p t ^ 2) ^ 3 -
      n * x' / √(x t ^ 2 + (x t * ((p t + q t) / (1 - p t * q t))) ^ 2) = 0) :
    p' / (1 + p t ^ 2) + n * q' / ((q t + n * √(1 + q t ^ 2)) * √(1 + q t ^ 2)) = 0 ∧
      (n ≠ 0 → q' ≠ 0 → p' / (1 + p t ^ 2) + n * q' / (q t + n * √(1 + q t ^ 2)) ≠ 0) := by
  have h := multiplier n x p q t x' p' q' hx hp hq hx0 hpq hq0 hM hy
  rw [hsol, mul_zero] at h
  refine ⟨h.symm, fun hn hq' h' ↦ ?_⟩
  have hQ : 1 < √(1 + q t ^ 2) := by
    rw [lt_sqrt zero_le_one]
    have := pow_pos (abs_pos.2 hq0) 2
    rw [sq_abs] at this
    linarith
  have e : n * q' / (q t + n * √(1 + q t ^ 2)) =
      n * q' / ((q t + n * √(1 + q t ^ 2)) * √(1 + q t ^ 2)) := by linarith
  generalize √(1 + q t ^ 2) = Q at *
  have hQ0 : Q ≠ 0 := by positivity
  field_simp at e
  linarith

end Euler.E429
