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
# Euler, E94: the two headings of a boat (pp. 28–30)

Leonhard Euler, « De motu cymbarum remis propulsarum in fluviis », Commentarii academiae scientiarum
Petropolitanae 10 (1747), pp. 22–39.

**What the pages state.** A boat of the speed `c` is to come from `A` to the point `C` of the other
bank; the river is `a` broad, `BC = f`, and `ab` is the area of the speeds of the water. The sine
`m` and the cosine `n` of the heading satisfy `mcf = ab − nac`, and there can be two headings. Half
their difference has the sine `ab/(c√(aa + ff))` and the cosine
`2ab√(aacc + ccff − aabb)/(cc(aa + ff))` (Cor. 8, p. 30).

**What this file proves.** The first is the cosine of half the difference, up to its sign, and the
second is the sine of the whole difference (`page_30`).
-/

open Real

namespace Euler.E094

/-- **Cor. 8, p. 30**: `s` and `t` are the two headings. -/
@[euler "E94, 30"]
theorem page_30 {a b c f s t : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (h1 : sin s * c * f = a * b - cos s * a * c) (h2 : sin t * c * f = a * b - cos t * a * c)
    (hst : sin ((s - t) / 2) ≠ 0) :
    cos ((s - t) / 2) ^ 2 = (a * b / (c * √(a ^ 2 + f ^ 2))) ^ 2 ∧
    sin (s - t) ^ 2 = (2 * a * b) ^ 2 * (a ^ 2 * c ^ 2 + c ^ 2 * f ^ 2 - a ^ 2 * b ^ 2) /
      (c ^ 2 * (a ^ 2 + f ^ 2)) ^ 2 := by
  have es : s = (s + t) / 2 + (s - t) / 2 := by ring
  have et : t = (s + t) / 2 - (s - t) / 2 := by ring
  rw [show sin (s - t) = 2 * sin ((s - t) / 2) * cos ((s - t) / 2) by
    rw [← sin_two_mul]; congr 1; ring]
  rw [es, sin_add, cos_add] at h1
  rw [et, sin_sub, cos_sub] at h2
  generalize (s + t) / 2 = u at h1 h2
  generalize (s - t) / 2 = d at h1 h2 hst ⊢
  have q1 := sin_sq_add_cos_sq u
  have q2 := sin_sq_add_cos_sq d
  generalize sin u = p at h1 h2 q1
  generalize cos u = q at h1 h2 q1
  generalize sin d = x at h1 h2 hst q2 ⊢
  generalize cos d = y at h1 h2 q2 ⊢
  have k1 : f * q - a * p = 0 := by
    have : c * x * (f * q - a * p) = 0 := by linear_combination (h1 - h2) / 2
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hc hst)
  have k2 : c * y * (f * p + a * q) = a * b := by linear_combination (h1 + h2) / 2
  have k3 : (f * p + a * q) ^ 2 = a ^ 2 + f ^ 2 := by
    linear_combination (a ^ 2 + f ^ 2) * q1 - (f * q - a * p) * k1
  have hD : 0 < a ^ 2 + f ^ 2 := by positivity
  have k4 : y ^ 2 * (c ^ 2 * (a ^ 2 + f ^ 2)) = a ^ 2 * b ^ 2 := by
    rw [← k3]
    linear_combination (c * y * (f * p + a * q) + a * b) * k2
  constructor
  · rw [div_pow, mul_pow, mul_pow, sq_sqrt hD.le, eq_div_iff (by positivity), k4]
  · rw [eq_div_iff (by positivity)]
    linear_combination (4 * x ^ 2 * (c ^ 2 * (a ^ 2 + f ^ 2))) * k4 +
      4 * a ^ 2 * b ^ 2 * (c ^ 2 * (a ^ 2 + f ^ 2)) * q2 - 4 * a ^ 2 * b ^ 2 * k4

end Euler.E094
