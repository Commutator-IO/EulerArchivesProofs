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
# Euler, E690: an integral put right (§§ 5–6, pp. 129–130)

Leonhard Euler, « Evolutio formulae integralis ∫∂z(3+zz)/((1+zz)∜(1+6zz+z⁴)) per logarithmos et
arcus circulares », Nova Acta Academiae Scientiarum Imperialis Petropolitanae 9 (1795), pp.
127–131.

**What the pages state.** With `v = ∜(1+6zz+z⁴)`, `p = (z−1)/v` and `q = v`, the integral is
`½ l (1+p)/(1−p) + ½ l (1+q)/(1−q) + A tang p − A tang q`; §§ 6 and 7 rest on it.

**What this file proves.** The formula is right with `q = v/(z+1)` (`integral_right`), as follows
from § 4, where `x = (z−1)/(z+1)`. With `q = v` it is not an integral of the proposed formula
(`integral_printed`, for `z = 1`).

**Limits.** `z > 0`. The logarithms are of the absolute values, so that the sign of `1 − q` for the
printed `q` is no objection. -/

namespace Euler.E690

open Real

/-- The fourth root of `1 + 6zz + z⁴`. -/
noncomputable def v (z : ℝ) : ℝ := (1 + 6 * z ^ 2 + z ^ 4) ^ (1 / 4 : ℝ)

theorem v_pos (z : ℝ) : 0 < v z := rpow_pos_of_pos (by positivity) _

theorem v_pow (z : ℝ) : v z ^ 4 = 1 + 6 * z ^ 2 + z ^ 4 := by
  rw [v, ← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num

theorem hasDerivAt_v (z : ℝ) : HasDerivAt v ((3 * z + z ^ 3) / v z ^ 3) z := by
  have h : HasDerivAt (fun y : ℝ ↦ 1 + 6 * y ^ 2 + y ^ 4) (12 * z + 4 * z ^ 3) z := by
    refine ((((hasDerivAt_pow 2 z).const_mul 6).const_add 1).add
      (hasDerivAt_pow 4 z)).congr_deriv ?_
    push_cast
    ring
  have hD : 0 < 1 + 6 * z ^ 2 + z ^ 4 := by positivity
  refine (h.rpow_const (p := 1 / 4) (Or.inl hD.ne')).congr_deriv ?_
  have e : (1 + 6 * z ^ 2 + z ^ 4) ^ (1 / 4 - 1 : ℝ) = v z / v z ^ 4 := by
    rw [v_pow, rpow_sub hD, rpow_one, v]
  rw [e]
  have := v_pos z
  field_simp
  ring

/-- The derivative of `½ l (1+f)/(1−f)`. -/
theorem half_log (f : ℝ → ℝ) (f' z : ℝ) (h : HasDerivAt f f' z) (h1 : 1 + f z ≠ 0)
    (h2 : 1 - f z ≠ 0) :
    HasDerivAt (fun y ↦ 1 / 2 * log ((1 + f y) / (1 - f y))) (f' / (1 - f z ^ 2)) z := by
  have h3 : 1 - f z ^ 2 ≠ 0 := by
    rw [show 1 - f z ^ 2 = (1 + f z) * (1 - f z) by ring]
    exact mul_ne_zero h1 h2
  refine (((h.const_add 1).div (h.const_sub 1) h2).log
    (div_ne_zero h1 h2) |>.const_mul (1 / 2)).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Euler's expression, for any `p` and `q`. -/
noncomputable def expr (p q : ℝ → ℝ) (z : ℝ) : ℝ :=
  1 / 2 * log ((1 + p z) / (1 - p z)) + 1 / 2 * log ((1 + q z) / (1 - q z)) +
    arctan (p z) - arctan (q z)

theorem hasDerivAt_expr (p q : ℝ → ℝ) (p' q' z : ℝ) (hp : HasDerivAt p p' z)
    (hq : HasDerivAt q q' z) (h1 : p z ^ 4 ≠ 1) (h2 : q z ^ 4 ≠ 1) :
    HasDerivAt (expr p q) (2 * p' / (1 - p z ^ 4) + 2 * q z ^ 2 * q' / (1 - q z ^ 4)) z := by
  have k : ∀ a : ℝ, a ^ 4 ≠ 1 → 1 + a ≠ 0 ∧ 1 - a ≠ 0 := by
    intro a ha
    constructor <;> intro h <;> apply ha
    · rw [show a = -1 by linarith]; norm_num
    · rw [show a = 1 by linarith]; norm_num
  refine (((half_log p p' z hp (k _ h1).1 (k _ h1).2).add
    (half_log q q' z hq (k _ h2).1 (k _ h2).2)).add hp.arctan |>.sub hq.arctan).congr_deriv ?_
  have a1 : 1 - p z ^ 4 = (1 - p z ^ 2) * (1 + p z ^ 2) := by ring
  have a2 : 1 - q z ^ 4 = (1 - q z ^ 2) * (1 + q z ^ 2) := by ring
  have b1 : (1 - p z ^ 2) * (1 + p z ^ 2) ≠ 0 := a1 ▸ sub_ne_zero.2 h1.symm
  have b2 : (1 - q z ^ 2) * (1 + q z ^ 2) ≠ 0 := a2 ▸ sub_ne_zero.2 h2.symm
  rw [a1, a2]
  have c1 := left_ne_zero_of_mul b1
  have c2 := left_ne_zero_of_mul b2
  field_simp
  ring

theorem hasDerivAt_p (z : ℝ) :
    HasDerivAt (fun y ↦ (y - 1) / v y) ((z + 1) ^ 3 / v z ^ 5) z := by
  have hv := v_pos z
  refine (((hasDerivAt_id' z).sub_const 1).div (hasDerivAt_v z) hv.ne').congr_deriv ?_
  have h := v_pow z
  field_simp
  linear_combination h

/-- § 5, with `q = v/(z+1)`. -/
@[euler "E690, 130"]
theorem integral_right (z : ℝ) (hz : 0 < z) :
    HasDerivAt (expr (fun y ↦ (y - 1) / v y) (fun y ↦ v y / (y + 1)))
      ((3 + z ^ 2) / ((1 + z ^ 2) * v z)) z := by
  have hv := v_pos z
  have h := v_pow z
  have hq : HasDerivAt (fun y ↦ v y / (y + 1)) ((z - 1) ^ 3 / (v z ^ 3 * (z + 1) ^ 2)) z := by
    refine ((hasDerivAt_v z).div ((hasDerivAt_id' z).add_const 1) (by positivity)).congr_deriv ?_
    field_simp
    linear_combination (-1 : ℝ) * h
  have e1 : 1 - ((z - 1) / v z) ^ 4 = 4 * z * (1 + z ^ 2) / v z ^ 4 := by
    rw [div_pow, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), h]
    ring
  have e2 : 1 - (v z / (z + 1)) ^ 4 = 4 * z * (1 + z ^ 2) / (z + 1) ^ 4 := by
    rw [div_pow, h, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  have p1 : 0 < 4 * z * (1 + z ^ 2) / v z ^ 4 := by positivity
  have p2 : 0 < 4 * z * (1 + z ^ 2) / (z + 1) ^ 4 := by positivity
  refine (hasDerivAt_expr _ _ _ _ z (hasDerivAt_p z) hq (by linarith)
    (by linarith)).congr_deriv ?_
  rw [e1, e2]
  field_simp
  ring

/-- With `q = v`, as printed, the derivative for `z = 1` is `6/(7v)` and not `2/v`. -/
@[euler "E690, 130"]
theorem integral_printed : ¬ HasDerivAt (expr (fun y ↦ (y - 1) / v y) v)
    ((3 + 1 ^ 2) / ((1 + 1 ^ 2) * v 1)) 1 := by
  intro h
  have hv := v_pos 1
  have h4 : v 1 ^ 4 = 8 := by rw [v_pow]; norm_num
  have h' := h.unique (hasDerivAt_expr _ _ _ _ 1 (hasDerivAt_p 1) (hasDerivAt_v 1) (by simp)
    (by rw [h4]; norm_num))
  rw [h4, show v 1 ^ 5 = 8 * v 1 by rw [← h4]; ring] at h'
  field_simp at h'
  rw [h4] at h'
  norm_num at h'

end Euler.E690
