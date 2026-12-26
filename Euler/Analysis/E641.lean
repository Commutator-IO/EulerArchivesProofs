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
# Euler, E641: a motion that Euler declares impossible (§ 26, p. 162)

Leonhard Euler, « De motu quodam maxime memorabili, satis quidem simplici, at solutu
difficillimo », Nova Acta academiae scientiarum imperialis Petropolitanae 5 (1789), pp. 149–175.

**What the pages state.** A cylinder of radius `a` slides on a smooth table, held by a thread that
is fixed at `O` and wound round it. The free part of the thread is `av`, its direction `θ`, and the
cylinder has turned by `φ = v − θ`. If at the beginning `v = f`, `dv/dt = α` and `dθ/dt = β`, the
motion, Euler says, « cannot subsist according to the principles of mechanics » unless
`2nα > (ff + n)β`, where `n = 1 + c/a` and `Mac` is the moment of inertia.

**What this file proves.** This is false. For the uniform cylinder (`c = a/2`, `n = 3/2`), with
`a = 1`, `f = 1`, `α = 0`, `β = 1`, the condition fails; but the equations of § 6 have a solution
for all times, with a thread that is always stretched and has a positive length (`section_26`). It
is `v = √(1 + 5tt/3)`, with `dθ/dt = (1 + t/v)/(1 + 2tt/3)`.

**Already known.** The Open Math Heritage translation (2026) notes that the restriction is not
proved (note 10).
-/

namespace Euler.E641

open Real

/-- The free part of the thread. -/
noncomputable def v (t : ℝ) : ℝ := √(1 + 5 * t ^ 2 / 3)

/-- The angular velocity of the thread. -/
noncomputable def w (t : ℝ) : ℝ := (1 + t / v t) / (1 + 2 * t ^ 2 / 3)

theorem v_pos (t : ℝ) : 0 < v t := sqrt_pos.2 (by positivity)

theorem v_sq (t : ℝ) : v t ^ 2 = 1 + 5 * t ^ 2 / 3 := sq_sqrt (by positivity)

theorem w_pos (t : ℝ) : 0 < w t := by
  have hv := v_pos t
  refine div_pos ?_ (by positivity)
  rw [show 1 + t / v t = (v t + t) / v t by field_simp]
  refine div_pos ?_ hv
  have : -t < v t := lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg t])
  linarith

theorem hasDerivAt_v (t : ℝ) : HasDerivAt v (5 * t / (3 * v t)) t := by
  have h : HasDerivAt (fun t : ℝ ↦ 1 + 5 * t ^ 2 / 3) (10 * t / 3) t :=
    ((((hasDerivAt_pow 2 t).const_mul 5).div_const 3).const_add 1).congr_deriv (by norm_num; ring)
  refine (h.sqrt (by positivity)).congr_deriv ?_
  change 10 * t / 3 / (2 * v t) = _
  have := (v_pos t).ne'
  field_simp
  ring

theorem hasDerivAt_w (t : ℝ) :
    HasDerivAt w ((w t ^ 2 - 2 * (5 * t / (3 * v t)) * w t) / v t) t := by
  have hv := (v_pos t).ne'
  have h2 := v_sq t
  have hd : 1 + 2 * t ^ 2 / 3 ≠ 0 := by positivity
  have h : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t ^ 2 / 3) (4 * t / 3) t :=
    ((((hasDerivAt_pow 2 t).const_mul 2).div_const 3).const_add 1).congr_deriv (by norm_num; ring)
  refine ((((hasDerivAt_id t).div (hasDerivAt_v t) hv).const_add 1).div h hd).congr_deriv ?_
  simp only [w, id, Pi.div_apply]
  generalize v t = V at *
  field_simp
  linear_combination (-6 * t ^ 2 - 12 * V * t) * h2

theorem hasDerivAt_v' (t : ℝ) : HasDerivAt (fun t ↦ 5 * t / (3 * v t)) (5 / (3 * v t ^ 3)) t := by
  have hv := (v_pos t).ne'
  refine (((hasDerivAt_id t).const_mul 5).div ((hasDerivAt_v t).const_mul 3)
    (by positivity)).congr_deriv ?_
  have h2 := v_sq t
  simp only [id]
  field_simp
  linear_combination 3 * h2

/-- **§ 26** is false. The centre of the cylinder is at `(x, y)`, the length and the direction of
the thread are `v` and `θ`, the cylinder has turned by `v − θ`, and `T` is the tension, with the
constant factor `2g/M` included. At the beginning `v = 1`, `dv/dt = 0`, `dθ/dt = 1`, against the
condition `2nα > (ff + n)β`; the equations of § 6, for `a = 1` and `c = 1/2`, are satisfied for
ever. -/
@[euler "E641, 150, 151, 162"]
theorem section_26 : ¬ (2 * (3 / 2) * 0 > ((1 : ℝ) ^ 2 + 3 / 2) * 1) ∧
    ∃ v θ x y T : ℝ → ℝ, v 0 = 1 ∧ deriv v 0 = 0 ∧ θ 0 = 0 ∧ deriv θ 0 = 1 ∧
      ∀ t, 0 < v t ∧ 0 < T t ∧
        x t = v t * cos (θ t) - sin (θ t) ∧ y t = v t * sin (θ t) + cos (θ t) ∧
        ∃ x' y' φ' : ℝ → ℝ, (∀ t, HasDerivAt x (x' t) t) ∧ (∀ t, HasDerivAt y (y' t) t) ∧
          (∀ t, HasDerivAt (fun t ↦ v t - θ t) (φ' t) t) ∧
          HasDerivAt x' (-T t * cos (θ t)) t ∧ HasDerivAt y' (-T t * sin (θ t)) t ∧
          HasDerivAt φ' (T t / (1 / 2)) t := by
  have hcv : Continuous v := continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_v t).continuousAt
  have hcw : Continuous w := continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_w t).continuousAt
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, θ = fun t ↦ ∫ s in (0 : ℝ)..t, w s := ⟨_, rfl⟩
  have hθ' (t : ℝ) : HasDerivAt θ (w t) t := by
    rw [hθ]
    exact intervalIntegral.integral_hasDerivAt_right (hcw.intervalIntegrable _ _)
      hcw.aestronglyMeasurable.stronglyMeasurableAtFilter hcw.continuousAt
  refine ⟨by norm_num, v, θ, fun t ↦ v t * cos (θ t) - sin (θ t),
    fun t ↦ v t * sin (θ t) + cos (θ t), fun t ↦ v t * w t ^ 2 / 3, by simp [v],
    by rw [(hasDerivAt_v 0).deriv]; simp, by simp [hθ],
    by rw [(hθ' 0).deriv]; simp [w], fun t ↦ ?_⟩
  have hv := v_pos t
  have hw := w_pos t
  have key : 5 / (3 * v t ^ 3) - (w t ^ 2 - 2 * (5 * t / (3 * v t)) * w t) / v t =
      v t * w t ^ 2 / 3 / (1 / 2) := by
    have h2 := v_sq t
    simp only [w]
    generalize v t = V at *
    have hd : 1 + 2 * t ^ 2 / 3 ≠ 0 := by positivity
    field_simp
    linear_combination -(36 * t * V + 48 * t ^ 2 + 18 * V ^ 2 + 45) * h2
  refine ⟨hv, by positivity, rfl, rfl,
    fun t ↦ (5 * t / (3 * v t) - w t) * cos (θ t) - v t * w t * sin (θ t),
    fun t ↦ (5 * t / (3 * v t) - w t) * sin (θ t) + v t * w t * cos (θ t),
    fun t ↦ 5 * t / (3 * v t) - w t, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_, ?_⟩
  · refine (((hasDerivAt_v t).mul (hθ' t).cos).sub (hθ' t).sin).congr_deriv ?_
    ring
  · refine (((hasDerivAt_v t).mul (hθ' t).sin).add (hθ' t).cos).congr_deriv ?_
    ring
  · exact (hasDerivAt_v t).sub (hθ' t)
  · refine ((((hasDerivAt_v' t).sub (hasDerivAt_w t)).mul (hθ' t).cos).sub
      (((hasDerivAt_v t).mul (hasDerivAt_w t)).mul (hθ' t).sin)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [key]
    field_simp
    ring
  · refine ((((hasDerivAt_v' t).sub (hasDerivAt_w t)).mul (hθ' t).sin).add
      (((hasDerivAt_v t).mul (hasDerivAt_w t)).mul (hθ' t).cos)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [key]
    field_simp
    ring
  · exact ((hasDerivAt_v' t).sub (hasDerivAt_w t)).congr_deriv key

end Euler.E641
