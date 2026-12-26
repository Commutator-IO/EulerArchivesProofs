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
# Euler, E757: surfaces cut at right angles (§ 29, p. 46)

Leonhard Euler, « De problemate traiectoriarum orthogonalium ad superficies translato », Mémoires de
l'académie impériale des sciences de St.-Pétersbourg 7 (1820), pp. 33–60.

**What the pages state.** The surfaces `az^λ = xx + yy + nzz` are cut at right angles by
`(2 + ((λ − 2)/λ)n)zz + xx + yy = (xx + yy)^((2 − λ)n/(2λ)) F(y/x)`.
The proof, Euler says, is manifest.

**What this file proves.** For `λ = 2` the theorem is false: the cone `zz = xx + yy` and the surface
`2zz + xx + yy = 3` are not at right angles at the point `(1, 0, 1)` (`printed`). The right equation
is `((2 + (λ − 2)n)/λ)zz + xx + yy = (xx + yy)^((2 − λ)n/2) F(y/x)`, for every `λ` but `0`, every
`n` and every `F` that has a derivative, at the points where `z > 0` and `x` is not `0` (`right`).

**Already known.** The Open Math Heritage translation (2026) says in its note 14 that the theorem
fails, and gives a corrected form.
-/

namespace Euler.E757

open Real

/-- The surfaces to be cut are those on which this `a` is constant. -/
@[euler "E757, 46"]
noncomputable def a (n l x y z : ℝ) : ℝ := (x ^ 2 + y ^ 2 + n * z ^ 2) / z ^ l

/-- The cutting surfaces are those where this is zero, for a function `F`. -/
@[euler "E757, 46"]
noncomputable def G (k e : ℝ) (F : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  k * z ^ 2 + x ^ 2 + y ^ 2 - (x ^ 2 + y ^ 2) ^ e * F (y / x)

/-- At `(x, y, z)` the normals of the surfaces `a = Const.` and `G = 0` are at right angles. -/
def RightAngle (n l k e : ℝ) (F : ℝ → ℝ) (x y z : ℝ) : Prop :=
  deriv (fun x ↦ a n l x y z) x * deriv (fun x ↦ G k e F x y z) x +
    deriv (fun y ↦ a n l x y z) y * deriv (fun y ↦ G k e F x y z) y +
      deriv (fun z ↦ a n l x y z) z * deriv (fun z ↦ G k e F x y z) z = 0

theorem deriv_a (n l x y : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (fun x ↦ a n l x y z) x = 2 * x / z ^ l ∧ deriv (fun y ↦ a n l x y z) y = 2 * y / z ^ l ∧
    deriv (fun z ↦ a n l x y z) z =
      (2 * n * z - l * (x ^ 2 + y ^ 2 + n * z ^ 2) / z) / z ^ l := by
  have hl := rpow_pos_of_pos hz l
  refine ⟨?_, ?_, ?_⟩
  · refine (((((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (n * z ^ 2)).div_const
      (z ^ l)).congr_deriv ?_).deriv
    norm_num
  · refine (((((hasDerivAt_pow 2 y).const_add (x ^ 2)).add_const (n * z ^ 2)).div_const
      (z ^ l)).congr_deriv ?_).deriv
    norm_num
  · refine (((((hasDerivAt_pow 2 z).const_mul n).const_add (x ^ 2 + y ^ 2)).div
      (hasDerivAt_rpow_const (p := l) (.inl hz.ne')) hl.ne').congr_deriv ?_).deriv
    rw [rpow_sub_one hz.ne']
    field_simp
    norm_num
    ring

theorem deriv_G (k e : ℝ) {F : ℝ → ℝ} {F' x : ℝ} (hx : x ≠ 0) (y z : ℝ)
    (hF : HasDerivAt F F' (y / x)) :
    deriv (fun x ↦ G k e F x y z) x = 2 * x - (2 * x * e * (x ^ 2 + y ^ 2) ^ e / (x ^ 2 + y ^ 2) *
      F (y / x) - (x ^ 2 + y ^ 2) ^ e * (F' * (y / x ^ 2))) ∧
    deriv (fun y ↦ G k e F x y z) y = 2 * y - (2 * y * e * (x ^ 2 + y ^ 2) ^ e / (x ^ 2 + y ^ 2) *
      F (y / x) + (x ^ 2 + y ^ 2) ^ e * (F' * (1 / x))) ∧
    deriv (fun z ↦ G k e F x y z) z = 2 * k * z := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x ↦ (x ^ 2 + y ^ 2) ^ e) _ x :=
      ((hasDerivAt_pow 2 x).add_const (y ^ 2)).rpow_const (p := e) (.inl hr)
    have h2 : HasDerivAt (fun x ↦ F (y / x)) _ x :=
      hF.comp x ((hasDerivAt_const x y).div (hasDerivAt_id x) hx)
    refine (((((hasDerivAt_pow 2 x).const_add (k * z ^ 2)).add_const (y ^ 2)).sub
      (h1.mul h2)).congr_deriv ?_).deriv
    rw [rpow_sub_one hr]
    push_cast
    simp only [pow_one]
    ring
  · have h1 : HasDerivAt (fun y ↦ (x ^ 2 + y ^ 2) ^ e) _ y :=
      ((hasDerivAt_pow 2 y).const_add (x ^ 2)).rpow_const (p := e) (.inl hr)
    have h2 : HasDerivAt (fun y ↦ F (y / x)) _ y := hF.comp y ((hasDerivAt_id y).div_const x)
    refine ((((hasDerivAt_pow 2 y).const_add (k * z ^ 2 + x ^ 2)).sub
      (h1.mul h2)).congr_deriv ?_).deriv
    rw [rpow_sub_one hr]
    push_cast
    simp only [pow_one]
    ring
  · refine (((((((hasDerivAt_pow 2 z).const_mul k).add_const (x ^ 2)).add_const (y ^ 2))).sub_const
      ((x ^ 2 + y ^ 2) ^ e * F (y / x))).congr_deriv ?_).deriv
    norm_num
    ring

/-- **§ 29, put right**. -/
@[euler "E757, 46"]
theorem right {l : ℝ} (hl : l ≠ 0) (n : ℝ) {F : ℝ → ℝ} {x y z : ℝ} (hx : x ≠ 0) (hz : 0 < z)
    (hF : DifferentiableAt ℝ F (y / x))
    (hG : G ((2 + (l - 2) * n) / l) ((2 - l) * n / 2) F x y z = 0) :
    RightAngle n l ((2 + (l - 2) * n) / l) ((2 - l) * n / 2) F x y z := by
  obtain ⟨a1, a2, a3⟩ := deriv_a n l x y hz
  obtain ⟨g1, g2, g3⟩ :=
    deriv_G ((2 + (l - 2) * n) / l) ((2 - l) * n / 2) hx y z hF.hasDerivAt
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hzl := (rpow_pos_of_pos hz l).ne'
  rw [RightAngle, a1, a2, a3, g1, g2, g3]
  rw [G] at hG
  generalize (x ^ 2 + y ^ 2) ^ ((2 - l) * n / 2) = R at *
  generalize z ^ l = Z at *
  generalize deriv F (y / x) = D at *
  generalize F (y / x) = f at *
  have hR : R * f = (2 + (l - 2) * n) / l * z ^ 2 + x ^ 2 + y ^ 2 := by linarith
  have e : ∀ e : ℝ, 2 * x / Z * (2 * x - (2 * x * e * R / (x ^ 2 + y ^ 2) * f -
      R * (D * (y / x ^ 2)))) + 2 * y / Z * (2 * y - (2 * y * e * R / (x ^ 2 + y ^ 2) * f +
      R * (D * (1 / x)))) = (4 * (x ^ 2 + y ^ 2) - 4 * e * (R * f)) / Z := by
    intro e
    field_simp
    ring
  rw [e, hR]
  field_simp
  ring

/-- **§ 29** as printed is false for `λ = 2`, here with `n = 0` and `F = 3`. The point `(1, 0, 1)`
is on the cone `zz = xx + yy` and on the surface `2zz + xx + yy = 3`, which are not at right
angles. -/
@[euler "E757, 46"]
theorem printed : a 0 2 1 0 1 = 1 ∧
    G (2 + (2 - 2) / 2 * 0) ((2 - 2) / (2 * 2) * 0) (fun _ ↦ 3) 1 0 1 = 0 ∧
    ¬ RightAngle 0 2 (2 + (2 - 2) / 2 * 0) ((2 - 2) / (2 * 2) * 0) (fun _ ↦ 3) 1 0 1 := by
  refine ⟨by norm_num [a], by norm_num [G], fun h ↦ ?_⟩
  obtain ⟨a1, a2, a3⟩ := deriv_a 0 2 1 0 one_pos
  obtain ⟨g1, g2, g3⟩ := deriv_G (2 + (2 - 2) / 2 * 0) ((2 - 2) / (2 * 2) * 0) one_ne_zero 0 1
    (hasDerivAt_const (0 / 1 : ℝ) (3 : ℝ))
  rw [RightAngle, a1, a2, a3, g1, g2, g3] at h
  norm_num at h

end Euler.E757
