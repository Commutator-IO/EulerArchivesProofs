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
# Euler, E322: the surfaces whose normals are all equal (§§ 20–22, pp. 23–26)

Leonhard Euler, « De usu functionum discontinuarum in analysi », Novi Commentarii academiae
scientiarum Petropolitanae 11 (1767), pp. 3–27.

**What the pages state.** Find the surfaces such that the normal, drawn from the surface to a fixed
plane, has everywhere the same length `a`: `z √(1 + pp + qq) = a`. Euler's general solution is,
with an arbitrary function `F` and its derivative `Ω`, `y cos ω − x sin ω = Ω` and
`√(aa − zz) = F − x cos ω − y sin ω`; in the plane one draws any curve, and around it, as an axis,
circles of the radius `a`.

**What this file proves.** The solution is right (`section_21`), and where `z < a` the problem is
to find a function `√(aa − zz)` with a gradient of length `1` (`eikonal`). But it is not complete.
The plane `z = a` has the property (`plane`), and it is given neither by the formulas
(`plane_not_in_formulas`) nor by the construction, unless the « curve » is the whole plane
(`plane_not_in_construction`). Euler loses it when he divides by `sin Φ`. -/

namespace Euler.E322

open Real

/-- The normal at the point `(x, y)` of the surface `z`, as far as the base, has the length `a`. -/
@[euler "E322, 24"]
def NormalEq (a : ℝ) (z : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  ∃ p q, HasDerivAt (fun x ↦ z x y) p x ∧ HasDerivAt (fun y ↦ z x y) q y ∧
    z x y * √(1 + p ^ 2 + q ^ 2) = a

/-- **§ 20**: the plane parallel to the base has the property. -/
@[euler "E322, 24"]
theorem plane (a x y : ℝ) : NormalEq a (fun _ _ ↦ a) x y :=
  ⟨0, 0, hasDerivAt_const x a, hasDerivAt_const y a, by simp⟩

/-- **§ 21**: the gradient of `w = F(ω) − x cos ω − y sin ω`, when `y cos ω − x sin ω = F'(ω)`. -/
@[euler "E322, 24, 25"]
theorem gradient {F Ω : ℝ → ℝ} {ω : ℝ → ℝ → ℝ} {x y ωx ωy : ℝ} (hF : ∀ s, HasDerivAt F (Ω s) s)
    (h1 : HasDerivAt (fun x ↦ ω x y) ωx x) (h2 : HasDerivAt (fun y ↦ ω x y) ωy y)
    (h : y * cos (ω x y) - x * sin (ω x y) = Ω (ω x y)) :
    HasDerivAt (fun x ↦ F (ω x y) - x * cos (ω x y) - y * sin (ω x y)) (-cos (ω x y)) x ∧
    HasDerivAt (fun y ↦ F (ω x y) - x * cos (ω x y) - y * sin (ω x y)) (-sin (ω x y)) y := by
  constructor
  · refine ((((hF _).comp x h1).sub ((hasDerivAt_id x).mul h1.cos)).sub
      (h1.sin.const_mul y)).congr_deriv ?_
    simp only [id]
    linear_combination -ωx * h
  · refine ((((hF _).comp y h2).sub (h2.cos.const_mul x)).sub
      ((hasDerivAt_id y).mul h2.sin)).congr_deriv ?_
    simp only [id]
    linear_combination -ωy * h

/-- **§ 21**: Euler's formulas give surfaces with the property, wherever `z > 0`. -/
@[euler "E322, 24, 25"]
theorem section_21 {a : ℝ} (ha : 0 < a) {F Ω : ℝ → ℝ} {ω : ℝ → ℝ → ℝ} {x y ωx ωy : ℝ}
    (hF : ∀ s, HasDerivAt F (Ω s) s) (h1 : HasDerivAt (fun x ↦ ω x y) ωx x)
    (h2 : HasDerivAt (fun y ↦ ω x y) ωy y)
    (h : y * cos (ω x y) - x * sin (ω x y) = Ω (ω x y))
    (hz : 0 < a ^ 2 - (F (ω x y) - x * cos (ω x y) - y * sin (ω x y)) ^ 2) :
    NormalEq a (fun x y ↦ √(a ^ 2 - (F (ω x y) - x * cos (ω x y) - y * sin (ω x y)) ^ 2))
      x y := by
  obtain ⟨g1, g2⟩ := gradient hF h1 h2 h
  refine ⟨_, _, ((g1.pow 2).const_sub (a ^ 2)).sqrt hz.ne',
    ((g2.pow 2).const_sub (a ^ 2)).sqrt hz.ne', ?_⟩
  have h3 := sq_sqrt hz.le
  have h4 := sqrt_pos.2 hz
  simp only [Pi.pow_apply]
  generalize F (ω x y) - x * cos (ω x y) - y * sin (ω x y) = w at *
  generalize √(a ^ 2 - w ^ 2) = Z at *
  rw [← sqrt_sq h4.le, ← sqrt_mul (sq_nonneg Z), sqrt_sq h4.le, ← sqrt_sq ha.le]
  congr 1
  have h5 := sin_sq_add_cos_sq (ω x y)
  norm_num
  field_simp
  linear_combination h3 + w ^ 2 * h5

/-- The equation for `w = √(aa − zz)`, where `z < a`: its gradient has the length `1`. -/
@[euler "E322, 24"]
theorem eikonal {a : ℝ} {z : ℝ → ℝ → ℝ} {x y : ℝ} (h0 : 0 < z x y) (ha : z x y < a)
    (h : NormalEq a z x y) : ∃ r s, HasDerivAt (fun x ↦ √(a ^ 2 - z x y ^ 2)) r x ∧
      HasDerivAt (fun y ↦ √(a ^ 2 - z x y ^ 2)) s y ∧ r ^ 2 + s ^ 2 = 1 := by
  obtain ⟨p, q, hp, hq, e⟩ := h
  have hw : 0 < a ^ 2 - z x y ^ 2 := by nlinarith
  refine ⟨_, _, ((hp.pow 2).const_sub (a ^ 2)).sqrt hw.ne',
    ((hq.pow 2).const_sub (a ^ 2)).sqrt hw.ne', ?_⟩
  have h3 := sq_sqrt hw.le
  have h4 := sqrt_pos.2 hw
  have h5 : z x y ^ 2 * (1 + p ^ 2 + q ^ 2) = a ^ 2 := by
    rw [← e, mul_pow, sq_sqrt (by positivity)]
  generalize √(a ^ 2 - z x y ^ 2) = w at *
  norm_num
  field_simp
  linear_combination h5 - h3

/-- **§ 21**: the plane `z = a`, for which `√(aa − zz) = 0`, is not contained in the formulas. -/
@[euler "E322, 25"]
theorem plane_not_in_formulas {F Ω : ℝ → ℝ} {ω ωx ωy : ℝ → ℝ → ℝ}
    (hF : ∀ s, HasDerivAt F (Ω s) s) (h1 : ∀ x y, HasDerivAt (fun x ↦ ω x y) (ωx x y) x)
    (h2 : ∀ x y, HasDerivAt (fun y ↦ ω x y) (ωy x y) y)
    (h : ∀ x y, y * cos (ω x y) - x * sin (ω x y) = Ω (ω x y)) :
    ¬ ∀ x y, F (ω x y) - x * cos (ω x y) - y * sin (ω x y) = 0 := by
  intro h0
  obtain ⟨g1, g2⟩ := gradient hF (h1 0 0) (h2 0 0) (h 0 0)
  simp only [h0] at g1 g2
  have e1 := g1.unique (hasDerivAt_const _ _)
  have e2 := g2.unique (hasDerivAt_const _ _)
  have := sin_sq_add_cos_sq (ω 0 0)
  rw [neg_eq_zero.1 e1, neg_eq_zero.1 e2] at this
  norm_num at this

/-- **§§ 20 and 22**: if every point of the plane `z = a` is on a circle of the radius `a`, in an
upright plane, with its centre on the « curve » `E` of the base, then `E` is the whole base. -/
@[euler "E322, 23, 24, 26"]
theorem plane_not_in_construction {a : ℝ} {E : Set (ℝ × ℝ)}
    (h : ∀ x y, ∃ M ∈ E, (x - M.1) ^ 2 + (y - M.2) ^ 2 + a ^ 2 = a ^ 2) : E = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨x, y⟩ ↦ ?_
  obtain ⟨⟨m, n⟩, hM, e⟩ := h x y
  have e1 : (x - m) ^ 2 = 0 := by nlinarith [sq_nonneg (x - m), sq_nonneg (y - n)]
  have e2 : (y - n) ^ 2 = 0 := by nlinarith [sq_nonneg (x - m), sq_nonneg (y - n)]
  rw [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e1),
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e2)]
  exact hM

end Euler.E322
