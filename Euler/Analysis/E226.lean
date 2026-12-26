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
# Euler, E226: a solution of the equation of continuity that is not one (§§ 63–65, pp. 312–313)

Leonhard Euler, « Principes généraux du mouvement des fluides », Mémoires de l'académie des
sciences de Berlin 11 (1757), pp. 274–315.

**What the pages state.** All the particles of a fluid of density `q` move in the same direction,
with the cosines `α`, `β`, `γ` and the velocity `V`, so that
`dq/dt + α d(qV)/dx + β d(qV)/dy + γ d(qV)/dz = 0`. § 64: if `s(l dx + m dy + n dz − V dt) = dS`,
with `αl + βm + γn = 1`, then `q = s f(S)` for any function `f`. § 65: one may take `l = 1/α`, and
look for a factor `s` that makes `s(dx/α − V dt)` integrable while `y` and `z` are held constant.

**What this file proves.** § 64 is right (`section_64`). § 65 is false (`section_65`): for `V = y`,
in the direction `α = β = 1/√2`, `γ = 0`, the recipe allows `s = 1`, `S = x/α − yt` and `q = S`,
which does not satisfy the equation. The quantities to be held constant are `αy − βx` and
`αz − γx`. -/

namespace Euler.E226

open Real

/-- The left side of the equation of continuity, for the density `q` and the velocity `V`. -/
@[euler "E226, 312"]
noncomputable def continuity (α β γ : ℝ) (q V : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) : ℝ :=
  deriv (fun t ↦ q t x y z) t + α * deriv (fun x ↦ q t x y z * V t x y z) x +
    β * deriv (fun y ↦ q t x y z * V t x y z) y + γ * deriv (fun z ↦ q t x y z * V t x y z) z

/-- **§ 64**: `q = s f(S)` satisfies the equation, if `s` does and
`s(l dx + m dy + n dz − V dt) = dS`, with `αl + βm + γn = 1`. -/
@[euler "E226, 312, 313"]
theorem section_64 {α β γ l m n t x y z : ℝ} {s S V : ℝ → ℝ → ℝ → ℝ → ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ v, HasDerivAt f (f' v) v) (hl : α * l + β * m + γ * n = 1)
    (hst : DifferentiableAt ℝ (fun t ↦ s t x y z) t)
    (hsx : DifferentiableAt ℝ (fun x ↦ s t x y z * V t x y z) x)
    (hsy : DifferentiableAt ℝ (fun y ↦ s t x y z * V t x y z) y)
    (hsz : DifferentiableAt ℝ (fun z ↦ s t x y z * V t x y z) z)
    (hs : continuity α β γ s V t x y z = 0)
    (hSt : HasDerivAt (fun t ↦ S t x y z) (s t x y z * -V t x y z) t)
    (hSx : HasDerivAt (fun x ↦ S t x y z) (s t x y z * l) x)
    (hSy : HasDerivAt (fun y ↦ S t x y z) (s t x y z * m) y)
    (hSz : HasDerivAt (fun z ↦ S t x y z) (s t x y z * n) z) :
    continuity α β γ (fun t x y z ↦ s t x y z * f (S t x y z)) V t x y z = 0 := by
  have e {g h : ℝ → ℝ} {h' v : ℝ} (hg : DifferentiableAt ℝ g v) (hh : HasDerivAt h h' v) :
      deriv (fun v ↦ g v * f (h v)) v = deriv g v * f (h v) + g v * (f' (h v) * h') :=
    (hg.hasDerivAt.mul ((hf _).comp v hh)).deriv
  have c (t x y z : ℝ) : s t x y z * f (S t x y z) * V t x y z =
      s t x y z * V t x y z * f (S t x y z) := by ring
  rw [continuity] at hs ⊢
  simp only [c]
  rw [e hst hSt, e hsx hSx, e hsy hSy, e hsz hSz]
  linear_combination f (S t x y z) * hs +
    s t x y z ^ 2 * V t x y z * f' (S t x y z) * hl

/-- **§ 65** is false: with `y` and `z` constant `s(dx/α − V dt)` is the differential of `S`, but
the density `s f(S)`, for `f(S) = S`, does not satisfy the equation. -/
@[euler "E226, 313"]
theorem section_65 : ∃ α β γ : ℝ, α ^ 2 + β ^ 2 + γ ^ 2 = 1 ∧ α ≠ 0 ∧
    ∃ s S V : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ t x y z, HasDerivAt (fun x ↦ S t x y z) (s t x y z * (1 / α)) x ∧
        HasDerivAt (fun t ↦ S t x y z) (s t x y z * -V t x y z) t) ∧
      ∃ t x y z, continuity α β γ (fun t x y z ↦ s t x y z * S t x y z) V t x y z ≠ 0 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  refine ⟨1 / √2, 1 / √2, 0, by rw [div_pow, h2]; norm_num, by positivity, fun _ _ _ _ ↦ 1,
    fun t x y _ ↦ √2 * x - y * t, fun _ _ y _ ↦ y, fun t x y z ↦ ⟨?_, ?_⟩, 0, 1, 0, 0, ?_⟩
  · refine (((hasDerivAt_id x).const_mul √2).sub_const (y * t)).congr_deriv ?_
    simp
  · refine (((hasDerivAt_id t).const_mul y).const_sub (√2 * x)).congr_deriv ?_
    simp
  · have d : deriv (fun y : ℝ ↦ 1 * (√2 * 1 - y * 0) * y) 0 = √2 := by
      simp
    simp only [continuity, d]
    simp

end Euler.E226
