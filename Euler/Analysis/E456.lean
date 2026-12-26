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
# Euler, E456: the pressure of a weight on a triangular rim (§§ 23–24, pp. 309–311)

Leonhard Euler, « De pressione ponderis in planum cui incumbit », Novi Commentarii academiae
scientiarum Petropolitanae 18 (1774), pp. 289–329.

**What the pages state.** The pressure at the point `(x, y)` of the rim is `α + βx + γy`. In the
equation of the moments along `AB` the side `BD` gives `γ` with `(1/3)(2AB·DG·BD + AG·DG·BD)`. With
it the two like sides of an equilateral triangle have unlike pressures when the weight is on the
axis of symmetry.

**What this file proves.** The factor of `AB·DG·BD` is `1/2` (`page_310`). With it, for the
equilateral triangle and a weight on the axis, `β = 0` (`symmetric`); with the printed one it is
not, unless `γ = 0` (`printed`).
-/

namespace Euler.E456

/-- **p. 310**: the moment of the pressure `γy` of the side `BD` along `AB`; the side goes from
`B = (b, 0)` to `D = (g, d)`, and `t` is the part of it that has been described. -/
@[euler "E456, 310"]
theorem page_310 (b d g γ l : ℝ) :
    ∫ t in (0 : ℝ)..1, γ * (t * d) * (b + t * (g - b)) * l =
      γ / 3 * (1 / 2 * b * d * l + g * d * l) := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t ↦ γ * d * l * (b * t ^ 2 / 2 + (g - b) * t ^ 3 / 3))
      (γ * (t * d) * (b + t * (g - b)) * l) t := fun t _ ↦ by
    refine (((((hasDerivAt_pow 2 t).const_mul b).div_const 2).add
      (((hasDerivAt_pow 3 t).const_mul (g - b)).div_const 3)).const_mul (γ * d * l)).congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- **pp. 309–310**: the equations I and III for the equilateral triangle of the side `a` and the
height `e`, `G` being the weight and `a/2` its distance from `A` along `AB`; `k` is the factor in
question. All the sides are divided out. -/
def Balanced (k a e G α β γ : ℝ) : Prop :=
  G = a * (3 * α + β * (a / 2 + a / 4 + 3 * a / 4) + γ * e) ∧
  G * (a / 2) = α / 2 * (a ^ 2 + a / 2 * a + a * a + a / 2 * a) +
    β / 3 * (a ^ 3 + a * (a / 2) ^ 2 + a ^ 2 * a + a * (a / 2) * a + (a / 2) ^ 2 * a) +
    γ / 3 * (a / 2 * a * e + k * a * e * a + a / 2 * e * a)

/-- **§ 24, p. 311**: with the factor `1/2` a weight on the axis gives pressures alike on both
sides. -/
@[euler "E456, 310, 311"]
theorem symmetric {a e G α β γ : ℝ} (ha : 0 < a) (h : Balanced (1 / 2) a e G α β γ) : β = 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  have : a ^ 3 * β = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

/-- **§ 24, p. 311**: with the printed factor `2` this would be so only for `γ = 0`. -/
@[euler "E456, 310, 311"]
theorem printed {a e G α β γ : ℝ} (ha : 0 < a) (he : 0 < e) (h : Balanced 2 a e G α β γ)
    (hβ : β = 0) : γ = 0 := by
  obtain ⟨h1, h2⟩ := h
  subst hβ
  rw [h1] at h2
  have : a ^ 2 * e * γ = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end Euler.E456
