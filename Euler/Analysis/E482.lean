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
# Euler, E482: a rope that slides over a cylinder (§ 17, p. 337)

Leonhard Euler, « De pressione funium tensorum in corpora subiecta eorumque motu a frictione
impedito », Novi Commentarii academiae scientiarum Petropolitanae 20 (1776), pp. 304–342.

**What the page states.** For a rope in motion, with the tension `T`, the pressure `Π` on the length
`1` and the radius of curvature `r`, `T = Πr`.

**What this file proves.** The rope moves along the curve with the speed `v`, and each of its points
has the acceleration `v²/r` towards the centre. The law of motion gives `Π = (T − μv²)/r`, where `μ`
is the mass of the length `1` (`page_337`). So `T = Πr` only when the rope is at rest (`at_rest`).
-/

namespace Euler.E482

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open scoped InnerProductSpace

/-- **§ 17, p. 337**: `τ` is the tangent and `n` the normal, with `dτ/ds = n/r`. The forces on an
element are the change of the tension `d(Tτ)`, the pressure `−Πn` of the cylinder and a friction `F`
along the curve. The acceleration is `v̇ τ + v²/r n`. -/
@[euler "E482, 337"]
theorem page_337 {T : ℝ → ℝ} {τ : ℝ → V} {n : V} {s T' r μ v v' P F : ℝ}
    (hT : HasDerivAt T T' s) (hτ : HasDerivAt τ ((1 / r) • n) s) (hn : ⟪n, n⟫_ℝ = 1)
    (hp : ⟪n, τ s⟫_ℝ = 0)
    (h : deriv (fun s ↦ T s • τ s) s - P • n + F • τ s = μ • (v' • τ s + (v ^ 2 / r) • n)) :
    P = (T s - μ * v ^ 2) / r := by
  rw [(hT.fun_smul hτ).deriv] at h
  have h1 := congrArg (fun w ↦ ⟪n, w⟫_ℝ) h
  simp only [inner_add_right, inner_sub_right, inner_smul_right, hn, hp, mul_zero, add_zero,
    zero_add, mul_one] at h1
  rw [sub_div]
  have e1 : T s / r = T s * (1 / r) := by ring
  have e2 : μ * v ^ 2 / r = μ * (v ^ 2 / r) := by ring
  rw [e1, e2]
  linarith

/-- **§ 17, p. 337**: when `T = Πr` is right. -/
@[euler "E482, 337"]
theorem at_rest {T P r μ v : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0) (h : P = (T - μ * v ^ 2) / r) :
    T = P * r ↔ v = 0 := by
  rw [h, div_mul_cancel₀ _ hr]
  constructor
  · intro h1
    have : μ * v ^ 2 = 0 := by linarith
    simpa [hμ] using this
  · rintro rfl
    ring

end Euler.E482
