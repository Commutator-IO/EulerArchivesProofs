/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import LeanPool.IsTranscendentalPi.Main
import Euler.Attr

@[expose] public section

/-!
# Euler, E102: the quadrature of the circle (§ 540, p. 320)

Leonhard Euler, *Introductio in analysin infinitorum*, tomus secundus, Lausanne 1748, chapter XXII.

**What the page states.** « Nulla vero etiamnum ratio patet, quæ hujusmodi Circuli quadraturam
impossibilem esse evincat »: no reason is known yet that would prove such a quadrature impossible.
It would be given by an arc commensurable with the circumference, or by a sine or tangent that can
be constructed from the radius.

**What this file proves.** The numbers that ruler and compass give from the unit are those obtained
from `1` by the four operations and square roots (`Constructible`). They are algebraic
(`Constructible.isAlgebraic`). Since `π` is transcendental, neither `π` nor the side `√π` of the
square equal to the circle of radius `1` is among them (`no_quadrature`).

**Limits.** That `π` is transcendental (Lindemann, 1882) is not in Mathlib; it is imported from
Lean Pool (`IsTranscendentalPiReal`, by Niven's proof). That the constructions of geometry give these numbers and no others is taken as the
definition.
-/

namespace Euler.E102

/-- The real numbers obtained from `1` by the four operations and square roots. -/
inductive Constructible : ℝ → Prop
  | one : Constructible 1
  | sub {x y : ℝ} : Constructible x → Constructible y → Constructible (x - y)
  | mul {x y : ℝ} : Constructible x → Constructible y → Constructible (x * y)
  | inv {x : ℝ} : Constructible x → Constructible x⁻¹
  | sqrt {x : ℝ} : 0 ≤ x → Constructible x → Constructible √x

/-- The constructible numbers are algebraic. -/
theorem Constructible.isAlgebraic {x : ℝ} (h : Constructible x) : IsAlgebraic ℚ x := by
  induction h with
  | one => exact isAlgebraic_one
  | sub _ _ hx hy => exact hx.sub hy
  | mul _ _ hx hy => exact hx.mul hy
  | inv _ hx => exact hx.inv
  | sqrt h0 _ hx => exact IsAlgebraic.of_pow two_pos (by rwa [Real.sq_sqrt h0])

/-- **§ 540**: the quadrature of the circle is impossible with ruler and compass. -/
@[euler "E102, 320"]
theorem no_quadrature : ¬ Constructible Real.pi ∧ ¬ Constructible √Real.pi := by
  have hpi := IsTranscendentalPiReal
  refine ⟨fun h ↦ hpi h.isAlgebraic, fun h ↦ hpi ?_⟩
  rw [← Real.sq_sqrt Real.pi_pos.le]
  exact h.isAlgebraic.pow 2

end Euler.E102
