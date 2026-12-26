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
# Euler, E232: an integral of a cosine (§ 6, p. 169)

Leonhard Euler, « De motu corporum coelestium a viribus quibuscunque perturbato », Novi Commentarii
academiae scientiarum Petropolitanae 4 (1758), pp. 161–196.

**What the page states.** In the series for the anomaly the term `(3/8)k⁵ cos 5s` gives after the
integration `(1/16)k⁵ sin 5s`.

**What this file proves.** It gives `(3/40)k⁵ sin 5s`, and the printed one is no integral of it
(`page_169`).
-/

open Real

namespace Euler.E232

/-- **§ 6, p. 169**. -/
@[euler "E232, 169"]
theorem page_169 (k : ℝ) :
    (∀ s, HasDerivAt (fun s ↦ 3 / 40 * k ^ 5 * sin (5 * s)) (3 / 8 * k ^ 5 * cos (5 * s)) s) ∧
    (k ≠ 0 →
      ¬ HasDerivAt (fun s ↦ 1 / 16 * k ^ 5 * sin (5 * s)) (3 / 8 * k ^ 5 * cos (5 * 0)) 0) := by
  have h : ∀ c s : ℝ, HasDerivAt (fun s ↦ c * sin (5 * s)) (c * (cos (5 * s) * 5)) s := fun c s ↦ by
    have : HasDerivAt (fun s : ℝ ↦ 5 * s) 5 s := by simpa using (hasDerivAt_id s).const_mul (5 : ℝ)
    exact this.sin.const_mul c
  refine ⟨fun s ↦ (h _ s).congr_deriv (by ring), fun hk h1 ↦ ?_⟩
  have := h1.unique (h _ 0)
  rw [mul_zero, cos_zero] at this
  have h5 : k ^ 5 ≠ 0 := pow_ne_zero 5 hk
  apply h5
  linarith

end Euler.E232
