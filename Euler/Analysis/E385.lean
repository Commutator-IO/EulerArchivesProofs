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
# Euler, E385: two forms in three variables (§ 493, p. 444)

Leonhard Euler, « Institutionum calculi integralis volumen tertium », St. Petersburg 1770.

**What the page states.** For a function of two linear forms `t`, `u` in `x`, `y`, `z` it is enough
to take `t = αx + βz` and `u = γy + δz`: a combination of any two is free of `y`, another free of
`x`.

**What this file proves.** One case escapes, `t = x + y` and `u = z`: when `αx + βz` and `γy + δz`
are functions of `x + y` and `z`, they are both functions of `z` alone, and `x + y` is not a
function of them (`page_444`).
-/

namespace Euler.E385

/-- **p. 444, § 493**: the case `t = x + y`, `u = z`. -/
@[euler "E385, 444"]
theorem page_444 : ¬ ∃ (α β γ δ : ℝ) (F G H : ℝ → ℝ → ℝ),
    (∀ x y z, α * x + β * z = F (x + y) z) ∧ (∀ x y z, γ * y + δ * z = G (x + y) z) ∧
      ∀ x y z, x + y = H (α * x + β * z) (γ * y + δ * z) := by
  rintro ⟨α, β, γ, δ, F, G, H, hF, hG, hH⟩
  have a1 := hF 1 0 0
  have a2 := hF 0 1 0
  have b1 := hG 1 0 0
  have b2 := hG 0 1 0
  norm_num at a1 a2 b1 b2
  have hα : α = 0 := by rw [a1, ← a2]
  have hγ : γ = 0 := by rw [b2, ← b1]
  have h1 := hH 1 0 0
  have h0 := hH 0 0 0
  rw [hα, hγ] at h1 h0
  norm_num at h1 h0
  linarith

end Euler.E385
