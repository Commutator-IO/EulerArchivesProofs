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
# Euler, E163: the real factors of `α + βxⁿ + γx²ⁿ` (p. 133)

Leonhard Euler, « Methodus facilior atque expeditior integrandi formulas differentiales rationales
», Commentarii academiae scientiarum Petropolitanae 14 (1751), pp. 99–150.

**What the page states.** When `ββ < 4αγ` and `cos ω = β/2√(αγ)`, every factor is
`ⁿ√α² − 2x ⁿ√(αγ) cos (((2k − 1)π ± ω)/n) + xx ⁿ√γ²`, with `n` factors in all.

**What this file proves.** For `n = 1` there is one factor. With `α = 2`, `β = 0`, `γ = 1` it is
`4 + xx` by the rule, and not `2 + xx` (`printed_fails`). The roots needed are those of `α`, `√(αγ)`
and `γ`, which give the right factor for `n = 1` (`corrected`).

**Limits.** The corrected formula is proved for `n = 1` only.
-/

namespace Euler.E163

/-- **p. 133**: `n = 1`, `α = 2`, `β = 0`, `γ = 1`, `ω = π/2`. -/
@[euler "E163, 133"]
theorem printed_fails : Real.cos (Real.pi / 2) = 0 / (2 * √(2 * 1)) ∧
    ¬ ∀ x : ℝ, 2 ^ 2 - 2 * x * (2 * 1) * Real.cos (Real.pi - Real.pi / 2) + x ^ 2 * 1 ^ 2 =
      2 + 0 * x + 1 * x ^ 2 := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have := h 0
  norm_num at this

/-- **p. 133**, corrected, for `n = 1`. -/
@[euler "E163, 133"]
theorem corrected {α β γ ω : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hω : Real.cos ω = β / (2 * √(α * γ))) (x : ℝ) :
    α - 2 * x * √(α * γ) * Real.cos (Real.pi - ω) + x ^ 2 * γ = α + β * x + γ * x ^ 2 := by
  have h : √(α * γ) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hα hγ)).ne'
  rw [Real.cos_pi_sub, hω]
  field_simp
  ring

end Euler.E163
