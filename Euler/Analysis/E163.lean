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


**Two more slips.** In the example of pp. 115–116 the second derivative of `M/S` at `x = 1/2` is
taken as `−3200`; it is `−4352`, and the logarithm of `2x − 1` in the integral has the coefficient
`272` and not `200` (`page_116`, `parts`). In § 44 (p. 143) an exponent is printed `(m + 2)/n` for
`(m + 1)/n` (`page_143`).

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

/-- **p. 116**: the expansion of `M/S` about `x = 1/2`, with `u = 2x − 1`. What is left of
`1 − x = S·(−32 − 96u − 544uu)` is divisible by `u³`. -/
@[euler "E163, 116"]
theorem page_116 (x : ℝ) : 1 - x =
    x ^ 4 * (3 * x - 2) ^ 2 * (4 * x - 3) *
      (-32 - 96 * (2 * x - 1) - 544 * (2 * x - 1) ^ 2) +
    (2 * x - 1) ^ 3 *
      (9792 * x ^ 6 - 14640 * x ^ 5 + 5600 * x ^ 4 - 56 * x ^ 3 - 18 * x ^ 2 - 5 * x - 1) := by
  ring

/-- **p. 116**: the fraction in its parts. The coefficient of `1/(2x − 1)` is `−544`. -/
@[euler "E163, 116"]
theorem parts {x : ℝ} (h0 : x ≠ 0) (h1 : 2 * x - 1 ≠ 0) (h2 : 3 * x - 2 ≠ 0)
    (h3 : 4 * x - 3 ≠ 0) :
    (1 - x) / (x ^ 4 * (2 * x - 1) ^ 3 * (3 * x - 2) ^ 2 * (4 * x - 3)) =
      1 / (12 * x ^ 4) + 7 / (9 * x ^ 3) + 1879 / (432 * x ^ 2) + 24499 / (1296 * x) -
      32 / (2 * x - 1) ^ 3 - 96 / (2 * x - 1) ^ 2 - 544 / (2 * x - 1) -
      2187 / (16 * (3 * x - 2) ^ 2) + 10935 / (16 * (3 * x - 2)) + 8192 / (81 * (4 * x - 3)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * x - 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 3 * x - 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 4 * x - 3 := ⟨_, rfl⟩
  rw [← hu] at h1 ⊢
  rw [← hv] at h2 ⊢
  rw [← hw] at h3 ⊢
  field_simp
  rw [hu, hv, hw]
  ring

open Real in
/-- **§ 44, p. 143**: with `f = (α/β)^(1/n)` the value of `f^(m+1)/(nα)` has the exponent
`(m + 1)/n`, not `(m + 2)/n`. -/
@[euler "E163, 143"]
theorem page_143 {α β m n : ℝ} (ha : 0 < α) (hb : 0 < β) :
    ((α / β) ^ (1 / n)) ^ (m + 1) / (n * α) =
      α ^ ((m + 1) / n - 1) * β ^ (-((m + 1) / n)) / n := by
  rw [← rpow_mul (by positivity), one_div_mul_eq_div, div_rpow ha.le hb.le, rpow_sub_one ha.ne',
    rpow_neg hb.le]
  field_simp

end Euler.E163
