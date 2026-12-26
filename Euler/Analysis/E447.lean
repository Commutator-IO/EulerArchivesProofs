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
# Euler, E447: a series said to give a right angle (p. 36)

Leonhard Euler, « Summatio progressionum sin φ^λ + sin 2φ^λ + … », Novi Commentarii academiae
scientiarum Petropolitanae 18 (1774), pp. 24–36.

**What the page states.** `π/2 = sin Φ/cos Φ + sin 2Φ/2cos²Φ + sin 3Φ/3cos³Φ + …`, for any angle
`Φ`.

**What this file proves.** For `Φ = 0` all the terms are `0` (`at_zero`). For `Φ = 60°` they do not
tend to `0`, and the series has no sum (`diverges`).
-/

open Real Filter Topology

namespace Euler.E447

/-- The terms of the series. -/
noncomputable def term (φ : ℝ) (n : ℕ) : ℝ := sin (n * φ) / (n * cos φ ^ n)

/-- **p. 36**: the angle zero. -/
@[euler "E447, 36"]
theorem at_zero : (∀ n, term 0 n = 0) ∧ (0 : ℝ) ≠ π / 2 :=
  ⟨fun n ↦ by simp [term], pi_div_two_pos.ne⟩

/-- **p. 36**: `Φ = 60°`. The sums of the terms tend to no limit. -/
@[euler "E447, 36"]
theorem diverges : ¬ ∃ s, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, term (π / 3) (n + 1)) atTop
    (𝓝 s) := by
  rintro ⟨s, hs⟩
  have h0 : Tendsto (fun N ↦ term (π / 3) (N + 1)) atTop (𝓝 0) := by
    have := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    rw [sub_self] at this
    refine this.congr fun N ↦ ?_
    simp [Finset.sum_range_succ]
  have h6 : Tendsto (fun k : ℕ ↦ 6 * k) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have h1 := h0.comp h6
  have h2 : ∀ k : ℕ, √3 / 2 ≤ term (π / 3) (6 * k + 1) := by
    intro k
    have e : ((6 * k + 1 : ℕ) : ℝ) * (π / 3) = π / 3 + k * (2 * π) := by push_cast; ring
    have hn : ((6 * k + 1 : ℕ) : ℝ) ≤ 2 ^ (6 * k + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 6 * k + 1)).le
    have hp : (0 : ℝ) < ((6 * k + 1 : ℕ) : ℝ) := by positivity
    unfold term
    rw [e, sin_add_nat_mul_two_pi, sin_pi_div_three, cos_pi_div_three, le_div_iff₀ (by positivity)]
    have : ((6 * k + 1 : ℕ) : ℝ) * (1 / 2) ^ (6 * k + 1) ≤ 1 := by
      rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      exact hn
    nlinarith [sqrt_nonneg 3]
  have h3 := ge_of_tendsto' h1 h2
  have : 0 < √3 := sqrt_pos.2 (by norm_num)
  linarith

end Euler.E447
