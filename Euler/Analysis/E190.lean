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
# Euler, E190: a series for the quadrature of the circle (§ 13, p. 95)

Leonhard Euler, « Consideratio quarumdam serierum, quae singularibus proprietatibus sunt praeditae
», Novi Commentarii academiae scientiarum Petropolitanae 3 (1753), pp. 86–108.

**What the page states.** From `S = 8/9 · 24/25 · 48/49 ··· = π/4` comes
`π/4 + 1 = 1/9 + 8/(9·25) + 8·24/(9·25·49) + …`.

**What this file proves.** With `A`, `B`, `C`, … any numbers, `A + (1 − A)B + (1 − A)(1 − B)C + …`
is `1 − (1 − A)(1 − B)(1 − C)···` (`rule`). The product is `π/4` (`product`), and the series is
`1 − π/4` (`corrected`), so not `1 + π/4` (`printed_false`).
-/

open Finset Filter Topology

namespace Euler.E190

/-- The sum of `n` terms of `A + (1 − A)B + (1 − A)(1 − B)C + …`. -/
@[euler "E190, 95"]
theorem rule (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, a k * ∏ j ∈ range k, (1 - a j) = 1 - ∏ j ∈ range n, (1 - a j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, prod_range_succ]; ring

/-- The product, by that of Wallis. -/
theorem product_eq (n : ℕ) : ∏ j ∈ range n, (1 - 1 / (2 * (j : ℝ) + 3) ^ 2) =
    Real.Wallis.W n * ((2 * n + 2) / (2 * n + 1)) / 2 := by
  induction n with
  | zero => simp [Real.Wallis.W]
  | succ n ih =>
    rw [prod_range_succ, ih, Real.Wallis.W_succ]
    push_cast
    have h1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h4 : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- **p. 95, § 13**: `8/9 · 24/25 · 48/49 ··· = π/4`. -/
@[euler "E190, 95"]
theorem product :
    Tendsto (fun n ↦ ∏ j ∈ range n, (1 - 1 / (2 * (j : ℝ) + 3) ^ 2)) atTop (𝓝 (Real.pi / 4)) := by
  simp only [product_eq]
  have h : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 2) / (2 * n + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / (2 * (n : ℝ) + 1)) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
      exact tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    rw [add_zero] at h1
    refine h1.congr fun n ↦ ?_
    have : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have := (Real.tendsto_prod_pi_div_two.mul h).div_const 2
  rw [show Real.pi / 2 * 1 / 2 = Real.pi / 4 by ring] at this
  exact this

/-- **p. 95, § 13**, corrected: the sum is `1 − π/4`. -/
@[euler "E190, 95"]
theorem corrected : Tendsto (fun n ↦ ∑ k ∈ range n, 1 / (2 * (k : ℝ) + 3) ^ 2 *
    ∏ j ∈ range k, (1 - 1 / (2 * (j : ℝ) + 3) ^ 2)) atTop (𝓝 (1 - Real.pi / 4)) := by
  simp only [rule fun j ↦ 1 / (2 * (j : ℝ) + 3) ^ 2]
  exact tendsto_const_nhds.sub product

/-- **p. 95, § 13**: it is not `1 + π/4`. -/
@[euler "E190, 95"]
theorem printed_false : ¬ Tendsto (fun n ↦ ∑ k ∈ range n, 1 / (2 * (k : ℝ) + 3) ^ 2 *
    ∏ j ∈ range k, (1 - 1 / (2 * (j : ℝ) + 3) ^ 2)) atTop (𝓝 (Real.pi / 4 + 1)) := by
  intro h
  have := tendsto_nhds_unique h corrected
  linarith [Real.pi_pos]

end Euler.E190
