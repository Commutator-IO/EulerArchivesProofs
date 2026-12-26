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
# Euler, E592: a slip in the series for φ^γ/sin φ (§§ 13–15)

Leonhard Euler, « De resolutione fractionum transcendentium in infinitas fractiones simplices »,
Opuscula analytica 2 (1785), pp. 102–137.

**What the pages state.** For an odd number `γ` (§ 14, p. 113)
`λ^γ π/(2 sin λπ) = 1/(1 − λλ) − 2^γ/(4 − λλ) + 3^γ/(9 − λλ) − ⋯`, obtained by joining the terms of
`1/(nπ − φ)` and `1/(nπ + φ)` two by two.

**What this file proves.** The numerators should be `n^(γ+1)`, as the joining of two terms shows
(`two_terms`). For `γ = 1`, `λ = 1/2` the printed series converges, but to `1`, while the left side
is `π/4` (`printed`). The series with `n^(γ+1)` does not converge; with the sum `1/2` that Euler
gives to `1 − 1 + 1 − ⋯` in § 13, it has the value `π/4` (`right`).

**Limits.** The value of the corrected series is proved only for `γ = 1`, `λ = 1/2`.
-/

namespace Euler.E592

open Filter Topology Real Finset

/-- **§ 14**: two terms joined, the numerator being `n^γ`: it becomes `n^(γ+1)`. -/
@[euler "E592, 113"]
theorem two_terms {n φ : ℝ} (γ : ℕ) (h1 : n * π - φ ≠ 0) (h2 : n * π + φ ≠ 0) :
    n ^ γ / (n * π - φ) + n ^ γ / (n * π + φ) =
      2 * π * (n ^ (γ + 1) / (n ^ 2 * π ^ 2 - φ ^ 2)) := by
  have h3 : n ^ 2 * π ^ 2 - φ ^ 2 ≠ 0 := by
    rw [show n ^ 2 * π ^ 2 - φ ^ 2 = (n * π - φ) * (n * π + φ) by ring]
    exact mul_ne_zero h1 h2
  field_simp
  ring

/-- The left side of the formula of § 14 for `γ = 1`, `λ = 1/2`. -/
theorem left_side : (1 / 2 : ℝ) ^ 1 * π / (2 * sin (1 / 2 * π)) = π / 4 := by
  rw [show 1 / 2 * π = π / 2 by ring, sin_pi_div_two]
  ring

theorem tendsto_small : Tendsto (fun N : ℕ ↦ (-1 : ℝ) ^ N / (2 * N + 1)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) (fun N ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h : (0 : ℝ) < 2 * N + 1 := by positivity
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg h.le]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [N.cast_nonneg (α := ℝ)])

/-- **§ 14** does not hold for `γ = 1`, `λ = 1/2`: the series has the sum `1`, not `π/4`. -/
@[euler "E592, 113"]
theorem printed : Tendsto (fun N ↦ ∑ i ∈ range N,
    (-1 : ℝ) ^ i * (((i : ℝ) + 1) ^ 1 / (((i : ℝ) + 1) ^ 2 - (1 / 2) ^ 2))) atTop (𝓝 1) ∧
      (1 / 2 : ℝ) ^ 1 * π / (2 * sin (1 / 2 * π)) ≠ 1 := by
  constructor
  · have key (N : ℕ) : ∑ i ∈ range N,
        (-1 : ℝ) ^ i * (((i : ℝ) + 1) ^ 1 / (((i : ℝ) + 1) ^ 2 - (1 / 2) ^ 2)) =
          1 - (-1 : ℝ) ^ N / (2 * N + 1) := by
      induction N with
      | zero => norm_num
      | succ N ih =>
        have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (2 * ((N : ℝ) + 1) + 1) ≠ 0 := by positivity
        have h3 : ((N : ℝ) + 1) ^ 2 - (1 / 2) ^ 2 = (2 * N + 1) * (2 * (N + 1) + 1) / 4 := by ring
        rw [sum_range_succ, ih, h3, pow_succ]
        push_cast
        field_simp
        ring
    simp_rw [key]
    simpa using tendsto_small.const_sub 1
  · rw [left_side]
    linarith [pi_lt_four]

/-- **§ 14, put right**, for `γ = 1`, `λ = 1/2`: with the numerators `n²`, each term diminished by
`1`, the series has the sum `π/4 − 1/2`, the `1/2` being Euler's sum of `1 − 1 + 1 − ⋯`. -/
@[euler "E592, 112, 113"]
theorem right : Tendsto (fun N ↦ ∑ i ∈ range N,
    (-1 : ℝ) ^ i * (((i : ℝ) + 1) ^ (1 + 1) / (((i : ℝ) + 1) ^ 2 - (1 / 2) ^ 2) - 1)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ 1 * π / (2 * sin (1 / 2 * π)) - 1 / 2)) := by
  rw [left_side]
  have key (N : ℕ) : ∑ i ∈ range N,
      (-1 : ℝ) ^ i * (((i : ℝ) + 1) ^ (1 + 1) / (((i : ℝ) + 1) ^ 2 - (1 / 2) ^ 2) - 1) =
        ∑ i ∈ range N, (-1 : ℝ) ^ i / (2 * i + 1) + ((-1 : ℝ) ^ N / (2 * N + 1) - 1) / 2 := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * ((N : ℝ) + 1) + 1) ≠ 0 := by positivity
      have h3 : ((N : ℝ) + 1) ^ 2 - (1 / 2) ^ 2 = (2 * N + 1) * (2 * (N + 1) + 1) / 4 := by ring
      rw [sum_range_succ, ih, h3, sum_range_succ, pow_succ (-1 : ℝ)]
      push_cast
      field_simp
      ring
  simp_rw [key]
  convert tendsto_sum_pi_div_four.add ((tendsto_small.sub_const 1).div_const 2) using 2
  ring

end Euler.E592
