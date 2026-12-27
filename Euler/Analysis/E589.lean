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
# Euler, E589: a sum of sines stated for every angle (§ 29, pp. 71–72)

Leonhard Euler, « Investigatio valoris integralis ∫xᵐ⁻¹dx/(1 − 2xᵏ cos θ + x²ᵏ) a termino x = 0
usque ad x = ∞ extensi », Opuscula analytica 2 (1785), pp. 55–75.

**What the pages state.** « Si η denotet angulum quemcunque », the two series
`sin η/m − sin 2η/(m+k) + sin 3η/(m+2k) − …` and `sin η/(2k−m) − sin 2η/(3k−m) + …` have together
the sum `π sin((1−m/k)η)/(k sin(mπ/k))`.

**What this file proves.** Not for every angle. For `η = π` all the terms are `0`, and the formula
gives `π/k` (`at_pi`). For `m = 1`, `k = 2` it cannot be true for both of the angles `−π/2` and
`3π/2`, for which the series are the same (`two_angles`).

**Limits.** That the sum is right for `−π < η < π` is proved in `Euler.Analysis.E589Sum`.
-/

namespace Euler.E589

open Real Filter Topology

/-- The sum of the first `N` terms of both series. -/
noncomputable def partialSum (m k η : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (-1) ^ i * sin ((i + 1) * η) *
    (1 / (m + i * k) + 1 / ((i + 2) * k - m))

/-- The value of p. 72. -/
noncomputable def value (m k η : ℝ) : ℝ := π * sin ((1 - m / k) * η) / (k * sin (m * π / k))

/-- For `η = π` the sum is `0` and the formula gives `π/k`. -/
@[euler "E589, 71"]
theorem at_pi (m k : ℝ) (hk : 0 < k) (h : sin (m * π / k) ≠ 0) :
    Tendsto (partialSum m k π) atTop (𝓝 0) ∧ value m k π = π / k ∧
      ¬ Tendsto (partialSum m k π) atTop (𝓝 (value m k π)) := by
  have h0 : Tendsto (partialSum m k π) atTop (𝓝 0) := by
    have : partialSum m k π = fun _ ↦ 0 := by
      funext N
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : sin (((i : ℝ) + 1) * π) = 0 := by exact_mod_cast sin_nat_mul_pi (i + 1)
      rw [this]
      ring
    rw [this]
    exact tendsto_const_nhds
  have h1 : value m k π = π / k := by
    rw [value, show (1 - m / k) * π = π - m * π / k by ring, sin_pi_sub,
      mul_div_mul_right _ _ h]
  refine ⟨h0, h1, fun h2 ↦ ?_⟩
  have := tendsto_nhds_unique h0 h2
  rw [h1] at this
  have : 0 < π / k := by positivity
  linarith

/-- For `m = 1`, `k = 2` the formula fails for one at least of the angles `−π/2` and `3π/2`. -/
@[euler "E589, 71"]
theorem two_angles : ¬ (Tendsto (partialSum 1 2 (-(π / 2))) atTop (𝓝 (value 1 2 (-(π / 2)))) ∧
    Tendsto (partialSum 1 2 (3 * π / 2)) atTop (𝓝 (value 1 2 (3 * π / 2)))) := by
  rintro ⟨h1, h2⟩
  have e : partialSum 1 2 (3 * π / 2) = partialSum 1 2 (-(π / 2)) := by
    funext N
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [← sin_add_nat_mul_two_pi (((i : ℝ) + 1) * -(π / 2)) (i + 1)]
    congr 1
    push_cast
    ring
  rw [e] at h2
  have h := tendsto_nhds_unique h1 h2
  rw [value, value, show (1 - 1 / 2) * -(π / 2) = -(π / 4) by ring,
    show (1 - 1 / 2) * (3 * π / 2) = π - π / 4 by ring, sin_neg, sin_pi_sub,
    show 1 * π / 2 = π / 2 by ring, sin_pi_div_two, sin_pi_div_four] at h
  have h2 : 0 < √2 := by positivity
  nlinarith [mul_pos pi_pos h2]

end Euler.E589
