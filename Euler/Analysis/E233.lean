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
# Euler, E233: the best inclination of the sails of a windmill (§§ 56 and 64, pp. 202, 206 and 207)

Leonhard Euler, « Recherches plus exactes sur l'effet des moulins à vent », Mémoires de l'académie
des sciences de Berlin 12 (1758), pp. 165–234.

**What the pages state.** `ω` is the angle of the sails with the wind, `z tang ω` their velocity,
that of the wind being `1`, and `φ` measures the friction. The effect is as
`sin³ω (2z − (8/3)zz + z³ − φz)`, and the best velocity is `z = (8 − √(10 + 27φ))/9`. § 64: the
best angle satisfies `27φ/cos²ω = 44 − 54φ + 8√(10 + 27φ)`.

**What this file proves.** The value of `z` is right (`best_velocity`). In § 64 Euler takes
`2 − (8/3)z + zz − φ` for `2 − (8/3)z + zz`; the equation of the best angle is
`27φ/cos²ω = 44 + 27φ + 8√(10 + 27φ)` (`section_64`), and the printed one is never satisfied by it
(`section_64_printed`).

**Limits.** Euler's formula for the effect is taken as given. `section_64` is about the angles
where the derivative vanishes, as Euler has it. -/

namespace Euler.E233

open Real

/-- The best velocity, divided by `tang ω`. -/
@[euler "E233, 202"]
noncomputable def best (φ : ℝ) : ℝ := (8 - √(10 + 27 * φ)) / 9

/-- **p. 202**: `z = (8 − √(10 + 27φ))/9` gives the greatest effect, among all the `z` up to `1`. -/
@[euler "E233, 202"]
theorem best_velocity {φ z : ℝ} (hφ : 0 ≤ φ) (hz : z ≤ 1) :
    2 * z - 8 / 3 * z ^ 2 + z ^ 3 - φ * z ≤
      2 * best φ - 8 / 3 * best φ ^ 2 + best φ ^ 3 - φ * best φ := by
  have h2 : √(10 + 27 * φ) ^ 2 = 10 + 27 * φ := sq_sqrt (by positivity)
  have h1 : 1 ≤ √(10 + 27 * φ) := one_le_sqrt.2 (by linarith)
  rw [best]
  generalize √(10 + 27 * φ) = r at *
  have h3 : 0 ≤ (z - (8 - r) / 9) ^ 2 * ((8 + 2 * r) / 9 - z) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h4 : φ = (r ^ 2 - 10) / 27 := by linarith
  rw [h4]
  linear_combination h3

/-- **§ 64, put right**. `K` stands for `ncfh/m` and `F` for the friction, so that
`φ = F/(K sin²ω cos ω)`; `z` has the best value and is held constant, as Euler does. The derivative
of the effect vanishes at `ω` if and only if `27φ/cos²ω = 44 + 27φ + 8√(10 + 27φ)`. -/
@[euler "E233, 206, 207"]
theorem section_64 {K F φ ω : ℝ} (hK : 0 < K) (hs : 0 < sin ω) (hc : 0 < cos ω) (hφ : 0 ≤ φ)
    (hF : F = K * sin ω ^ 2 * cos ω * φ) (hz : best φ ≠ 0) :
    HasDerivAt (fun ω ↦ K * best φ * sin ω ^ 3 * (2 - 8 / 3 * best φ + best φ ^ 2) -
      F * best φ * tan ω) 0 ω ↔
        27 * φ / cos ω ^ 2 = 44 + 27 * φ + 8 * √(10 + 27 * φ) := by
  have h2 : √(10 + 27 * φ) ^ 2 = 10 + 27 * φ := sq_sqrt (by positivity)
  have hd := ((((hasDerivAt_sin ω).pow 3).const_mul (K * best φ)).mul_const
    (2 - 8 / 3 * best φ + best φ ^ 2)).sub ((hasDerivAt_tan hc.ne').const_mul (F * best φ))
  have e : 81 * (2 - 8 / 3 * best φ + best φ ^ 2) = 44 + 27 * φ + 8 * √(10 + 27 * φ) := by
    rw [best]
    linear_combination h2
  rw [← e]
  have key : K * best φ * (((3 : ℕ) : ℝ) * sin ω ^ (3 - 1) * cos ω) *
      (2 - 8 / 3 * best φ + best φ ^ 2) - F * best φ * (1 / cos ω ^ 2) =
        K * best φ * sin ω ^ 2 * cos ω / 27 *
          (81 * (2 - 8 / 3 * best φ + best φ ^ 2) - 27 * φ / cos ω ^ 2) := by
    rw [hF]
    norm_num
    ring
  have h0 : K * best φ * sin ω ^ 2 * cos ω / 27 ≠ 0 := by positivity
  constructor
  · intro h
    have h1 := h.unique hd
    rw [key, eq_comm, mul_eq_zero] at h1
    linarith [h1.resolve_left h0]
  · intro h
    refine hd.congr_deriv ?_
    rw [key, h, sub_self, mul_zero]

/-- **§ 64**: the printed equation is not that of the best angle. The two have no common solution.
-/
@[euler "E233, 207"]
theorem section_64_printed {φ ω : ℝ} (hφ : 0 ≤ φ)
    (h : 27 * φ / cos ω ^ 2 = 44 + 27 * φ + 8 * √(10 + 27 * φ)) :
    27 * φ / cos ω ^ 2 ≠ 44 - 54 * φ + 8 * √(10 + 27 * φ) := by
  intro h'
  have h0 : φ = 0 := by linarith
  rw [h0] at h
  norm_num at h
  linarith [sqrt_nonneg 10]

end Euler.E233
