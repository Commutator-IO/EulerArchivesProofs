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
# Euler, E623: a curve on the spheroid (§§ 18–20, pp. 65–66)

Leonhard Euler, « De lineis rectificabilibus in superficie sphaeroidica quacunque geometrice
ducendis », Nova Acta academiae scientiarum imperialis Petropolitanae 3 (1788), pp. 57–68.

**What the pages state.** For `λ < 1` and `n = √(1 − λλ + λλcc)/(λc)` the curve on the spheroid
whose projection on the equator is `x = −cos Φ cos λΦ − λ sin Φ sin λΦ`,
`y = sin Φ cos λΦ − λ cos Φ sin λΦ` can be rectified, and its arc is `∫ v dΦ + dv/dΦ` with
`v = cos λΦ`.

**What this file proves.** This is the arc of the projection. The element of the curve itself is
greater in the ratio `n/√(nn − 1)` (`page_66`). As this ratio is constant the curve can be rectified
all the same.
-/

open Real

namespace Euler.E623

/-- The three coordinates; the spheroid is `xx + yy + zz/cc = 1`. -/
noncomputable def x (l Φ : ℝ) : ℝ := -(cos Φ * cos (l * Φ)) - l * (sin Φ * sin (l * Φ))

/-- The second coordinate. -/
noncomputable def y (l Φ : ℝ) : ℝ := sin Φ * cos (l * Φ) - l * (cos Φ * sin (l * Φ))

/-- The height above the equator. -/
noncomputable def z (c l Φ : ℝ) : ℝ := c * √(1 - l ^ 2) * sin (l * Φ)

/-- The curve is on the spheroid. -/
@[euler "E623, 66"]
theorem on_spheroid {c l : ℝ} (hc : c ≠ 0) (h1 : l ^ 2 ≤ 1) (Φ : ℝ) :
    x l Φ ^ 2 + y l Φ ^ 2 + z c l Φ ^ 2 / c ^ 2 = 1 := by
  have h := sq_sqrt (show 0 ≤ 1 - l ^ 2 by linarith)
  have e : z c l Φ ^ 2 / c ^ 2 = (1 - l ^ 2) * sin (l * Φ) ^ 2 := by
    rw [← h]; unfold z; field_simp
  rw [e]
  unfold x y
  have a := sin_sq_add_cos_sq Φ
  have b := sin_sq_add_cos_sq (l * Φ)
  linear_combination (cos (l * Φ) ^ 2 + l ^ 2 * sin (l * Φ) ^ 2) * a + b

/-- **§ 20, p. 66**: the elements of the coordinates, and the two elements of arc. -/
@[euler "E623, 65, 66"]
theorem page_66 {c l n : ℝ} (hc : 0 < c) (h0 : 0 < l) (h1 : l < 1)
    (hn : n = √(1 - l ^ 2 + l ^ 2 * c ^ 2) / (l * c)) (Φ : ℝ) :
    HasDerivAt (x l) ((1 - l ^ 2) * cos (l * Φ) * sin Φ) Φ ∧
    HasDerivAt (y l) ((1 - l ^ 2) * cos (l * Φ) * cos Φ) Φ ∧
    HasDerivAt (z c l) (c * √(1 - l ^ 2) * (l * cos (l * Φ))) Φ ∧
    ((1 - l ^ 2) * cos (l * Φ) * sin Φ) ^ 2 + ((1 - l ^ 2) * cos (l * Φ) * cos Φ) ^ 2 =
      ((1 - l ^ 2) * cos (l * Φ)) ^ 2 ∧
    ((1 - l ^ 2) * cos (l * Φ) * sin Φ) ^ 2 + ((1 - l ^ 2) * cos (l * Φ) * cos Φ) ^ 2 +
      (c * √(1 - l ^ 2) * (l * cos (l * Φ))) ^ 2 =
      n ^ 2 / (n ^ 2 - 1) * ((1 - l ^ 2) * cos (l * Φ)) ^ 2 := by
  have lin : HasDerivAt (fun Φ : ℝ ↦ l * Φ) l Φ := by simpa using (hasDerivAt_id Φ).const_mul l
  have hl : 0 < 1 - l ^ 2 := by nlinarith
  have a := sin_sq_add_cos_sq Φ
  have s := sq_sqrt hl.le
  have hn2 : n ^ 2 = (1 - l ^ 2 + l ^ 2 * c ^ 2) / (l * c) ^ 2 := by
    rw [hn, div_pow, sq_sqrt (by positivity)]
  have hn3 : n ^ 2 - 1 = (1 - l ^ 2) / (l * c) ^ 2 := by rw [hn2]; field_simp; ring
  have hp : ((1 - l ^ 2) * cos (l * Φ) * sin Φ) ^ 2 + ((1 - l ^ 2) * cos (l * Φ) * cos Φ) ^ 2 =
      ((1 - l ^ 2) * cos (l * Φ)) ^ 2 := by
    linear_combination ((1 - l ^ 2) * cos (l * Φ)) ^ 2 * a
  refine ⟨?_, ?_, ?_, hp, ?_⟩
  · exact ((((hasDerivAt_cos Φ).mul lin.cos).neg).sub
      (((hasDerivAt_sin Φ).mul lin.sin).const_mul l)).congr_deriv (by ring)
  · exact (((hasDerivAt_sin Φ).mul lin.cos).sub
      (((hasDerivAt_cos Φ).mul lin.sin).const_mul l)).congr_deriv (by ring)
  · exact (lin.sin.const_mul _).congr_deriv (by ring)
  · rw [hp, hn3, hn2, div_div_div_cancel_right₀ (by positivity), mul_pow, mul_pow, mul_pow c, s]
    field_simp

end Euler.E623
