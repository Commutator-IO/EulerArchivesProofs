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
# Euler, E49: the nodes of the hanging cord, a quarter of their true height (§ 22, p. 44)

Leonhard Euler, « De oscillationibus fili flexilis quotcunque pondusculis onusti », Commentarii
academiae scientiarum Petropolitanae 8 (1736, publ. 1741), pp. 30–47.

**What the page states.** The curve `y = a cos √(2x/f)` cuts the vertical where the arc is `π/4`,
`3π/4`, `5π/4`, …, « horum enim arcuum cosinus sunt = 0 », hence at `x = fπ²/32`, `9fπ²/32`, …; it
is farthest from it, `y = ±a`, at `x = fπ²/8`, `fπ²/2`, `9fπ²/8`, ….

**What this file proves.** The curve does satisfy Euler's equation `ddy = −y dx²/(2fx) − dx dy/(2x)`
(`equation`). It meets the vertical exactly at `(2k+1)² fπ²/8` (`zero_iff`), four times the printed
heights, and at none of the printed ones (`printed_not_zero`); at the first `y = a/√2`
(`printed_first`). At `x = fπ²/8`, where `y = −a` is printed, `y = 0` (`printed_extremum`); the
extreme values are at `k² fπ²/2` (`right_extremum`).

**Limits.** `a ≠ 0`, `f > 0`, `x ≥ 0`. Every arc of the paragraph is half the true one. The points
of inflexion are given without numbers and are not concerned. -/

namespace Euler.E049

open Real

/-- The curve of § 22. -/
noncomputable def y (a f x : ℝ) : ℝ := a * cos (√(2 * x / f))

theorem hasDerivAt_arc {f x : ℝ} (hf : 0 < f) (hx : 0 < x) :
    HasDerivAt (fun x ↦ √(2 * x / f)) (1 / (f * √(2 * x / f))) x := by
  have h : 0 < 2 * x / f := by positivity
  refine ((((hasDerivAt_id' x).const_mul 2).div_const f).sqrt h.ne').congr_deriv ?_
  have := sqrt_pos.2 h
  field_simp

theorem hasDerivAt_y (a : ℝ) {f x : ℝ} (hf : 0 < f) (hx : 0 < x) :
    HasDerivAt (y a f) (-a * sin (√(2 * x / f)) / (f * √(2 * x / f))) x := by
  refine ((hasDerivAt_arc hf hx).cos.const_mul a).congr_deriv ?_
  ring

/-- Euler's equation, `ddy = −y dx²/(2fx) − dx dy/(2x)`. -/
@[euler "E49, 44"]
theorem equation (a : ℝ) {f x : ℝ} (hf : 0 < f) (hx : 0 < x) :
    HasDerivAt (deriv (y a f)) (-y a f x / (2 * f * x) - deriv (y a f) x / (2 * x)) x := by
  have h : 0 < 2 * x / f := by positivity
  have ht := sqrt_pos.2 h
  have hs : √(2 * x / f) ^ 2 = 2 * x / f := sq_sqrt h.le
  have e : deriv (y a f) =ᶠ[nhds x]
      fun x ↦ -a * sin (√(2 * x / f)) / (f * √(2 * x / f)) := by
    filter_upwards [lt_mem_nhds hx] with z hz using (hasDerivAt_y a hf hz).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have hd := hasDerivAt_arc hf hx
  refine ((hd.sin.const_mul (-a)).div (hd.const_mul f) (by positivity)).congr_deriv ?_
  rw [(hasDerivAt_y a hf hx).deriv, y]
  have hx' : x = f * √(2 * x / f) ^ 2 / 2 := by rw [hs]; field_simp
  generalize √(2 * x / f) = t at *
  subst hx'
  field_simp

/-- The curve meets the vertical exactly at the heights `(2k+1)² fπ²/8`. -/
@[euler "E49, 44"]
theorem zero_iff {a f x : ℝ} (ha : a ≠ 0) (hf : 0 < f) (hx : 0 ≤ x) :
    y a f x = 0 ↔ ∃ k : ℕ, x = (2 * k + 1) ^ 2 * (f * π ^ 2 / 8) := by
  have h : 0 ≤ 2 * x / f := by positivity
  rw [y, mul_eq_zero, or_iff_right ha, cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h0 := sqrt_nonneg (2 * x / f)
    have hk0 : 0 ≤ k := by
      by_contra hc
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [pi_pos]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    refine ⟨n, ?_⟩
    have := sq_sqrt h
    rw [hk] at this
    push_cast at this
    field_simp at this
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [show 2 * ((2 * (k : ℝ) + 1) ^ 2 * (f * π ^ 2 / 8)) / f = ((2 * k + 1) * π / 2) ^ 2 by
      field_simp; ring, sqrt_sq (by positivity)]
    push_cast
    ring

/-- At the first height printed, `fπ²/32`, the ordinate is `a/√2`. -/
@[euler "E49, 44"]
theorem printed_first (a : ℝ) {f : ℝ} (hf : 0 < f) : y a f (f * π ^ 2 / 32) = a * (√2 / 2) := by
  rw [y, show 2 * (f * π ^ 2 / 32) / f = (π / 4) ^ 2 by field_simp; ring,
    sqrt_sq (by positivity), cos_pi_div_four]

/-- At none of the heights printed, `(2k+1)² fπ²/32`, does the curve meet the vertical. -/
@[euler "E49, 44"]
theorem printed_not_zero {a f : ℝ} (ha : a ≠ 0) (hf : 0 < f) (k : ℕ) :
    y a f ((2 * k + 1) ^ 2 * (f * π ^ 2 / 32)) ≠ 0 := by
  rw [Ne, zero_iff ha hf (by positivity)]
  rintro ⟨n, h⟩
  have h2 : ((2 * k + 1 : ℕ) : ℝ) ^ 2 = ((4 * n + 2 : ℕ) : ℝ) ^ 2 := by
    have : 0 < f * π ^ 2 := by positivity
    push_cast
    have h3 : ((2 * (k : ℝ) + 1) ^ 2 - (4 * n + 2) ^ 2) * (f * π ^ 2) = 0 := by linarith
    linarith [(mul_eq_zero.1 h3).resolve_right this.ne']
  have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h2
  have : 2 * k + 1 = 4 * n + 2 := by exact_mod_cast this
  omega

/-- At `x = fπ²/8`, where the page puts the greatest distance, the curve meets the vertical. -/
@[euler "E49, 44"]
theorem printed_extremum (a : ℝ) {f : ℝ} (hf : 0 < f) : y a f (f * π ^ 2 / 8) = 0 := by
  rw [y, show 2 * (f * π ^ 2 / 8) / f = (π / 2) ^ 2 by field_simp; ring,
    sqrt_sq (by positivity), cos_pi_div_two, mul_zero]

/-- The greatest distances, `±a`, are at the heights `k² fπ²/2`. -/
@[euler "E49, 44"]
theorem right_extremum (a : ℝ) {f : ℝ} (hf : 0 < f) (k : ℕ) :
    y a f (k ^ 2 * (f * π ^ 2 / 2)) = (-1) ^ k * a := by
  rw [y, show 2 * ((k : ℝ) ^ 2 * (f * π ^ 2 / 2)) / f = (k * π) ^ 2 by field_simp,
    sqrt_sq (by positivity), cos_nat_mul_pi, mul_comm]

end Euler.E049
