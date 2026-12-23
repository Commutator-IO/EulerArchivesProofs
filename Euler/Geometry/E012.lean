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
# Euler, E12: the evolute of an algebraic tautochrone (§§ 24–29, pp. 63–66)

Leonhard Euler, « De innumerabilibus curuis tautochronis in vacuo », Commentarii academiae
scientiarum Petropolitanae 4 (1729, printed 1735), pp. 49–67.

**What the pages state.** § 24 finds an algebraic tautochrone and its equation of the fourth order.
Counted from its cusp, the curve is `t = (2ap - pp)/16a`, `z = p√p/6√a` (§ 27); its radius of
curvature is `(a + p)²√(ap)/8aa` (§ 28), and its evolute is `x = (2ap + 5pp)/16a`,
`y = (3aa - 3pp + 4ap)√(ap)/24aa` (§ 29). Eliminating `p`, Euler finds
`576ayy - 37632/125 axx - 32160/625 a²x + 529/3125 a³
  = (2304/125 xx + 8608/625 ax + 529/3125 a²) √(a² + 80ax)`.

**What this file proves.** The equation of § 24 (`quartic`), the radius of curvature (`radius_eq`)
and the coordinates of the evolute (`centre_eq`) are right. The last equation is wrong: the term
`- 37632/125 axx` must be `+ 8448/25 axx`. With this term it holds at every point of the evolute
(`evolute_equation`); as printed it holds at none but the cusp (`printed_iff`).

**Conventions.** The centre and the radius of curvature are those of the usual formulas, with the
first two derivatives (`centre`, `radius`). Euler measures `x` upwards from the cusp and `t`
downwards, so that the centre of curvature is the point `(-x, y)`.

**Limits.** That the curve is a tautochrone is not proved here. Whether the wrong term is Euler's or
the printer's cannot be told from the page.
-/

open Real

namespace Euler.E012

/-- **§ 24**: the curve `x = vv/a`, `6y√a + a√a = (a + 4v)√(a + 4v)` satisfies the equation of the
fourth order. -/
@[euler "E12, 63"]
theorem quartic {a v x y : ℝ} (ha : 0 < a) (hv : 0 ≤ a + 4 * v) (hx : x = v ^ 2 / a)
    (hy : 6 * y * √a + a * √a = (a + 4 * v) * √(a + 4 * v)) :
    81 * y ^ 4 + 54 * a * y ^ 3 - 216 * a * x * y ^ 2 - 256 * a * x ^ 3 + 9 * a ^ 2 * y ^ 2 -
      72 * a ^ 2 * x * y + 48 * a ^ 2 * x ^ 2 - 9 * a ^ 3 * x = 0 := by
  have h1 : a * (6 * y + a) ^ 2 = (a + 4 * v) ^ 3 := by
    have h2 := congrArg (· ^ 2) hy
    simp only [mul_pow, sq_sqrt hv] at h2
    rw [show 6 * y * √a + a * √a = (6 * y + a) * √a by ring, mul_pow, sq_sqrt ha.le] at h2
    linear_combination h2
  -- the equation before the last root is removed
  have h3 : 9 * a * y ^ 2 + 3 * a ^ 2 * y - 12 * v ^ 2 * a = (3 * a ^ 2 + 16 * v ^ 2) * v := by
    linear_combination h1 / 4
  have h4 : (9 * a * y ^ 2 + 3 * a ^ 2 * y - 12 * v ^ 2 * a) ^ 2 =
      ((3 * a ^ 2 + 16 * v ^ 2) * v) ^ 2 := by rw [h3]
  rw [hx]
  field_simp
  linear_combination h4

/-- The abscissa `t` of the tautochrone, from the cusp (**§ 27**). -/
noncomputable def t (a p : ℝ) : ℝ := (2 * a * p - p ^ 2) / (16 * a)

/-- The ordinate `z` of the tautochrone (**§ 27**). -/
noncomputable def z (a p : ℝ) : ℝ := p * √p / (6 * √a)

/-- The centre of curvature of the curve `(t, z)`. -/
noncomputable def centre (t z : ℝ → ℝ) (p : ℝ) : ℝ × ℝ :=
  (t p - deriv z p * ((deriv t p ^ 2 + deriv z p ^ 2) /
      (deriv t p * deriv (deriv z) p - deriv z p * deriv (deriv t) p)),
    z p + deriv t p * ((deriv t p ^ 2 + deriv z p ^ 2) /
      (deriv t p * deriv (deriv z) p - deriv z p * deriv (deriv t) p)))

/-- The radius of curvature of the curve `(t, z)`. -/
noncomputable def radius (t z : ℝ → ℝ) (p : ℝ) : ℝ :=
  √(deriv t p ^ 2 + deriv z p ^ 2) ^ 3 /
    |deriv t p * deriv (deriv z) p - deriv z p * deriv (deriv t) p|

theorem hasDerivAt_t (a p : ℝ) : HasDerivAt (t a) ((2 * a - 2 * p) / (16 * a)) p := by
  have := (((hasDerivAt_id p).const_mul (2 * a)).sub ((hasDerivAt_id p).pow 2)).div_const (16 * a)
  refine this.congr_deriv ?_
  simp

theorem hasDerivAt_z {a p : ℝ} (hp : 0 < p) : HasDerivAt (z a) (√p / (4 * √a)) p := by
  have := ((hasDerivAt_id p).mul (hasDerivAt_sqrt hp.ne')).div_const (6 * √a)
  refine this.congr_deriv ?_
  have h1 : √p ≠ 0 := (sqrt_pos.2 hp).ne'
  have h2 := sq_sqrt hp.le
  have h3 : p * (1 / (2 * √p)) = √p / 2 := by
    field_simp
    linarith
  simp only [id]
  rw [h3]
  ring

theorem deriv_t (a : ℝ) : deriv (t a) = fun p ↦ (2 * a - 2 * p) / (16 * a) :=
  funext fun p ↦ (hasDerivAt_t a p).deriv

theorem deriv_deriv_t (a p : ℝ) : deriv (deriv (t a)) p = -2 / (16 * a) := by
  rw [deriv_t]
  have := (((hasDerivAt_id p).const_mul 2).const_sub (2 * a)).div_const (16 * a)
  refine (this.congr_deriv ?_).deriv
  simp

theorem deriv_deriv_z {a p : ℝ} (hp : 0 < p) :
    deriv (deriv (z a)) p = 1 / (2 * √p) / (4 * √a) := by
  have h1 : deriv (z a) =ᶠ[nhds p] fun p ↦ √p / (4 * √a) := by
    filter_upwards [Ioi_mem_nhds hp] with q hq using (hasDerivAt_z hq).deriv
  rw [h1.deriv_eq]
  exact ((hasDerivAt_sqrt hp.ne').div_const _).deriv

/-- The square of the element of the arc: `(a + p)/8a` (**§ 27**). -/
@[euler "E12, 65"]
theorem speed_sq {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    deriv (t a) p ^ 2 + deriv (z a) p ^ 2 = ((a + p) / (8 * a)) ^ 2 := by
  rw [deriv_t, (hasDerivAt_z hp).deriv, div_pow √p, mul_pow, sq_sqrt hp.le, sq_sqrt ha.le]
  field_simp
  ring

theorem denominator_eq {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    deriv (t a) p * deriv (deriv (z a)) p - deriv (z a) p * deriv (deriv (t a)) p =
      (a + p) / (64 * a * (√a * √p)) := by
  rw [deriv_deriv_t, deriv_deriv_z hp, deriv_t, (hasDerivAt_z hp).deriv]
  have h1 := sq_sqrt hp.le
  have h2 : 0 < √p := sqrt_pos.2 hp
  have h3 : 0 < √a := sqrt_pos.2 ha
  field_simp
  rw [h1]
  ring

/-- **§ 28: the radius of curvature**, as Euler has it. -/
@[euler "E12, 65"]
theorem radius_eq {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    radius (t a) (z a) p = (a + p) ^ 2 * √(a * p) / (8 * a ^ 2) := by
  have h2 : 0 < √p := sqrt_pos.2 hp
  have h3 : 0 < √a := sqrt_pos.2 ha
  rw [radius, speed_sq ha hp, denominator_eq ha hp, sqrt_sq (by positivity),
    abs_of_pos (by positivity), sqrt_mul ha.le]
  field_simp
  norm_num

/-- Euler's abscissa of the evolute (**§ 29**). -/
noncomputable def X (a p : ℝ) : ℝ := (2 * a * p + 5 * p ^ 2) / (16 * a)

/-- Euler's ordinate of the evolute (**§ 29**). -/
noncomputable def Y (a p : ℝ) : ℝ :=
  (3 * a ^ 2 - 3 * p ^ 2 + 4 * a * p) * √(a * p) / (24 * a ^ 2)

/-- **§ 29: the evolute**, as Euler has it. -/
@[euler "E12, 66"]
theorem centre_eq {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    centre (t a) (z a) p = (-X a p, Y a p) := by
  have h2 : 0 < √p := sqrt_pos.2 hp
  have h3 : 0 < √a := sqrt_pos.2 ha
  have hp2 := sq_sqrt hp.le
  have ha2 := sq_sqrt ha.le
  have hq : (deriv (t a) p ^ 2 + deriv (z a) p ^ 2) /
      (deriv (t a) p * deriv (deriv (z a)) p - deriv (z a) p * deriv (deriv (t a)) p) =
      (a + p) * (√a * √p) / a := by
    rw [speed_sq ha hp, denominator_eq ha hp]
    field_simp
    norm_num
  rw [centre, hq, deriv_t, (hasDerivAt_z hp).deriv, X, Y, t, z, sqrt_mul ha.le]
  refine Prod.ext ?_ ?_
  · simp only
    field_simp
    rw [hp2]
    ring
  · simp only
    rw [show p * √p / (6 * √a) = p * √p * √a / (6 * a) by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination -6 * p * √p * ha2]
    field_simp
    ring

/-- The root of the last equation is rational in `p`. -/
theorem root_eq {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) : √(a ^ 2 + 80 * a * X a p) = a + 5 * p := by
  rw [show a ^ 2 + 80 * a * X a p = (a + 5 * p) ^ 2 by rw [X]; field_simp; ring,
    sqrt_sq (by positivity)]

/-- **The equation of the evolute, corrected**: the second term is `+ 8448/25 axx`. -/
@[euler "E12, 66"]
theorem evolute_equation {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    576 * a * Y a p ^ 2 + 8448 / 25 * a * X a p ^ 2 - 32160 / 625 * a ^ 2 * X a p +
      529 / 3125 * a ^ 3 =
      (2304 / 125 * X a p ^ 2 + 8608 / 625 * a * X a p + 529 / 3125 * a ^ 2) *
        √(a ^ 2 + 80 * a * X a p) := by
  rw [root_eq ha hp, Y, div_pow, mul_pow, sq_sqrt (by positivity), X]
  field_simp
  ring

/-- **The printed equation holds at the cusp only.** -/
@[euler "E12, 66"]
theorem printed_iff {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    576 * a * Y a p ^ 2 - 37632 / 125 * a * X a p ^ 2 - 32160 / 625 * a ^ 2 * X a p +
      529 / 3125 * a ^ 3 =
      (2304 / 125 * X a p ^ 2 + 8608 / 625 * a * X a p + 529 / 3125 * a ^ 2) *
        √(a ^ 2 + 80 * a * X a p) ↔ p = 0 := by
  rw [← evolute_equation ha hp]
  constructor
  · intro h
    by_contra hp0
    have hp1 : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hX : 0 < X a p := by unfold X; positivity
    have : 0 < a * X a p ^ 2 := by positivity
    linarith
  · rintro rfl
    simp [X]

end Euler.E012
