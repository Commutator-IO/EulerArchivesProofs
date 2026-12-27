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

**The tautochrones (§ 23).** At the height `x = vv/a` above the lowest point let the element of the
arc be `(1 + V)dv`, `V` being an odd function of `v`. The body goes from the height `cc/a` on one
side to the same height on the other always in the same time: the integral of the element of the arc
by `√(cc/a − x)` is `π√a`, whatever `c` (`tautochrone`). So it is for the algebraic curve
(`algebraic_tautochrone`), up to the cusp.

**Limits.** Whether the wrong term is Euler's or the printer's cannot be told from the page.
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

/-! ### The time of the swing -/

open MeasureTheory intervalIntegral in
theorem weight {c : ℝ} (hc : 0 < c) :
    IntervalIntegrable (fun v ↦ 1 / √(c ^ 2 - v ^ 2)) volume (-c) c ∧
      ∫ v in (-c)..c, 1 / √(c ^ 2 - v ^ 2) = π := by
  have hcont : ContinuousOn (fun v ↦ arcsin (v / c)) (Set.Icc (-c) c) :=
    (continuous_arcsin.comp (continuous_id.div_const c)).continuousOn
  have hd : ∀ v ∈ Set.Ioo (-c) c, HasDerivAt (fun v ↦ arcsin (v / c)) (1 / √(c ^ 2 - v ^ 2)) v := by
    intro v hv
    have h1 : v / c < 1 := (div_lt_one hc).2 hv.2
    have h2 : -1 < v / c := by rw [lt_div_iff₀ hc]; linarith [hv.1]
    refine ((hasDerivAt_arcsin h2.ne' h1.ne).comp v ((hasDerivAt_id v).div_const c)).congr_deriv ?_
    have h3 : √(1 - (v / c) ^ 2) = √(c ^ 2 - v ^ 2) / c := by
      rw [show 1 - (v / c) ^ 2 = (c ^ 2 - v ^ 2) / c ^ 2 by field_simp, sqrt_div' _ (by positivity),
        sqrt_sq hc.le]
    rw [h3]
    have h4 : 0 < √(c ^ 2 - v ^ 2) := sqrt_pos.2 (by nlinarith [hv.1, hv.2])
    field_simp
  have hi : IntervalIntegrable (fun v ↦ 1 / √(c ^ 2 - v ^ 2)) volume (-c) c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (integrableOn_deriv_of_nonneg hcont hd fun v _ ↦ by positivity)
  refine ⟨hi, ?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hd hi, div_self hc.ne', neg_div,
    div_self hc.ne', arcsin_neg, arcsin_one]
  ring

/-- **§ 23**: the curves for which the arc from the lowest point is `v + R`, at the height `vv/a`,
with an even function `R` of `v`, whose differential is `V dv`: all swings take the same time. -/
@[euler "E12, 59, 60, 62"]
theorem tautochrone {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {V : ℝ → ℝ} (hV : Continuous V)
    (odd : ∀ v, V (-v) = -V v) :
    ∫ v in (-c)..c, (1 + V v) / √((c ^ 2 - v ^ 2) / a) = π * √a := by
  obtain ⟨hi, hw⟩ := weight hc
  have h1 : IntervalIntegrable (fun v ↦ V v * (1 / √(c ^ 2 - v ^ 2))) MeasureTheory.volume (-c) c :=
    hi.continuousOn_mul hV.continuousOn
  have h2 : ∫ v in (-c)..c, V v * (1 / √(c ^ 2 - v ^ 2)) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -c) (b := c)
      fun v ↦ V v * (1 / √(c ^ 2 - v ^ 2))
    simp only [odd, neg_sq, neg_mul, intervalIntegral.integral_neg, neg_neg] at h
    linarith
  have e : ∀ v, (1 + V v) / √((c ^ 2 - v ^ 2) / a) =
      √a * (1 / √(c ^ 2 - v ^ 2) + V v * (1 / √(c ^ 2 - v ^ 2))) := fun v ↦ by
    rw [sqrt_div' _ ha.le, div_div_eq_mul_div]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi h1, h2, hw]
  ring

/-- **§§ 24 and 27**: the algebraic curve is a tautochrone. Its lowest point is at `p = a`, and the
points at the same height `cc/a` above it are at `p = a − 4c` and `p = a + 4c`. -/
@[euler "E12, 63, 64, 65"]
theorem algebraic_tautochrone {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hca : 4 * c ≤ a) :
    t a (a - 4 * c) = t a (a + 4 * c) ∧
    ∫ p in (a - 4 * c)..(a + 4 * c), √(deriv (t a) p ^ 2 + deriv (z a) p ^ 2) /
      √(t a p - t a (a + 4 * c)) = π * √a := by
  refine ⟨by simp only [t]; ring, ?_⟩
  rw [← tautochrone ha hc (V := fun v ↦ 2 * v / a) (by fun_prop) (fun v ↦ by ring)]
  have h := intervalIntegral.smul_integral_comp_mul_add (a := -c) (b := c)
    (fun p ↦ (a + p) / (8 * a) / √(t a p - t a (a + 4 * c))) 4 a
  rw [show 4 * -c + a = a - 4 * c by ring, show 4 * c + a = a + 4 * c by ring] at h
  have h1 : ∫ p in (a - 4 * c)..(a + 4 * c), √(deriv (t a) p ^ 2 + deriv (z a) p ^ 2) /
      √(t a p - t a (a + 4 * c)) =
      ∫ p in (a - 4 * c)..(a + 4 * c), (a + p) / (8 * a) / √(t a p - t a (a + 4 * c)) := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun p hp ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at hp
    have hp0 : 0 < p := by linarith [hp.1]
    rw [speed_sq ha hp0, sqrt_sq (by positivity)]
  rw [h1, ← h, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have h2 : t a (4 * v + a) - t a (a + 4 * c) = (c ^ 2 - v ^ 2) / a := by
    simp only [t]
    field_simp
    ring
  simp only [h2]
  field_simp
  ring

end Euler.E012
