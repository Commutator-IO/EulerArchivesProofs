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
# Euler, E590: algebraic curves whose arcs are logarithms (Theorem III, p. 88)

Leonhard Euler, « Theoremata quaedam analytica, quorum demonstratio adhuc desideratur », Opuscula
analytica 2 (1785), pp. 76–90. Pages are those of that printing.

**What the page states.** « Nulla prorsus datur curua algebraica, cuius singuli arcus simpliciter
per logarithmos exprimi queant »: no algebraic curve has all its arcs expressible simply by
logarithms. § 19 makes it precise: no algebraic equation between `x` and `y` gives
`∫ √(dx² + dy²) = a l v` with `v` an algebraic function of `x` and `y`. Euler gives it as a theorem
whose proof is still wanted.

**What this file proves.** The statement is false (`theorem_three_false`). With `w = e^(iφ)` and
`c = 1/√3`, the curve is `x + iy = w²/2 + 2cw + 2c³/(w − c)`. Its derivative in `w` is
`w (w² − 1)/(w − c)²`, so with `v = |w − c|² = 4/3 − (2/√3) cos φ` the element of the arc is
`2 |sin φ| dφ / v = √3 |dv|/v` (`speed_sq`), and the arc is `√3 log v` up to a constant between the
cusps `φ = 0` and `φ = π` (`arc_first`, `arc_second`, `arc_through`). The curve satisfies an equation
of the sixth order (`eval_P`), and `v` is a root of a monic cubic with coefficients in `ℝ[x, y]`
(`isAlgebraicIn_v`).

**Already known.** Allégret, « Mémoire sur la représentation des transcendantes par des arcs de
courbe », Ann. Sci. Éc. Norm. Supér. (2) 2 (1873), pp. 149–200, gives algebraic curves whose arc is
a logarithm, « contrairement à l'assertion d'Euler » (p. 166, and pp. 183–184). His formulas for the
arc are other than those used here.

**Limits.** The arc is Euler's integral `∫ √(x'² + y'²) dφ`. The formulas cover the arcs of one turn
from the cusp `φ = 0`; an arc through that cusp is the sum of two of them. That the sextic is
irreducible is not proved here, nor needed. Theorem II of the same memoir (only the circle has all
its arcs equal to circular arcs), which Euler withdrew in E783, is in `Euler/Analysis/E783.lean`.
-/

namespace Euler.E590

open Real MvPolynomial

/-- `v = 4/3 − (2/√3) cos φ`. -/
noncomputable def v (φ : ℝ) : ℝ := 4 / 3 - 2 / √3 * cos φ

/-- The abscissa. -/
noncomputable def x (φ : ℝ) : ℝ :=
  cos φ ^ 2 - 1 / 2 + 2 / √3 * cos φ + 2 / 9 / v φ - 1 / 3

/-- The applicate. -/
noncomputable def y (φ : ℝ) : ℝ :=
  sin φ * (cos φ + 2 / √3 - 2 / (3 * √3) / v φ)

theorem inv_sqrt_three_sq : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by
  rw [div_pow, sq_sqrt (by norm_num)]; norm_num

theorem v_pos (φ : ℝ) : 0 < v φ := by
  have h := inv_sqrt_three_sq
  have e : v φ = (cos φ - 1 / √3) ^ 2 + sin φ ^ 2 := by
    have := sin_sq_add_cos_sq φ
    unfold v; linear_combination -this - h
  rw [e]
  by_contra hn
  have h1 : sin φ ^ 2 = 0 := by nlinarith [sq_nonneg (cos φ - 1 / √3), sq_nonneg (sin φ)]
  have h2 : cos φ - 1 / √3 = 0 := by
    have : (cos φ - 1 / √3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (cos φ - 1 / √3), sq_nonneg (sin φ)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have h3 := sin_sq_add_cos_sq φ
  rw [h1, sub_eq_zero.1 h2, h] at h3
  norm_num at h3

theorem hasDerivAt_v (φ : ℝ) : HasDerivAt v (2 / √3 * sin φ) φ := by
  have := ((hasDerivAt_cos φ).const_mul (2 / √3)).const_sub (4 / 3)
  unfold v; convert this using 1; ring

theorem hasDerivAt_x (φ : ℝ) : HasDerivAt x
    (2 * cos φ * (-sin φ) + 2 / √3 * (-sin φ) - 2 / 9 * (2 / √3 * sin φ) / v φ ^ 2) φ := by
  have hv := (v_pos φ).ne'
  have := (((((hasDerivAt_cos φ).fun_pow 2).sub_const (1 / 2)).fun_add
    ((hasDerivAt_cos φ).const_mul (2 / √3))).fun_add
    ((hasDerivAt_const φ (2 / 9 : ℝ)).fun_div (hasDerivAt_v φ) hv)).sub_const (1 / 3)
  refine this.congr_deriv ?_
  norm_num
  ring

theorem hasDerivAt_y (φ : ℝ) : HasDerivAt y
    (cos φ * (cos φ + 2 / √3 - 2 / (3 * √3) / v φ) +
      sin φ * (-sin φ + 2 / (3 * √3) * (2 / √3 * sin φ) / v φ ^ 2)) φ := by
  have hv := (v_pos φ).ne'
  have := (hasDerivAt_sin φ).fun_mul (((hasDerivAt_cos φ).add_const (2 / √3)).fun_sub
    ((hasDerivAt_const φ (2 / (3 * √3) : ℝ)).fun_div (hasDerivAt_v φ) hv))
  refine this.congr_deriv ?_
  ring

theorem cos_eq (φ : ℝ) : cos φ = 1 / √3 * (2 - 3 / 2 * v φ) := by
  unfold v; linear_combination (-3 * cos φ) * inv_sqrt_three_sq

theorem sin_sq_eq (φ : ℝ) : sin φ ^ 2 = 1 - (2 - 3 / 2 * v φ) ^ 2 / 3 := by
  have h := sin_sq_add_cos_sq φ
  rw [cos_eq φ, mul_pow, inv_sqrt_three_sq] at h
  linear_combination h

/-- `x` is a rational function of `v`. -/
theorem x_eq (φ : ℝ) :
    x φ = (27 * v φ ^ 3 - 108 * v φ ^ 2 + 66 * v φ + 8) / (36 * v φ) := by
  have hv := (v_pos φ).ne'
  have h : x φ = (1 / √3) ^ 2 * (2 - 3 / 2 * v φ) ^ 2 - 1 / 2
      + 2 * (1 / √3) ^ 2 * (2 - 3 / 2 * v φ) + 2 / 9 / v φ - 1 / 3 := by
    unfold x; rw [cos_eq φ]; ring
  rw [h, inv_sqrt_three_sq]; field_simp; ring

/-- `y²` is a rational function of `v`. -/
theorem y_sq_eq (φ : ℝ) :
    y φ ^ 2 = -(9 * v φ ^ 2 - 24 * v φ + 4) ^ 3 / (1296 * v φ ^ 2) := by
  have hv := (v_pos φ).ne'
  have h : y φ ^ 2 = sin φ ^ 2 * ((1 / √3) ^ 2 * (4 - 3 / 2 * v φ - 2 / 3 / v φ) ^ 2) := by
    unfold y; rw [cos_eq φ]; ring
  rw [h, inv_sqrt_three_sq, sin_sq_eq]; field_simp; ring

/-- The element of the arc: `x'² + y'² = (2 sin φ / v)²`. -/
theorem speed_sq (φ : ℝ) : deriv x φ ^ 2 + deriv y φ ^ 2 = (2 * sin φ / v φ) ^ 2 := by
  have hv := (v_pos φ).ne'
  have hx : deriv x φ ^ 2 = sin φ ^ 2 * ((1 / √3) ^ 2 *
      (2 * (2 - 3 / 2 * v φ) + 2 + 4 / 9 / v φ ^ 2) ^ 2) := by
    rw [(hasDerivAt_x φ).deriv, cos_eq φ]; ring
  have hy : deriv y φ = (1 / √3) ^ 2 * (2 - 3 / 2 * v φ) * (4 - 3 / 2 * v φ - 2 / 3 / v φ)
      - sin φ ^ 2 + (1 / √3) ^ 2 * (4 / 3) * sin φ ^ 2 / v φ ^ 2 := by
    rw [(hasDerivAt_y φ).deriv, cos_eq φ]; ring
  have hr : (2 * sin φ / v φ) ^ 2 = 4 * sin φ ^ 2 / v φ ^ 2 := by ring
  rw [hx, hy, hr, inv_sqrt_three_sq, sin_sq_eq]
  field_simp; ring

/-- The arc of the curve `(x, y)` from `s` to `t`, Euler's `∫ √(dx² + dy²)`. -/
noncomputable def arc (x y : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ φ in s..t, √(deriv x φ ^ 2 + deriv y φ ^ 2)

theorem speed (φ : ℝ) : √(deriv x φ ^ 2 + deriv y φ ^ 2) = |2 * sin φ / v φ| := by
  rw [speed_sq, sqrt_sq_eq_abs]

theorem continuous_v : Continuous v := by unfold v; fun_prop

theorem continuous_speed : Continuous fun φ => √(deriv x φ ^ 2 + deriv y φ ^ 2) := by
  simp_rw [speed]
  exact ((continuous_const.mul continuous_sin).div continuous_v fun φ => (v_pos φ).ne').abs

theorem hasDerivAt_log_v (φ : ℝ) :
    HasDerivAt (fun φ => √3 * log (v φ)) (2 * sin φ / v φ) φ := by
  refine (((hasDerivAt_v φ).log (v_pos φ).ne').const_mul √3).congr_deriv ?_
  have : √3 ≠ 0 := by positivity
  field_simp

/-- From cusp to cusp, `0 ≤ s ≤ t ≤ π`: the arc is a logarithm. -/
theorem arc_first {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ π) :
    arc x y s t = √3 * log (v t / v s) := by
  rw [arc, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ => √3 * log (v φ))
    (fun φ hφ => ?_) (continuous_speed.intervalIntegrable _ _),
    log_div (v_pos t).ne' (v_pos s).ne', mul_sub]
  rw [Set.uIcc_of_le hst] at hφ
  have h := sin_nonneg_of_nonneg_of_le_pi (hs.trans hφ.1) (hφ.2.trans ht)
  have hv := v_pos φ
  rw [speed, abs_of_nonneg (by positivity)]
  exact hasDerivAt_log_v φ

/-- The other half, `π ≤ s ≤ t ≤ 2π`. -/
theorem arc_second {s t : ℝ} (hs : π ≤ s) (hst : s ≤ t) (ht : t ≤ 2 * π) :
    arc x y s t = √3 * log (v s / v t) := by
  rw [arc, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ => -(√3 * log (v φ)))
    (fun φ hφ => ?_) (continuous_speed.intervalIntegrable _ _),
    log_div (v_pos s).ne' (v_pos t).ne']
  · ring
  rw [Set.uIcc_of_le hst] at hφ
  have h : sin φ ≤ 0 := by
    have := sin_nonneg_of_nonneg_of_le_pi (x := φ - π) (by linarith [hφ.1])
      (by linarith [hφ.2])
    rw [sin_sub_pi] at this; linarith
  have hv := v_pos φ
  rw [speed, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hv.le)]
  exact (hasDerivAt_log_v φ).fun_neg

theorem arc_add (s t u : ℝ) : arc x y s t + arc x y t u = arc x y s u :=
  intervalIntegral.integral_add_adjacent_intervals
    (continuous_speed.intervalIntegrable _ _) (continuous_speed.intervalIntegrable _ _)

/-- An arc through the cusp `φ = π`. -/
theorem arc_through {s t : ℝ} (hs : 0 ≤ s) (hsπ : s ≤ π) (hπt : π ≤ t) (ht : t ≤ 2 * π) :
    arc x y s t = √3 * log (v π ^ 2 / (v s * v t)) := by
  have h1 := (v_pos s).ne'
  have h2 := (v_pos t).ne'
  have h3 := (v_pos π).ne'
  rw [← arc_add s π t, arc_first hs hsπ le_rfl, arc_second le_rfl hπt ht, ← mul_add,
    ← log_mul (div_ne_zero h3 h1) (div_ne_zero h3 h2)]
  congr 2; field_simp

theorem arc_nonneg {s t : ℝ} (hst : s ≤ t) : 0 ≤ arc x y s t :=
  intervalIntegral.integral_nonneg hst fun _ _ => sqrt_nonneg _

/-- No arc is reduced to a point. -/
theorem arc_pos {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 2 * π) : 0 < arc x y s t := by
  have h1 : ∀ a b, 0 ≤ a → a < b → b ≤ π → 0 < arc x y a b := fun a b ha hab hb => by
    rw [arc_first ha hab.le hb]
    have hc := cos_lt_cos_of_nonneg_of_le_pi ha hb hab
    have : v a < v b := by unfold v; gcongr
    exact mul_pos (by positivity) (log_pos ((one_lt_div (v_pos a)).2 this))
  rcases lt_or_ge s π with h | h
  · rcases le_total t π with h' | h'
    · exact h1 s t hs hst h'
    · rw [← arc_add s π t]
      exact add_pos_of_pos_of_nonneg (h1 s π hs h le_rfl) (arc_nonneg h')
  · rw [arc_second h hst.le ht]
    have hc := cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π - t) (y := 2 * π - s)
      (by linarith) (by linarith) (by linarith)
    rw [cos_two_pi_sub, cos_two_pi_sub] at hc
    have : v t < v s := by unfold v; gcongr
    exact mul_pos (by positivity) (log_pos ((one_lt_div (v_pos t)).2 this))

/-- The equation of the curve, of the sixth order. -/
noncomputable def P : MvPolynomial (Fin 2) ℝ :=
  let x : MvPolynomial (Fin 2) ℝ := X 0
  let y : MvPolynomial (Fin 2) ℝ := X 1
  46656 * x ^ 6 - 233280 * x ^ 5 + 139968 * x ^ 4 * y ^ 2 + 66096 * x ^ 4
    - 466560 * x ^ 3 * y ^ 2 + 859680 * x ^ 3 + 139968 * x ^ 2 * y ^ 4
    + 1003104 * x ^ 2 * y ^ 2 - 152388 * x ^ 2 - 233280 * x * y ^ 4 + 1495584 * x * y ^ 2
    - 1240020 * x + 46656 * y ^ 6 + 937008 * y ^ 4 - 480708 * y ^ 2 - 571787

theorem P_ne_zero : P ≠ 0 := fun h => by
  have := congrArg (eval ![(0 : ℝ), 0]) h
  norm_num [P] at this

theorem eval_P (φ : ℝ) : eval ![x φ, y φ] P = 0 := by
  have hv := (v_pos φ).ne'
  have h4 : y φ ^ 4 = (y φ ^ 2) ^ 2 := by ring
  have h6 : y φ ^ 6 = (y φ ^ 2) ^ 3 := by ring
  simp only [P, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [h4, h6, y_sq_eq, x_eq]
  field_simp; ring

/-- `u` is an algebraic function of the coordinates `x`, `y`: at each point it is a root of a
fixed monic polynomial whose coefficients are polynomials in `x` and `y`. -/
def IsAlgebraicIn (x y u : ℝ → ℝ) : Prop :=
  ∃ Q : Polynomial (MvPolynomial (Fin 2) ℝ), Q.Monic ∧
    ∀ φ, (Q.map (eval ![x φ, y φ])).eval (u φ) = 0

theorem isAlgebraicIn_v : IsAlgebraicIn x y v := by
  refine ⟨Polynomial.X ^ 3 + (Polynomial.C (C (-4)) * Polynomial.X ^ 2 +
    Polynomial.C (C (22 / 9) - C (4 / 3) * X 0) * Polynomial.X + Polynomial.C (C (8 / 27))),
    ?_, fun φ => ?_⟩
  · monicity!
  · have hv := (v_pos φ).ne'
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    simp only [map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero]
    rw [x_eq]; field_simp; ring

/-- The curve is closed: `φ` and `φ + 2π` give the same point. -/
theorem periodic (φ : ℝ) : x (φ + 2 * π) = x φ ∧ y (φ + 2 * π) = y φ := by
  simp [x, y, v]

/-- **E590, Theorem III (p. 88) is false.** There is an algebraic curve `(x, y)`, described once
as `φ` goes from `0` to `2π`, and a positive algebraic function `v` of its coordinates, such that
every arc is a constant times a logarithm: of `v t / v s` or `v s / v t` between cusps, of
`v π² / (v s · v t)` through the cusp `φ = π`. -/
@[euler "E590, 88"]
theorem theorem_three_false : ∃ x y v : ℝ → ℝ, ∃ a : ℝ,
    Differentiable ℝ x ∧ Differentiable ℝ y ∧
    (∀ φ, x (φ + 2 * π) = x φ ∧ y (φ + 2 * π) = y φ) ∧
    (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ φ, eval ![x φ, y φ] P = 0) ∧
    IsAlgebraicIn x y v ∧ (∀ φ, 0 < v φ) ∧
    (∀ s t, 0 ≤ s → s < t → t ≤ 2 * π → 0 < arc x y s t) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ π → arc x y s t = a * log (v t / v s)) ∧
    (∀ s t, π ≤ s → s ≤ t → t ≤ 2 * π → arc x y s t = a * log (v s / v t)) ∧
    (∀ s t, 0 ≤ s → s ≤ π → π ≤ t → t ≤ 2 * π →
      arc x y s t = a * log (v π ^ 2 / (v s * v t))) :=
  ⟨x, y, v, √3, fun φ => (hasDerivAt_x φ).differentiableAt,
    fun φ => (hasDerivAt_y φ).differentiableAt, periodic, ⟨P, P_ne_zero, eval_P⟩,
    isAlgebraicIn_v, v_pos, fun _ _ => arc_pos, fun _ _ => arc_first, fun _ _ => arc_second,
    fun _ _ => arc_through⟩

end Euler.E590
