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
cusps `φ = 0` and `φ = π` (`arc_first`, `arc_second`, `arc_through`). The curve satisfies an
equation of the sixth order (`eval_P`), and `v` is a root of a monic cubic with coefficients in
`ℝ[x, y]` (`isAlgebraicIn_v`). The sextic is irreducible, over `ℝ` (`irreducible_P`), over `ℂ`
(`irreducible_P_complex`) and, written with rational coefficients, over `ℚ` (`irreducible_P_rat`):
the curve is a line of the sixth order and not made of lines of lower orders. If `P = A B`, one
factor vanishes on the whole curve, which is analytic in `φ` (principle of isolated zeros); a
polynomial of total degree at most `5` that vanishes on the curve is zero
(`eq_zero_of_totalDegree_le`), as its parts even and odd in `y` vanish at twelve points where `x`
and `y²` are rational; so the other factor is a constant.

**Already known.** Allégret, « Mémoire sur la représentation des transcendantes par des arcs de
courbe », Ann. Sci. Éc. Norm. Supér. (2) 2 (1873), pp. 149–200, gives algebraic curves whose arc is
a logarithm, « contrairement à l'assertion d'Euler » (p. 166, and pp. 183–184). His formulas for the
arc are other than those used here.

**Limits.** The arc is Euler's integral `∫ √(x'² + y'²) dφ`. The formulas cover the arcs of one turn
from the cusp `φ = 0`; an arc through that cusp is the sum of two of them. The irreducibility of the
sextic is not needed for the counterexample; it is proved so that the curve cannot be read as a
union of curves of lower orders. Theorem II of the same memoir (only the circle has all its arcs
equal to circular arcs), which Euler withdrew in E783, is in `Euler/Analysis/E783.lean`.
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

/-! ### The sextic is irreducible, over `ℚ`, `ℝ` and `ℂ`

If `P = A B`, then `A` or `B` vanishes on the whole curve, by the principle of isolated zeros,
since `x` and `y` are analytic in `φ`. A polynomial of total degree at most `5` vanishing on the
curve is zero: its parts even and odd in `y` vanish at twelve points of the curve, those with
`v = 1/2, 2/3, 1, 4/3, 3/2, 5/3, 2, 7/3, 1/3, 3/4, 5/4, 9/4`, where `x` and `y²` are rational, and
the two linear systems so obtained are invertible. So one factor has total degree `6` and the
other is a constant. -/

theorem totalDegree_mul_le_of_le {a b : MvPolynomial (Fin 2) ℝ} {m n : ℕ}
    (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) : (a * b).totalDegree ≤ m + n :=
  (totalDegree_mul a b).trans (add_le_add ha hb)

theorem totalDegree_ofNat_eq (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := by
  rw [← map_ofNat C n]; exact totalDegree_C _

theorem totalDegree_P_le : P.totalDegree ≤ 6 := by
  have hX (k : Fin 2) (i : ℕ) := (totalDegree_X_pow (R := ℝ) k i).le
  have hX1 (k : Fin 2) := (totalDegree_X (R := ℝ) k).le
  have h0 (n : ℕ) [n.AtLeastTwo] := (totalDegree_ofNat_eq n).le
  have h2 {i : Fin 2} {n k : ℕ} [n.AtLeastTwo] :=
    totalDegree_mul_le_of_le (h0 n) (hX i k)
  have h3 {n i j : ℕ} [n.AtLeastTwo] :=
    totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (h0 n) (hX 0 i)) (hX 1 j)
  have h3' {n j : ℕ} [n.AtLeastTwo] :=
    totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (h0 n) (hX1 0)) (hX 1 j)
  simp only [P, sub_eq_add_neg]
  iterate 15 refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  all_goals try rw [totalDegree_neg]
  · exact h2.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h3.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h3.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h3.trans (by norm_num)
  · exact h3.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h3'.trans (by norm_num)
  · exact h3'.trans (by norm_num)
  · exact (totalDegree_mul_le_of_le (h0 _) (hX1 0)).trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact (h0 _).trans (by norm_num)

theorem exists_v_eq {w : ℝ} (hw' : (4 - 3 * w) ^ 2 ≤ 12) : ∃ φ, v φ = w := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have hc : (√3 / 6 * (4 - 3 * w)) ^ 2 ≤ 1 := by
    rw [mul_pow, div_pow, h3]; linarith
  refine ⟨arccos (√3 / 6 * (4 - 3 * w)), ?_⟩
  rw [v, cos_arccos (by nlinarith) (by nlinarith)]
  field_simp
  ring

theorem x_neg (φ : ℝ) : x (-φ) = x φ := by simp [x, v]

theorem y_neg (φ : ℝ) : y (-φ) = -y φ := by simp [y, v]

section Irreducible

variable {K : Type*} [RCLike K]

/-- The coefficient of `xⁱ yʲ`. -/
noncomputable def coeffXY (A : MvPolynomial (Fin 2) K) (i j : ℕ) : K :=
  A.coeff (Finsupp.single 0 i + Finsupp.single 1 j)

theorem single_add_single_eq (d : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
  ext k; fin_cases k <;> simp

theorem sum_eq_of_fin_two (d : Fin 2 →₀ ℕ) : (d.sum fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

theorem sum_support_eq (d : Fin 2 →₀ ℕ) : ∑ k ∈ d.support, d k = d 0 + d 1 := by
  rw [Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by simpa using hk),
    Fin.sum_univ_two]

theorem coeffXY_eq_zero {A : MvPolynomial (Fin 2) K} (hA : A.totalDegree ≤ 5) (i j : ℕ)
    (h : 5 < i + j) : coeffXY A i j = 0 := by
  refine coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hA ?_)
  rw [sum_support_eq]; simpa using h

theorem eval_eq_sum_coeffXY {A : MvPolynomial (Fin 2) K} (hA : A.totalDegree ≤ 5) (p q : K) :
    eval ![p, q] A = ∑ i ∈ Finset.range 6, ∑ j ∈ Finset.range 6,
      coeffXY A i j * p ^ i * q ^ j := by
  rw [eval_eq', ← Finset.sum_product']
  let g : ℕ × ℕ → Fin 2 →₀ ℕ := fun ij => Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2
  have hg : Set.InjOn g ↑(Finset.range 6 ×ˢ Finset.range 6) := by
    intro a _ b _ hab
    have h0 := congrArg (· 0) hab
    have h1 := congrArg (· 1) hab
    simp only [g, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
    exact Prod.ext h0 h1
  have e : ∑ ij ∈ Finset.range 6 ×ˢ Finset.range 6, coeffXY A ij.1 ij.2 * p ^ ij.1 * q ^ ij.2 =
      ∑ d ∈ (Finset.range 6 ×ˢ Finset.range 6).image g, A.coeff d * ∏ i, ![p, q] i ^ d i := by
    rw [Finset.sum_image hg]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp [g, coeffXY, Fin.prod_univ_two, mul_assoc]
  rw [e]
  refine Finset.sum_subset (fun d hd => ?_) (fun d _ hd => ?_)
  · have := le_totalDegree hd
    rw [sum_eq_of_fin_two] at this
    rw [Finset.mem_image]
    exact ⟨(d 0, d 1), by simp only [Finset.mem_product, Finset.mem_range]; omega,
      single_add_single_eq d⟩
  · rw [notMem_support_iff.1 hd, zero_mul]

/-- The part of `∑ cᵢⱼ aⁱ sʲ` even in `s`, with `t = s²`. -/
def evenPart (c : ℕ → ℕ → K) (a t : K) : K :=
  c 0 0 + c 1 0 * a + c 2 0 * a ^ 2 + c 3 0 * a ^ 3 + c 4 0 * a ^ 4 + c 5 0 * a ^ 5
    + c 0 2 * t + c 1 2 * a * t + c 2 2 * a ^ 2 * t + c 3 2 * a ^ 3 * t
    + c 0 4 * t ^ 2 + c 1 4 * a * t ^ 2

/-- The odd part, divided by `s`. -/
def oddPart (c : ℕ → ℕ → K) (a t : K) : K :=
  c 0 1 + c 1 1 * a + c 2 1 * a ^ 2 + c 3 1 * a ^ 3 + c 4 1 * a ^ 4
    + c 0 3 * t + c 1 3 * a * t + c 2 3 * a ^ 2 * t + c 0 5 * t ^ 2

theorem sum_eq_even_add_odd (c : ℕ → ℕ → K) (hc : ∀ i j, 5 < i + j → c i j = 0) (a s : K) :
    ∑ i ∈ Finset.range 6, ∑ j ∈ Finset.range 6, c i j * a ^ i * s ^ j =
      evenPart c a (s ^ 2) + s * oddPart c a (s ^ 2) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, evenPart, oddPart]
  simp (disch := norm_num) only [hc]
  ring

/-- At a point of the curve with parameter `w = v φ`, the even and odd parts vanish. -/
theorem even_odd_eq_zero {A : MvPolynomial (Fin 2) K} (hA : A.totalDegree ≤ 5)
    (h : ∀ φ, eval ![(x φ : K), (y φ : K)] A = 0) (w a b : ℝ)
    (hw' : (4 - 3 * w) ^ 2 ≤ 12)
    (ha : a = (27 * w ^ 3 - 108 * w ^ 2 + 66 * w + 8) / (36 * w))
    (hb : b = -(9 * w ^ 2 - 24 * w + 4) ^ 3 / (1296 * w ^ 2)) (hb0 : b ≠ 0) :
    evenPart (coeffXY A) a b = 0 ∧ oddPart (coeffXY A) a b = 0 := by
  obtain ⟨φ, hφ⟩ := exists_v_eq hw'
  have hx : x φ = a := by rw [x_eq, hφ, ha]
  have hy : y φ ^ 2 = b := by rw [y_sq_eq, hφ, hb]
  have e1 := h φ
  have e2 := h (-φ)
  rw [x_neg, y_neg, hx] at e2
  rw [hx] at e1
  rw [eval_eq_sum_coeffXY hA, sum_eq_even_add_odd _ (coeffXY_eq_zero hA)] at e1 e2
  have hs : ((y φ : ℝ) : K) ^ 2 = (b : K) := by rw [← hy]; push_cast; ring
  have hs0 : ((y φ : ℝ) : K) ≠ 0 := by
    intro h0; apply hb0; rw [← hy]; exact_mod_cast (by rw [h0]; ring : ((y φ : ℝ) : K) ^ 2 = 0)
  push_cast at e1 e2
  rw [hs] at e1
  rw [neg_sq, hs] at e2
  refine ⟨by linear_combination (e1 + e2) / 2, ?_⟩
  have : ((y φ : ℝ) : K) * oddPart (coeffXY A) a b = 0 := by linear_combination (e1 - e2) / 2
  exact (mul_eq_zero.1 this).resolve_left hs0

/-- The linear system of the even parts at the twelve points. -/
def evenSys (c : ℕ → ℕ → K) : Prop :=
    (1 : K) * c 0 0 + (139 / 144 : K) * c 1 0 + (19321 / 20736 : K) * c 2 0 +
      (2685619 / 2985984 : K) * c 3 0 + (373301041 / 429981696 : K) * c 4 0 +
      (51888844699 / 61917364224 : K) * c 5 0 + (12167 / 20736 : K) * c 0 2 +
      (1691213 / 2985984 : K) * c 1 2 + (235078607 / 429981696 : K) * c 2 2 +
      (32675926373 / 61917364224 : K) * c 3 2 + (148035889 / 429981696 : K) * c 0 4 +
      (20576988571 / 61917364224 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (1 / 2 : K) * c 1 0 + (1 / 4 : K) * c 2 0 + (1 / 8 : K) * c 3 0 +
      (1 / 16 : K) * c 4 0 + (1 / 32 : K) * c 5 0 + (8 / 9 : K) * c 0 2 +
      (4 / 9 : K) * c 1 2 + (2 / 9 : K) * c 2 2 + (1 / 9 : K) * c 3 2 +
      (64 / 81 : K) * c 0 4 + (32 / 81 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (-7 / 36 : K) * c 1 0 + (49 / 1296 : K) * c 2 0 +
      (-343 / 46656 : K) * c 3 0 + (2401 / 1679616 : K) * c 4 0 +
      (-16807 / 60466176 : K) * c 5 0 + (1331 / 1296 : K) * c 0 2 +
      (-9317 / 46656 : K) * c 1 2 + (65219 / 1679616 : K) * c 2 2 +
      (-456533 / 60466176 : K) * c 3 2 + (1771561 / 1679616 : K) * c 0 4 +
      (-12400927 / 60466176 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (-2 / 3 : K) * c 1 0 + (4 / 9 : K) * c 2 0 + (-8 / 27 : K) * c 3 0 +
      (16 / 81 : K) * c 4 0 + (-32 / 243 : K) * c 5 0 + (3 / 4 : K) * c 0 2 +
      (-1 / 2 : K) * c 1 2 + (1 / 3 : K) * c 2 2 + (-2 / 9 : K) * c 3 2 +
      (9 / 16 : K) * c 0 4 + (-3 / 8 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (-359 / 432 : K) * c 1 0 + (128881 / 186624 : K) * c 2 0 +
      (-46268279 / 80621568 : K) * c 3 0 + (16610312161 / 34828517376 : K) * c 4 0 +
      (-5963102065799 / 15045919506432 : K) * c 5 0 + (103823 / 186624 : K) * c 0 2 +
      (-37272457 / 80621568 : K) * c 1 2 + (13380812063 / 34828517376 : K) * c 2 2 +
      (-4803711530617 / 15045919506432 : K) * c 3 2 +
      (10779215329 / 34828517376 : K) * c 0 4 +
      (-3869738303111 / 15045919506432 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (-19 / 20 : K) * c 1 0 + (361 / 400 : K) * c 2 0 +
      (-6859 / 8000 : K) * c 3 0 + (130321 / 160000 : K) * c 4 0 +
      (-2476099 / 3200000 : K) * c 5 0 + (1331 / 3600 : K) * c 0 2 +
      (-25289 / 72000 : K) * c 1 2 + (480491 / 1440000 : K) * c 2 2 +
      (-9129329 / 28800000 : K) * c 3 2 + (1771561 / 12960000 : K) * c 0 4 +
      (-33659659 / 259200000 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (-19 / 18 : K) * c 1 0 + (361 / 324 : K) * c 2 0 +
      (-6859 / 5832 : K) * c 3 0 + (130321 / 104976 : K) * c 4 0 +
      (-2476099 / 1889568 : K) * c 5 0 + (8 / 81 : K) * c 0 2 + (-76 / 729 : K) * c 1 2 +
      (722 / 6561 : K) * c 2 2 + (-6859 / 59049 : K) * c 3 2 + (64 / 6561 : K) * c 0 4 +
      (-608 / 59049 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (-83 / 84 : K) * c 1 0 + (6889 / 7056 : K) * c 2 0 +
      (-571787 / 592704 : K) * c 3 0 + (47458321 / 49787136 : K) * c 4 0 +
      (-3939040643 / 4182119424 : K) * c 5 0 + (3 / 784 : K) * c 0 2 +
      (-83 / 21952 : K) * c 1 2 + (6889 / 1843968 : K) * c 2 2 +
      (-571787 / 154893312 : K) * c 3 2 + (9 / 614656 : K) * c 0 4 +
      (-249 / 17210368 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (19 / 12 : K) * c 1 0 + (361 / 144 : K) * c 2 0 +
      (6859 / 1728 : K) * c 3 0 + (130321 / 20736 : K) * c 4 0 +
      (2476099 / 248832 : K) * c 5 0 + (3 / 16 : K) * c 0 2 + (19 / 64 : K) * c 1 2 +
      (361 / 768 : K) * c 2 2 + (6859 / 9216 : K) * c 3 2 + (9 / 256 : K) * c 0 4 +
      (57 / 1024 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (521 / 1728 : K) * c 1 0 + (271441 / 2985984 : K) * c 2 0 +
      (141420761 / 5159780352 : K) * c 3 0 + (73680216481 / 8916100448256 : K) * c 4 0 +
      (38387392786601 / 15407021574586368 : K) * c 5 0 + (2924207 / 2985984 : K) * c 0 2 +
      (1523511847 / 5159780352 : K) * c 1 2 + (793749672287 / 8916100448256 : K) * c 2 2 +
      (413543579261527 / 15407021574586368 : K) * c 3 2 +
      (8550986578849 / 8916100448256 : K) * c 0 4 +
      (4455064007580329 / 15407021574586368 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (-1633 / 2880 : K) * c 1 0 + (2666689 / 8294400 : K) * c 2 0 +
      (-4354703137 / 23887872000 : K) * c 3 0 +
      (7111230222721 / 68797071360000 : K) * c 4 0 +
      (-11612638953703393 / 198135565516800000 : K) * c 5 0 +
      (6967871 / 8294400 : K) * c 0 2 + (-11378533343 / 23887872000 : K) * c 1 2 +
      (18581144949119 / 68797071360000 : K) * c 2 2 +
      (-30343009701911327 / 198135565516800000 : K) * c 3 2 +
      (48551226272641 / 68797071360000 : K) * c 0 4 +
      (-79284152503222753 / 198135565516800000 : K) * c 1 4 = 0 ∧
    (1 : K) * c 0 0 + (-5293 / 5184 : K) * c 1 0 + (28015849 / 26873856 : K) * c 2 0 +
      (-148287888757 / 139314069504 : K) * c 3 0 +
      (784887795190801 / 722204136308736 : K) * c 4 0 +
      (-4154411099944909693 / 3743906242624487424 : K) * c 5 0 +
      (357911 / 26873856 : K) * c 0 2 + (-1894422923 / 139314069504 : K) * c 1 2 +
      (10027180531439 / 722204136308736 : K) * c 2 2 +
      (-53073866552906627 / 3743906242624487424 : K) * c 3 2 +
      (128100283921 / 722204136308736 : K) * c 0 4 +
      (-678034802793853 / 3743906242624487424 : K) * c 1 4 = 0

theorem evenSys_of (c : ℕ → ℕ → K)
    (e0 : evenPart c (139 / 144) (12167 / 20736) = 0)
    (e1 : evenPart c (1 / 2) (8 / 9) = 0)
    (e2 : evenPart c (-7 / 36) (1331 / 1296) = 0)
    (e3 : evenPart c (-2 / 3) (3 / 4) = 0)
    (e4 : evenPart c (-359 / 432) (103823 / 186624) = 0)
    (e5 : evenPart c (-19 / 20) (1331 / 3600) = 0)
    (e6 : evenPart c (-19 / 18) (8 / 81) = 0)
    (e7 : evenPart c (-83 / 84) (3 / 784) = 0)
    (e8 : evenPart c (19 / 12) (3 / 16) = 0)
    (e9 : evenPart c (521 / 1728) (2924207 / 2985984) = 0)
    (e10 : evenPart c (-1633 / 2880) (6967871 / 8294400) = 0)
    (e11 : evenPart c (-5293 / 5184) (357911 / 26873856) = 0) :
    evenSys c := by
  unfold evenPart at *
  unfold evenSys
  exact ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2,
    by linear_combination e3, by linear_combination e4, by linear_combination e5,
    by linear_combination e6, by linear_combination e7, by linear_combination e8,
    by linear_combination e9, by linear_combination e10, by linear_combination e11⟩

theorem evenSys_coeff_0_0 {c : ℕ → ℕ → K} (h : evenSys c) : c 0 0 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (-17365625510152755762981249869 / 72522135519658712902330470 : K) * e0 +
    (4495476737053615622125771261 / 1395327282725516361757200 : K) * e1 +
    (2868113812467597525362217017 / 239198962752945662015520 : K) * e2 +
    (107281588568051940691192541369 / 986695721355900855814020 : K) * e3 +
    (-1125195947475001543502611121 / 19379545593409949468850 : K) * e4 +
    (46151683867778640774227201875 / 2148804015397295197106088 : K) * e5 +
    (-17975529860291555135796563833 / 5381976661941277395349200 : K) * e6 +
    (-271121568643552621527946126693 / 513081775105068445023290400 : K) * e7 +
    (6639254572524722517868496813 / 794290055691500188930286100 : K) * e8 +
    (-88533941177539820372774416 / 15226785823393531725525 : K) * e9 +
    (-1061638817725702599780067010000 / 13468396596508046681861373 : K) * e10 +
    (58556869428779441972261664 / 42371821291270395690535 : K) * e11

theorem evenSys_coeff_1_0 {c : ℕ → ℕ → K} (h : evenSys c) : c 1 0 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (-27898411835816023022306377453 / 48348090346439141934886980 : K) * e0 +
    (989897707383626516510882437 / 126243897008499099397080 : K) * e1 +
    (18872583848198319978654269629 / 637863900674521765374720 : K) * e2 +
    (104497252656400881307181094803 / 383715002749516999483230 : K) * e3 +
    (-75957635361541040160662137 / 516787882490931985836 : K) * e4 +
    (1265106994738770618033722496875 / 22920576164237815435798272 : K) * e5 +
    (-2045369733560266994181537383 / 224249027580886558139550 : K) * e6 +
    (-3105878094667397881381983942901 / 1733076218132675636523114240 : K) * e7 +
    (153593900591844381232708723 / 7747990178975158069126400 : K) * e8 +
    (-9589107955798444325454258184 / 675054171503779906498275 : K) * e9 +
    (-126080935158081427025554475000 / 641352218881335556279113 : K) * e10 +
    (3451874265073524784718864592 / 805064604534137518120165 : K) * e11

theorem evenSys_coeff_2_0 {c : ℕ → ℕ → K} (h : evenSys c) : c 2 0 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (-732098798237896167403542832 / 4029007528869928494573915 : K) * e0 +
    (13662624157081183933189763 / 5260162375354129141545 : K) * e1 +
    (68576564516614081230188087 / 6644415632026268389320 : K) * e2 +
    (18959039917513797679682157682 / 191857501374758499741615 : K) * e3 +
    (-11757229048604812571427632 / 215328284371221660765 : K) * e4 +
    (5046383290289215289391165625 / 238756001710810577456232 : K) * e5 +
    (-145009897397049252938423941 / 37374837930147759689925 : K) * e6 +
    (-52938355289936932097537806957 / 54158631816646113641347320 : K) * e7 +
    (996665519093913627359212907 / 176508901264777819762285800 : K) * e8 +
    (-1076268438518829324109866496 / 225018057167926635499425 : K) * e9 +
    (-15094149778211374865729600000 / 213784072960445185426371 : K) * e10 +
    (1730650528226863668903146496 / 805064604534137518120165 : K) * e11

theorem evenSys_coeff_3_0 {c : ℕ → ℕ → K} (h : evenSys c) : c 3 0 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (468600629991026501911836466 / 1343002509623309498191305 : K) * e0 +
    (-285165626293554704327451343 / 61368561045798173318025 : K) * e1 +
    (-152928625092310056073629341 / 8859220842701691185760 : K) * e2 +
    (-10117079139632559683694180596 / 63952500458252833247205 : K) * e3 +
    (4378036855727529729072598 / 51268639136005157325 : K) * e4 +
    (-10225714556652479172901346875 / 318341335614414103274976 : K) * e5 +
    (66804315015411571401630112 / 12458279310049253229975 : K) * e6 +
    (20695027058591649481593151801 / 19003028707595127593455200 : K) * e7 +
    (-418326333040730658502089943 / 33620743098052918049959200 : K) * e8 +
    (33039316541641527321055168 / 3947685213472397114025 : K) * e9 +
    (56991240697439804202153800000 / 498829503574372099328199 : K) * e10 +
    (-2071878139618994132745054336 / 805064604534137518120165 : K) * e11

theorem evenSys_coeff_4_0 {c : ℕ → ℕ → K} (h : evenSys c) : c 4 0 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (49506362225979416057263624 / 447667503207769832730435 : K) * e0 +
    (-6281245179150838237752143 / 4091237403053211554535 : K) * e1 +
    (-1097260739088568392619217 / 184567100889618566370 : K) * e2 +
    (-399020093967549553528492268 / 7105833384250314805245 : K) * e3 +
    (737944904334998917772168 / 23925364930135740085 : K) * e4 +
    (-3575721124549556125146250 / 301459598119710325071 : K) * e5 +
    (8861847902654328428210317 / 4152759770016417743325 : K) * e6 +
    (17077076914149274376601415 / 33431254207806242988486 : K) * e7 +
    (-2926314807581166947316676 / 817170839188786202603175 : K) * e8 +
    (6369089284565385574652672 / 2272909668362895308075 : K) * e9 +
    (6691334755725071735687840000 / 166276501191457366442733 : K) * e10 +
    (-921166601411078804541574656 / 805064604534137518120165 : K) * e11

theorem evenSys_coeff_5_0 {c : ℕ → ℕ → K} (h : evenSys c) : c 5 0 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (-1776040823654242495381772 / 21317500152750944415735 : K) * e0 +
    (7508913118610471486175902 / 6818729005088685924225 : K) * e1 +
    (2011454882480554000171373 / 492178935705649510320 : K) * e2 +
    (267867308729382191019916424 / 7105833384250314805245 : K) * e3 +
    (-2449515565599309086852652 / 119626824650678700425 : K) * e4 +
    (19642587727265426071538125 / 2526518536622334152976 : K) * e5 +
    (-372330241891670019935176 / 276850651334427849555 : K) * e6 +
    (-313461951487409300955465737 / 1055723817088618199636400 : K) * e7 +
    (349318826386595721244859 / 113693334148005036883920 : K) * e8 +
    (-104266657051513956511872 / 52635802846298628187 : K) * e9 +
    (-1505508740524513211575120000 / 55425500397152455480911 : K) * e10 +
    (3413045563484078018168064 / 5000401270398369677765 : K) * e11

theorem evenSys_coeff_0_2 {c : ℕ → ℕ → K} (h : evenSys c) : c 0 2 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (-161642291584695436283594456 / 575572504124275499224845 : K) * e0 +
    (5633422288618388442859919 / 1384253256672139247775 : K) * e1 +
    (22592979912987954917971385 / 1328883126405253677864 : K) * e2 +
    (32956251651224129670213212962 / 191857501374758499741615 : K) * e3 +
    (-105403275866685028189226504 / 1076641421856108303825 : K) * e4 +
    (1339008242639483763583255625 / 34108000244401511065176 : K) * e5 +
    (-292073782885920785564368391 / 37374837930147759689925 : K) * e6 +
    (-30024575878114623886602691841 / 14252271530696345695091400 : K) * e7 +
    (1580378630547978763200485957 / 176508901264777819762285800 : K) * e8 +
    (-89810321123513804982973184 / 11843055640417191342075 : K) * e9 +
    (-25868306607164292847965280000 / 213784072960445185426371 : K) * e10 +
    (791242480849660612526592 / 172946209352124064043 : K) * e11

theorem evenSys_coeff_1_2 {c : ℕ → ℕ → K} (h : evenSys c) : c 1 2 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (272492317062020936158119206 / 447667503207769832730435 : K) * e0 +
    (-33251954068493742031555841 / 4091237403053211554535 : K) * e1 +
    (-17780749539848703615413939 / 590614722846779412384 : K) * e2 +
    (-17639285266338400735800050548 / 63952500458252833247205 : K) * e3 +
    (714024087417675198494222 / 4785072986027148017 : K) * e4 +
    (-1993836846307563399981431875 / 35371259512712678141664 : K) * e5 +
    (39676987259629605407171264 / 4152759770016417743325 : K) * e6 +
    (143045277875130896198308620511 / 72211509088861484855129760 : K) * e7 +
    (-5064760798786521628757177921 / 235345201686370426349714400 : K) * e8 +
    (365856016866205780968188864 / 25002006351991848388825 : K) * e9 +
    (33106352471999633985788440000 / 166276501191457366442733 : K) * e10 +
    (-750050166811654678423068288 / 161012920906827503624033 : K) * e11

theorem evenSys_coeff_2_2 {c : ℕ → ℕ → K} (h : evenSys c) : c 2 2 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (13513045156477808924308528 / 21317500152750944415735 : K) * e0 +
    (-20130532028120439023292462 / 2272909668362895308075 : K) * e1 +
    (-1068725179141065060511024 / 30761183481603094395 : K) * e2 +
    (-7048903615752370208922098248 / 21317500152750944415735 : K) * e3 +
    (3110892750736605336362448 / 17089546378668385775 : K) * e4 +
    (-1580457967685276959605625 / 22558201219842269223 : K) * e5 +
    (17288712542945587534113142 / 1384253256672139247775 : K) * e6 +
    (10718479805563085870472430132 / 3761016098378202336204675 : K) * e7 +
    (-7326768389676068599315807 / 350216073938051229687075 : K) * e8 +
    (405706711568181169545002496 / 25002006351991848388825 : K) * e9 +
    (13114093366446898584042560000 / 55425500397152455480911 : K) * e10 +
    (-747365216576352187331091456 / 115009229219162502588595 : K) * e11

theorem evenSys_coeff_3_2 {c : ℕ → ℕ → K} (h : evenSys c) : c 3 2 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (-16864665888559356823473832 / 149222501069256610910145 : K) * e0 +
    (70937706168629036129548 / 51268639136005157325 : K) * e1 +
    (1168656619541982821586029 / 246089467852824755160 : K) * e2 +
    (44310504435057881476790896 / 1015119054892902115035 : K) * e3 +
    (-2902020814584173990644824 / 119626824650678700425 : K) * e4 +
    (84734692927585254691646875 / 8842814878178169535416 : K) * e5 +
    (-2612233764146767347665872 / 1384253256672139247775 : K) * e6 +
    (-5057280351911637178142442923 / 10029376262341872896545800 : K) * e7 +
    (1318286003056716976449703 / 284233335370012592209800 : K) * e8 +
    (-8644549188634427400400128 / 3571715193141692626975 : K) * e9 +
    (-247722902259704938517600000 / 7917928628164636497273 : K) * e10 +
    (2026217811702703314166272 / 1842253099620451986545 : K) * e11

theorem evenSys_coeff_0_4 {c : ℕ → ℕ → K} (h : evenSys c) : c 0 4 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (218909560303360394385199592 / 447667503207769832730435 : K) * e0 +
    (-7384000480939659205286657 / 1076641421856108303825 : K) * e1 +
    (-1007777398696662851507267 / 36913420177923713274 : K) * e2 +
    (-5637258086745413072402179972 / 21317500152750944415735 : K) * e3 +
    (17600419793059777087196936 / 119626824650678700425 : K) * e4 +
    (-190146485223788537880698125 / 3316055579316813575781 : K) * e5 +
    (43834141356200029571705813 / 4152759770016417743325 : K) * e6 +
    (991299156331578248768904731 / 395896431408231824863650 : K) * e7 +
    (-39850363584496938261618637 / 2451512517566358607809525 : K) * e8 +
    (16588578717575784234497792 / 1315895071157465704675 : K) * e9 +
    (31314914799708459692722720000 / 166276501191457366442733 : K) * e10 +
    (-47906479636197122378893824 / 8474364258254079138107 : K) * e11

theorem evenSys_coeff_1_4 {c : ℕ → ℕ → K} (h : evenSys c) : c 1 4 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  linear_combination (-3816228754959324668774228 / 149222501069256610910145 : K) * e0 +
    (1378063072197169909914782 / 6818729005088685924225 : K) * e1 +
    (17261980143303912697417 / 98435787141129902064 : K) * e2 +
    (-383214628955103159231352 / 7105833384250314805245 : K) * e3 +
    (-19281891974219603772972 / 119626824650678700425 : K) * e4 +
    (5465872185507822831326875 / 17685629756356339070832 : K) * e5 +
    (-340073536185358286786792 / 1384253256672139247775 : K) * e6 +
    (-2714458610359300574746768043 / 20058752524683745793091600 : K) * e7 +
    (19340531681814444224522753 / 13074733427020579241650800 : K) * e8 +
    (-6786065583582610942836096 / 25002006351991848388825 : K) * e9 +
    (-2769230178634265158480000 / 55425500397152455480911 : K) * e10 +
    (41069658395791974093725952 / 161012920906827503624033 : K) * e11

/-- The linear system of the odd parts at the twelve points. -/
def oddSys (c : ℕ → ℕ → K) : Prop :=
    (1 : K) * c 0 1 + (139 / 144 : K) * c 1 1 + (19321 / 20736 : K) * c 2 1 +
      (2685619 / 2985984 : K) * c 3 1 + (373301041 / 429981696 : K) * c 4 1 +
      (12167 / 20736 : K) * c 0 3 + (1691213 / 2985984 : K) * c 1 3 +
      (235078607 / 429981696 : K) * c 2 3 + (148035889 / 429981696 : K) * c 0 5 = 0 ∧
    (1 : K) * c 0 1 + (1 / 2 : K) * c 1 1 + (1 / 4 : K) * c 2 1 + (1 / 8 : K) * c 3 1 +
      (1 / 16 : K) * c 4 1 + (8 / 9 : K) * c 0 3 + (4 / 9 : K) * c 1 3 +
      (2 / 9 : K) * c 2 3 + (64 / 81 : K) * c 0 5 = 0 ∧
    (1 : K) * c 0 1 + (-7 / 36 : K) * c 1 1 + (49 / 1296 : K) * c 2 1 +
      (-343 / 46656 : K) * c 3 1 + (2401 / 1679616 : K) * c 4 1 +
      (1331 / 1296 : K) * c 0 3 + (-9317 / 46656 : K) * c 1 3 +
      (65219 / 1679616 : K) * c 2 3 + (1771561 / 1679616 : K) * c 0 5 = 0 ∧
    (1 : K) * c 0 1 + (-2 / 3 : K) * c 1 1 + (4 / 9 : K) * c 2 1 + (-8 / 27 : K) * c 3 1 +
      (16 / 81 : K) * c 4 1 + (3 / 4 : K) * c 0 3 + (-1 / 2 : K) * c 1 3 +
      (1 / 3 : K) * c 2 3 + (9 / 16 : K) * c 0 5 = 0 ∧
    (1 : K) * c 0 1 + (-359 / 432 : K) * c 1 1 + (128881 / 186624 : K) * c 2 1 +
      (-46268279 / 80621568 : K) * c 3 1 + (16610312161 / 34828517376 : K) * c 4 1 +
      (103823 / 186624 : K) * c 0 3 + (-37272457 / 80621568 : K) * c 1 3 +
      (13380812063 / 34828517376 : K) * c 2 3 + (10779215329 / 34828517376 : K) * c 0 5 = 0 ∧
    (1 : K) * c 0 1 + (-19 / 20 : K) * c 1 1 + (361 / 400 : K) * c 2 1 +
      (-6859 / 8000 : K) * c 3 1 + (130321 / 160000 : K) * c 4 1 +
      (1331 / 3600 : K) * c 0 3 + (-25289 / 72000 : K) * c 1 3 +
      (480491 / 1440000 : K) * c 2 3 + (1771561 / 12960000 : K) * c 0 5 = 0 ∧
    (1 : K) * c 0 1 + (-19 / 18 : K) * c 1 1 + (361 / 324 : K) * c 2 1 +
      (-6859 / 5832 : K) * c 3 1 + (130321 / 104976 : K) * c 4 1 + (8 / 81 : K) * c 0 3 +
      (-76 / 729 : K) * c 1 3 + (722 / 6561 : K) * c 2 3 + (64 / 6561 : K) * c 0 5 = 0 ∧
    (1 : K) * c 0 1 + (-83 / 84 : K) * c 1 1 + (6889 / 7056 : K) * c 2 1 +
      (-571787 / 592704 : K) * c 3 1 + (47458321 / 49787136 : K) * c 4 1 +
      (3 / 784 : K) * c 0 3 + (-83 / 21952 : K) * c 1 3 + (6889 / 1843968 : K) * c 2 3 +
      (9 / 614656 : K) * c 0 5 = 0 ∧
    (1 : K) * c 0 1 + (19 / 12 : K) * c 1 1 + (361 / 144 : K) * c 2 1 +
      (6859 / 1728 : K) * c 3 1 + (130321 / 20736 : K) * c 4 1 + (3 / 16 : K) * c 0 3 +
      (19 / 64 : K) * c 1 3 + (361 / 768 : K) * c 2 3 + (9 / 256 : K) * c 0 5 = 0

theorem oddSys_of (c : ℕ → ℕ → K)
    (e0 : oddPart c (139 / 144) (12167 / 20736) = 0)
    (e1 : oddPart c (1 / 2) (8 / 9) = 0)
    (e2 : oddPart c (-7 / 36) (1331 / 1296) = 0)
    (e3 : oddPart c (-2 / 3) (3 / 4) = 0)
    (e4 : oddPart c (-359 / 432) (103823 / 186624) = 0)
    (e5 : oddPart c (-19 / 20) (1331 / 3600) = 0)
    (e6 : oddPart c (-19 / 18) (8 / 81) = 0)
    (e7 : oddPart c (-83 / 84) (3 / 784) = 0)
    (e8 : oddPart c (19 / 12) (3 / 16) = 0) :
    oddSys c := by
  unfold oddPart at *
  unfold oddSys
  exact ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2,
    by linear_combination e3, by linear_combination e4, by linear_combination e5,
    by linear_combination e6, by linear_combination e7, by linear_combination e8⟩

theorem oddSys_coeff_0_1 {c : ℕ → ℕ → K} (h : oddSys c) : c 0 1 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  linear_combination (-4920673230896128 / 886853359164465 : K) * e0 +
    (53073260413889587 / 2764218262330800 : K) * e1 +
    (-667575581179553 / 8934846908544 : K) * e2 +
    (1620731969746617361 / 3731694654146580 : K) * e3 +
    (-4097388413945856 / 4976730410575 : K) * e4 +
    (3509389666091078125 / 6191848907620992 : K) * e5 +
    (-2461736453357171 / 16752837953520 : K) * e6 +
    (203125535977573908167 / 6567782591297980800 : K) * e7 +
    (22758741280535011 / 75990872957166720 : K) * e8

theorem oddSys_coeff_1_1 {c : ℕ → ℕ → K} (h : oddSys c) : c 1 1 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  linear_combination (92161935753472 / 42231112341165 : K) * e0 +
    (37881869418727 / 11517576093045 : K) * e1 +
    (-29178248566561 / 744570575712 : K) * e2 +
    (92720358602225768 / 310974554512215 : K) * e3 +
    (-609928118237952 / 995346082115 : K) * e4 +
    (32961746173176875 / 73712486995488 : K) * e5 +
    (-42251027346811 / 349017457365 : K) * e6 +
    (2511370597835863211 / 109463043188299680 : K) * e7 +
    (-4533849376528141 / 6332572746430560 : K) * e8

theorem oddSys_coeff_2_1 {c : ℕ → ℕ → K} (h : oddSys c) : c 2 1 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  linear_combination (510375786242272 / 32846420709795 : K) * e0 +
    (-241867803098269 / 6398653385025 : K) * e1 +
    (2207294911895 / 20682515992 : K) * e2 +
    (-17437432451322766 / 34552728279135 : K) * e3 +
    (4343225384094624 / 4976730410575 : K) * e4 +
    (-7908880843984375 / 14332983582456 : K) * e5 +
    (964314724471 / 7755943497 : K) * e6 +
    (-355520749363568369 / 15203200442819400 : K) * e7 +
    (-58335738663077 / 35180959702392 : K) * e8

theorem oddSys_coeff_3_1 {c : ℕ → ℕ → K} (h : oddSys c) : c 3 1 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  linear_combination (9638112051328 / 4692345815685 : K) * e0 +
    (-53024228526964 / 6398653385025 : K) * e1 +
    (696921971213 / 20682515992 : K) * e2 +
    (-6722921228391328 / 34552728279135 : K) * e3 +
    (1815730320703104 / 4976730410575 : K) * e4 +
    (-505526744809375 / 2047569083208 : K) * e5 +
    (2283812753108 / 38779717485 : K) * e6 +
    (-149154819814542059 / 15203200442819400 : K) * e7 +
    (12747116050457 / 175904798511960 : K) * e8

theorem oddSys_coeff_4_1 {c : ℕ → ℕ → K} (h : oddSys c) : c 4 1 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  linear_combination (-63304561130368 / 10948806903265 : K) * e0 +
    (29155145403481 / 2132884461675 : K) * e1 +
    (-778590919761 / 20682515992 : K) * e2 +
    (2006436711212644 / 11517576093045 : K) * e3 +
    (-1479437030982528 / 4976730410575 : K) * e4 +
    (883034841799375 / 4777661194152 : K) * e5 +
    (-506057388977 / 12926572495 : K) * e6 +
    (32566717245884381 / 5067733480939800 : K) * e7 +
    (42120028366177 / 58634932837320 : K) * e8

theorem oddSys_coeff_0_3 {c : ℕ → ℕ → K} (h : oddSys c) : c 0 3 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  linear_combination (2994404105891488 / 98539262129385 : K) * e0 +
    (-1576229291529529 / 19195960155075 : K) * e1 +
    (3828306756719 / 15511886994 : K) * e2 +
    (-114988352493807274 / 103658184837405 : K) * e3 +
    (9049406896011168 / 4976730410575 : K) * e4 +
    (-5762994074695625 / 5374868843421 : K) * e5 +
    (23771401990931 / 116339152455 : K) * e6 +
    (-380017757724984911 / 11402400332114550 : K) * e7 +
    (-191545359146672 / 65964299441985 : K) * e8

theorem oddSys_coeff_1_3 {c : ℕ → ℕ → K} (h : oddSys c) : c 1 3 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  linear_combination (-1832815966592 / 597207649269 : K) * e0 +
    (-85414870268 / 581695762275 : K) * e1 +
    (707167115357 / 20682515992 : K) * e2 +
    (-177096963035488 / 628231423257 : K) * e3 +
    (265751131229568 / 452430037325 : K) * e4 +
    (-565362786966875 / 1302998507496 : K) * e5 +
    (4642795729844 / 38779717485 : K) * e6 +
    (-31901286307492273 / 1382109131165400 : K) * e7 +
    (138749102334761 / 175904798511960 : K) * e8

theorem oddSys_coeff_2_3 {c : ℕ → ℕ → K} (h : oddSys c) : c 2 3 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  linear_combination (-293877910431488 / 10948806903265 : K) * e0 +
    (138968327575226 / 2132884461675 : K) * e1 +
    (-1727286119547 / 10341257996 : K) * e2 +
    (7463736045026504 / 11517576093045 : K) * e3 +
    (-4816312703923968 / 4976730410575 : K) * e4 +
    (1214604542063125 / 2388830597076 : K) * e5 +
    (-894214927882 / 12926572495 : K) * e6 +
    (15645306945761423 / 2533866740469900 : K) * e7 +
    (87994608308491 / 29317466418660 : K) * e8

theorem oddSys_coeff_0_5 {c : ℕ → ℕ → K} (h : oddSys c) : c 0 5 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  linear_combination (-7524578852480 / 312823054379 : K) * e0 +
    (26110051756973 / 426576892335 : K) * e1 +
    (-3447025840293 / 20682515992 : K) * e2 +
    (1526296808578580 / 2303515218609 : K) * e3 +
    (-27995280704640 / 28438459489 : K) * e4 +
    (345379371578125 / 682523027736 : K) * e5 +
    (-157016878405 / 2585314499 : K) * e6 +
    (3570108403816717 / 1013546696187960 : K) * e7 +
    (4203775475015 / 1675283795352 : K) * e8

/-- A polynomial of total degree at most `5` that vanishes on the curve is zero. -/
theorem eq_zero_of_totalDegree_le {A : MvPolynomial (Fin 2) K} (hA : A.totalDegree ≤ 5)
    (h : ∀ φ, eval ![(x φ : K), (y φ : K)] A = 0) : A = 0 := by
  obtain ⟨e0, o0⟩ := even_odd_eq_zero hA h (1 / 2) (139 / 144) (12167 / 20736)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e1, o1⟩ := even_odd_eq_zero hA h (2 / 3) (1 / 2) (8 / 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e2, o2⟩ := even_odd_eq_zero hA h (1) (-7 / 36) (1331 / 1296)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e3, o3⟩ := even_odd_eq_zero hA h (4 / 3) (-2 / 3) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e4, o4⟩ := even_odd_eq_zero hA h (3 / 2) (-359 / 432) (103823 / 186624)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e5, o5⟩ := even_odd_eq_zero hA h (5 / 3) (-19 / 20) (1331 / 3600)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e6, o6⟩ := even_odd_eq_zero hA h (2) (-19 / 18) (8 / 81)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e7, o7⟩ := even_odd_eq_zero hA h (7 / 3) (-83 / 84) (3 / 784)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e8, o8⟩ := even_odd_eq_zero hA h (1 / 3) (19 / 12) (3 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e9, -⟩ := even_odd_eq_zero hA h (3 / 4) (521 / 1728) (2924207 / 2985984)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e10, -⟩ := even_odd_eq_zero hA h (5 / 4) (-1633 / 2880) (6967871 / 8294400)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e11, -⟩ := even_odd_eq_zero hA h (9 / 4) (-5293 / 5184) (357911 / 26873856)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 o0 o1 o2 o3 o4 o5 o6 o7 o8
  have hE := evenSys_of _ e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hO := oddSys_of _ o0 o1 o2 o3 o4 o5 o6 o7 o8
  have := evenSys_coeff_0_0 hE
  have := evenSys_coeff_1_0 hE
  have := evenSys_coeff_2_0 hE
  have := evenSys_coeff_3_0 hE
  have := evenSys_coeff_4_0 hE
  have := evenSys_coeff_5_0 hE
  have := evenSys_coeff_0_2 hE
  have := evenSys_coeff_1_2 hE
  have := evenSys_coeff_2_2 hE
  have := evenSys_coeff_3_2 hE
  have := evenSys_coeff_0_4 hE
  have := evenSys_coeff_1_4 hE
  have := oddSys_coeff_0_1 hO
  have := oddSys_coeff_1_1 hO
  have := oddSys_coeff_2_1 hO
  have := oddSys_coeff_3_1 hO
  have := oddSys_coeff_4_1 hO
  have := oddSys_coeff_0_3 hO
  have := oddSys_coeff_1_3 hO
  have := oddSys_coeff_2_3 hO
  have := oddSys_coeff_0_5 hO
  have hz := coeffXY_eq_zero hA
  ext d
  rw [← single_add_single_eq d]
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
  change coeffXY A (d 0) (d 1) = 0
  generalize d 0 = i
  generalize d 1 = j
  by_cases hd : 5 < i + j
  · exact hz i j hd
  · have hi : i ≤ 5 := by omega
    have hj : j ≤ 5 := by omega
    interval_cases i <;> interval_cases j <;> first | assumption | exact hz _ _ (by norm_num)

theorem analyticAt_x (φ : ℝ) : AnalyticAt ℝ x φ := by
  have := (v_pos φ).ne'
  unfold x v at *
  fun_prop (disch := assumption)

theorem analyticAt_y (φ : ℝ) : AnalyticAt ℝ y φ := by
  have := (v_pos φ).ne'
  unfold y v at *
  fun_prop (disch := assumption)

theorem analyticAt_eval (A : MvPolynomial (Fin 2) K) (φ : ℝ) :
    AnalyticAt ℝ (fun φ => eval ![(x φ : K), (y φ : K)] A) φ := by
  have hf : ∀ i, AnalyticAt ℝ (fun φ => ![(x φ : K), (y φ : K)] i) φ := by
    intro i
    fin_cases i
    · exact (RCLike.ofRealCLM (K := K)).analyticAt _ |>.comp (analyticAt_x φ)
    · exact (RCLike.ofRealCLM (K := K)).analyticAt _ |>.comp (analyticAt_y φ)
  simpa [coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := K) hf A

/-- The sextic, with coefficients in `K`. -/
theorem eval_map_P (φ : ℝ) : eval ![(x φ : K), (y φ : K)] (map (algebraMap ℝ K) P) = 0 := by
  have e : ![(x φ : K), (y φ : K)] = algebraMap ℝ K ∘ ![x φ, y φ] := by
    ext i; fin_cases i <;> rfl
  rw [e, eval_map]
  change eval₂ _ _ _ = _
  have h := eval₂_comp_left (algebraMap ℝ K) (RingHom.id ℝ) ![x φ, y φ] P
  rw [RingHom.comp_id] at h
  rw [← h]
  change algebraMap ℝ K (eval ![x φ, y φ] P) = 0
  rw [eval_P, map_zero]

/-- If `f g = 0` with `f`, `g` analytic on `ℝ`, then `f = 0` or `g = 0`. -/
theorem eq_zero_or_eq_zero_of_analytic {f g : ℝ → K} (hf : ∀ φ, AnalyticAt ℝ f φ)
    (hg : ∀ φ, AnalyticAt ℝ g φ) (h : ∀ φ, f φ * g φ = 0) : (∀ φ, f φ = 0) ∨ ∀ φ, g φ = 0 := by
  by_contra! hc
  obtain ⟨⟨φ₀, hφ₀⟩, _⟩ := hc
  have hev : g =ᶠ[nhds φ₀] 0 := by
    filter_upwards [(hf φ₀).continuousAt.eventually_ne hφ₀] with φ hφ
    exact (mul_eq_zero.1 (h φ)).resolve_left hφ
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun φ _ => hg φ)
    isPreconnected_univ (Set.mem_univ φ₀) hev
  exact ‹∃ φ, g φ ≠ 0›.elim fun φ hφ => hφ (this (Set.mem_univ φ))

/-- The sextic is irreducible over `K = ℝ` or `K = ℂ`. -/
theorem irreducible_map_P : Irreducible (map (algebraMap ℝ K) P) := by
  set Q := map (algebraMap ℝ K) P
  have hQ : Q.totalDegree ≤ 6 :=
    (Finset.sup_mono (support_map_subset _ _)).trans totalDegree_P_le
  have unit_of (B : MvPolynomial (Fin 2) K) (hB : B ≠ 0) (h0 : B.totalDegree = 0) :
      IsUnit B := by
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0] at hB ⊢
    exact isUnit_iff_eq_C_of_isReduced.2
      ⟨_, isUnit_iff_ne_zero.2 fun h => hB (by rw [h, map_zero]), rfl⟩
  have hev : ∀ φ, eval ![(x φ : K), (y φ : K)] Q = 0 := eval_map_P
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨r, hr, hQr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have := hev 0
    rw [hQr, eval_C] at this
    exact hr.ne_zero this
  have hQ0 : Q ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℝ K).injective).ne P_ne_zero
  have hA : A ≠ 0 := by rintro rfl; exact hQ0 (by rw [hAB, zero_mul])
  have hB : B ≠ 0 := by rintro rfl; exact hQ0 (by rw [hAB, mul_zero])
  have hdeg := totalDegree_mul_of_isDomain hA hB
  rw [← hAB] at hdeg
  rcases eq_zero_or_eq_zero_of_analytic (analyticAt_eval A) (analyticAt_eval B)
    (fun φ => by rw [← map_mul, ← hAB]; exact hev φ) with h | h
  · right
    by_cases hd : A.totalDegree ≤ 5
    · exact absurd (eq_zero_of_totalDegree_le hd h) hA
    · exact unit_of B hB (by omega)
  · left
    by_cases hd : B.totalDegree ≤ 5
    · exact absurd (eq_zero_of_totalDegree_le hd h) hB
    · exact unit_of A hA (by omega)

end Irreducible

/-- **The sextic of the counterexample to Theorem III (p. 88) is irreducible over `ℝ`**: the
curve is a line of the sixth order, not made of lines of lower orders. -/
@[euler "E590, 88"]
theorem irreducible_P : Irreducible P := by
  have := irreducible_map_P (K := ℝ)
  rwa [Algebra.algebraMap_self, map_id] at this

/-- **The sextic of p. 88 is absolutely irreducible**: it is irreducible over `ℂ`. -/
@[euler "E590, 88"]
theorem irreducible_P_complex : Irreducible (map (algebraMap ℝ ℂ) P) :=
  irreducible_map_P

/-- The same sextic, with rational coefficients. -/
noncomputable def P_rat : MvPolynomial (Fin 2) ℚ :=
  let x : MvPolynomial (Fin 2) ℚ := X 0
  let y : MvPolynomial (Fin 2) ℚ := X 1
  46656 * x ^ 6 - 233280 * x ^ 5 + 139968 * x ^ 4 * y ^ 2 + 66096 * x ^ 4
    - 466560 * x ^ 3 * y ^ 2 + 859680 * x ^ 3 + 139968 * x ^ 2 * y ^ 4
    + 1003104 * x ^ 2 * y ^ 2 - 152388 * x ^ 2 - 233280 * x * y ^ 4 + 1495584 * x * y ^ 2
    - 1240020 * x + 46656 * y ^ 6 + 937008 * y ^ 4 - 480708 * y ^ 2 - 571787

theorem map_P_rat : map (algebraMap ℚ ℝ) P_rat = P := by
  simp [P_rat, P]

/-- A rational polynomial whose image in `ℝ[x, y]` is a unit is a unit. -/
theorem isUnit_of_isUnit_map {A : MvPolynomial (Fin 2) ℚ} (hA : A ≠ 0)
    (h : IsUnit (map (algebraMap ℚ ℝ) A)) : IsUnit A := by
  have hd : (map (algebraMap ℚ ℝ) A).totalDegree = A.totalDegree := by
    simp only [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [isUnit_iff_totalDegree_of_isReduced, hd] at h
  rw [isUnit_iff_totalDegree_of_isReduced]
  refine ⟨isUnit_iff_ne_zero.2 fun h0 => hA ?_, h.2⟩
  rw [totalDegree_eq_zero_iff_eq_C.1 h.2, h0, map_zero]

/-- **The sextic of p. 88 is irreducible over `ℚ`.** -/
@[euler "E590, 88"]
theorem irreducible_P_rat : Irreducible P_rat := by
  have hP : Irreducible (map (algebraMap ℚ ℝ) P_rat) := map_P_rat ▸ irreducible_P
  refine ⟨fun hu => hP.not_isUnit (hu.map _), fun A B hAB => ?_⟩
  have hA : A ≠ 0 := by rintro rfl; exact hP.ne_zero (by rw [hAB, zero_mul, map_zero])
  have hB : B ≠ 0 := by rintro rfl; exact hP.ne_zero (by rw [hAB, mul_zero, map_zero])
  rw [hAB, map_mul] at hP
  exact (hP.isUnit_or_isUnit rfl).imp (isUnit_of_isUnit_map hA) (isUnit_of_isUnit_map hB)

end Euler.E590
