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
# Euler, E730: triangles cut in four equal parts by two perpendicular lines (§§ 2, 5–10, 64)

Leonhard Euler, "Solutio completa problematis de quadrisectione trianguli per duas rectas inter se
normales", Mémoires de l'Académie Impériale des Sciences de St. Pétersbourg 1 (written 1779,
printed 1809), pp. 49–87.

**What the pages state.** The two lines stand on the side `AB`, at `X` and `Y`. With `a`, `b` the
cotangents of the angles `α`, `β` at `A` and `B`, `t` the tangent of the angle `YXO`, and the area
of the triangle as unit, § 9 finds `AB = √(2(a+b))`, `AX = √(a+1/t)`, `BY = √(b+t)`,
`XY = √((1+tt)/(2t))` and the equation

  `√(a + 1/t) + √(b + t) = √(2(a+b)) + √((1+tt)/(2t))`,

where `AX` and `BY` are at most `AB` and at least `XY`. Most triangles that can be cut so have `β`
between `β' = 180° - 2α` and `β'' = 90° - α/2`. § 64 says that the exceptions occur only for `α`
between 58° 41' 22'' and 62° 37' 15'', that is `tan² α` between `473/175` and
`175 · 473/149²`.

**What is proved.**

* `isQuadrisection`: a solution of the equation does cut the triangle, points, segments, right angle
  and areas included.
* `sol_of_isQuadrisection`: the converse (§§ 4–9). Every quadrisection standing on `AB`, in the
  sense of `IsQuadrisection` and with the triangle placed as in `isQuadrisection` (area `1`,
  `A = (0, 0)`, `B = (c, 0)`, `C = (2a/c, 2/c)`), comes from a solution `t > 0` of the equation
  with all its conditions (`Sol a b t`). Moreover `AX = √(a + 1/t)`, `BY = √(b + t)`,
  `XY = √((1+tt)/(2t))`, `AB = √(2(a+b))`, the seven points are exactly those of
  `isQuadrisection`, and `t` is the tangent of the angle `YXO`. The sign of `t` is not assumed:
  `t > 0` follows from the quarter `YXO` having the orientation of `ABC`.
* `Sol.b₂_le`, `angle_mem_of_not_acute`: if `α` is right or obtuse, every quadrisection from
  `AB` has `β' = 180° - 2α < β ≤ β'' = 90° - α/2`. So there are no exceptions.
* `exceptional_angle_iff`: § 64 corrected, in angles and for every `α` in `(0°, 180°)`. There is
  a `β` that can be cut from `AB` and is not between `β'` and `β''` if and only if `α` is acute and
  `(√2 - 1)/2 < cot² α < √2 - 1`.
* `exceptional_iff_of_nonpos`: for `α` right or obtuse, `Exceptional` (written with cotangents for
  an acute `α`) only says `β ≠ β''`. This is why `exceptional_iff` keeps `0 < a`, and
  `exceptional_angle_iff` is the form that holds for every `α`.
* `isosceles`: the triangle of § 2, with base angles of tangent `16/9`, is cut from its base.
* `counterexample`: § 64 is false; an explicit triangle with rational cotangents is an exception,
  and its `α` (57° 50') is below Euler's limit.
* `exceptional_iff`: the right range. An acute `α` has an exceptional `β` if and only if
  `(√2 - 1)/2 < cot² α < √2 - 1`, that is `1 + √2 < tan² α < 2 + 2√2`: from 57° 14' 6'' to
  65° 31' 49''.

**The slip.** Euler takes the solution with `AX = BY` for the one that gives the greatest `β`.

**Limits.** The converse `sol_of_isQuadrisection` is stated for the triangle in the normal
position of `isQuadrisection` (area `1`, `AB` on the first axis). A general triangle is not moved
and scaled to that position here. The lines stand on `AB` with `Y` between `A` and `X`, as in the
definition `IsQuadrisection` (its signed area condition on `YXO` fixes this order). The case of
equality `β = β''` for a right or obtuse `α` (which happens exactly when `AX = XY`) is not
formalised.
-/

open Real Set

namespace Euler.E730

/-- The equation of **§ 9** with its conditions: `AX`, `BY` are at most `AB`, at least `XY`. -/
structure Sol (a b t : ℝ) : Prop where
  t_pos : 0 < t
  sum_pos : 0 < a + b
  eq : √(a + 1 / t) + √(b + t) = √(2 * (a + b)) + √((1 + t * t) / (2 * t))
  x_le : √(a + 1 / t) ≤ √(2 * (a + b))
  y_le : √(b + t) ≤ √(2 * (a + b))
  le_x : √((1 + t * t) / (2 * t)) ≤ √(a + 1 / t)
  le_y : √((1 + t * t) / (2 * t)) ≤ √(b + t)

/-- `cot β' = cot (180° - 2α)` (**§ 48**). -/
noncomputable def b₁ (a : ℝ) : ℝ := (1 - a ^ 2) / (2 * a)

/-- `cot β'' = cot (90° - α/2)` (**§ 48**). -/
noncomputable def b₂ (a : ℝ) : ℝ := √(1 + a ^ 2) - a

/-- An exceptional case of **§ 64**: the triangle can be cut from `AB`, and `β` is not between
`β'` and `β''`. -/
def Exceptional (a b : ℝ) : Prop := (∃ t, Sol a b t) ∧ b ∉ uIcc (b₁ a) (b₂ a)

@[euler "E730, 64"]
theorem b₁_eq_cot {α : ℝ} (hs : sin α ≠ 0) (hc : cos α ≠ 0) :
    b₁ (cos α / sin α) = cos (π - 2 * α) / sin (π - 2 * α) := by
  rw [cos_pi_sub, sin_pi_sub, cos_two_mul, sin_two_mul, b₁]
  field_simp
  linear_combination sin_sq_add_cos_sq α

@[euler "E730, 64"]
theorem b₂_eq_cot {α : ℝ} (h0 : 0 < α) (h1 : α < π) :
    b₂ (cos α / sin α) = cos (π / 2 - α / 2) / sin (π / 2 - α / 2) := by
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 h1
  have hc : 0 < cos (α / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : 1 + (cos α / sin α) ^ 2 = (1 / sin α) ^ 2 := by
    field_simp; linear_combination sin_sq_add_cos_sq α
  rw [b₂, e, sqrt_sq (by positivity), cos_pi_div_two_sub, sin_pi_div_two_sub]
  have h2 : sin α = 2 * sin (α / 2) * cos (α / 2) := by rw [← sin_two_mul]; ring_nf
  have h3 : cos α = 1 - 2 * sin (α / 2) ^ 2 := by
    have := cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at this
    linear_combination this + 2 * sin_sq_add_cos_sq (α / 2)
  have hs2 : sin (α / 2) ≠ 0 := fun h ↦ by rw [h2, h] at hs; simp at hs
  rw [h3, h2]
  field_simp
  ring

/-! ### The solutions by one parameter -/

/-- `m = AX/XY`, as a function of `d = m - n`. -/
noncomputable def mm (d : ℝ) : ℝ := (5 + 2 * d - d ^ 2) / 4

theorem mm_sq (d : ℝ) :
    (mm d + mm (-d) - 1) ^ 2 = 2 * (mm d ^ 2 + mm (-d) ^ 2 - 2) := by
  simp only [mm]; ring

/-- **§ 10**: from `d` and `t`, a solution. -/
theorem sol_of {a b t d : ℝ} (ht : 0 < t) (h1 : 1 ≤ mm d) (h2 : 1 ≤ mm (-d))
    (hab : 1 < mm d ∨ 1 < mm (-d))
    (ha : a = mm d ^ 2 * ((1 + t * t) / (2 * t)) - 1 / t)
    (hb : b = mm (-d) ^ 2 * ((1 + t * t) / (2 * t)) - t) : Sol a b t := by
  have hs : 0 < (1 + t * t) / (2 * t) := by positivity
  set S := (1 + t * t) / (2 * t) with hS
  have hst : 1 / t + t = 2 * S := by rw [hS]; field_simp
  have hx : √(a + 1 / t) = mm d * √S := by
    rw [ha, sub_add_cancel, sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]
  have hy : √(b + t) = mm (-d) * √S := by
    rw [hb, sub_add_cancel, sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]
  have hsum : 2 * (a + b) = (mm d + mm (-d) - 1) ^ 2 * S := by
    rw [mm_sq]; linear_combination 2 * ha + 2 * hb - 2 * hst
  have hc : √(2 * (a + b)) = (mm d + mm (-d) - 1) * √S := by
    rw [hsum, sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]
  have hs' : 0 < √S := sqrt_pos.2 hs
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < (mm d + mm (-d) - 1) ^ 2 * S :=
      mul_pos (pow_pos (by rcases hab with h | h <;> linarith) 2) hs
    linarith
  · rw [hx, hy, hc]; ring
  · rw [hx, hc]; nlinarith
  · rw [hy, hc]; nlinarith
  · rw [hx]; nlinarith
  · rw [hy]; nlinarith

/-- **§ 10**: every solution is of this form. -/
theorem Sol.exists_d {a b t : ℝ} (h : Sol a b t) : ∃ d, 1 ≤ mm d ∧ 1 ≤ mm (-d) ∧
    a = mm d ^ 2 * ((1 + t * t) / (2 * t)) - 1 / t ∧
    b = mm (-d) ^ 2 * ((1 + t * t) / (2 * t)) - t := by
  obtain ⟨ht, hab, he, -, -, h3, h4⟩ := h
  have hs : 0 < (1 + t * t) / (2 * t) := by positivity
  set S := (1 + t * t) / (2 * t) with hS
  have hst : 1 / t + t = 2 * S := by rw [hS]; field_simp
  have hs' : 0 < √S := sqrt_pos.2 hs
  have hS2 : √S ^ 2 = S := sq_sqrt hs.le
  have hx2 : √(a + 1 / t) ^ 2 = a + 1 / t := sq_sqrt (sqrt_pos.1 (hs'.trans_le h3)).le
  have hy2 : √(b + t) ^ 2 = b + t := sq_sqrt (sqrt_pos.1 (hs'.trans_le h4)).le
  have hc2 : √(2 * (a + b)) ^ 2 = 2 * (a + b) := sq_sqrt (by linarith)
  obtain ⟨m, hm⟩ : ∃ m, √(a + 1 / t) = m * √S := ⟨_, (div_mul_cancel₀ _ hs'.ne').symm⟩
  obtain ⟨n, hn⟩ : ∃ n, √(b + t) = n * √S := ⟨_, (div_mul_cancel₀ _ hs'.ne').symm⟩
  rw [hm] at h3 hx2 he
  rw [hn] at h4 hy2 he
  have hm1 : 1 ≤ m := by nlinarith
  have hn1 : 1 ≤ n := by nlinarith
  rw [mul_pow, hS2] at hx2 hy2
  have hc : √(2 * (a + b)) = (m + n - 1) * √S := by linear_combination -he
  rw [hc, mul_pow, hS2] at hc2
  have key : (m + n - 1) ^ 2 = 2 * (m ^ 2 + n ^ 2 - 2) :=
    mul_right_cancel₀ hs.ne' (by linear_combination hc2 - 2 * hx2 - 2 * hy2 - 2 * hst)
  have e1 : mm (m - n) = m := by simp only [mm]; linear_combination (1 / 4) * key
  have e2 : mm (-(m - n)) = n := by simp only [mm]; linear_combination (1 / 4) * key
  exact ⟨m - n, by rwa [e1], by rwa [e2], by rw [e1]; linarith, by rw [e2]; linarith⟩

/-! ### The range of the exceptions -/

/-- The two polynomials `D`, `K` in `d` that carry the computation. -/
noncomputable def D (d : ℝ) : ℝ := 11 + 2 * d - 3 * d ^ 2

noncomputable def K (d : ℝ) : ℝ := 3 * d ^ 4 + 4 * d ^ 3 - 18 * d ^ 2 - 20 * d + 43

noncomputable def N (d : ℝ) : ℝ := 9 - 2 * d - d ^ 2

/-- The number `√2 - 1`. -/
noncomputable def r : ℝ := √2 - 1

theorem r_sq : r ^ 2 = 1 - 2 * r := by
  have := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [r]; linear_combination this

theorem r_gt : 0.4142 < r := by
  have : 1.4142 < √2 := lt_sqrt_of_sq_lt (by norm_num)
  rw [r]; linarith

theorem r_lt : r < 0.4143 := by
  have : √2 < 1.4143 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [r]; linarith

theorem le_r {d : ℝ} (h : 0 ≤ 1 - 2 * d - d ^ 2) : d ≤ r := by
  have := r_sq; have := r_gt; nlinarith

/-- The inequality in one variable on which the range rests; it is an equality at `d = √2 - 1`. -/
theorem core {d : ℝ} (h1 : -r ≤ d) (h2 : d ≤ r) :
    16 * mm d ^ 2 * (7 - 6 * d + d ^ 2) ≤ r * D d * K d := by
  have g := r_gt; have l := r_lt
  have hR : 0 ≤ (9 * r + 1) * d ^ 5 - (11 * r + 1) * d ^ 4 + (14 - 74 * r) * d ^ 3 +
      (94 * r - 46) * d ^ 2 + (133 * r - 43) * d + (123 - 175 * r) := by
    have a1 : |d| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : d ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 a1]
    have a3 := abs_le.1 (show |d ^ 3| ≤ 1 / 8 by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg d) a1 3).trans (by norm_num))
    have a5 := abs_le.1 (show |d ^ 5| ≤ 1 / 32 by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg d) a1 5).trans (by norm_num))
    have a4 : d ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg d]
    nlinarith [sq_nonneg d, sq_nonneg (d ^ 2), abs_le.1 a1]
  have e : r * D d * K d - 16 * mm d ^ 2 * (7 - 6 * d + d ^ 2) =
      (r - d) * ((9 * r + 1) * d ^ 5 - (11 * r + 1) * d ^ 4 + (14 - 74 * r) * d ^ 3 +
      (94 * r - 46) * d ^ 2 + (133 * r - 43) * d + (123 - 175 * r)) := by
    simp only [D, K, mm]
    linear_combination (-9 * d ^ 5 + 11 * d ^ 4 + 74 * d ^ 3 - 94 * d ^ 2 - 133 * d + 175) * r_sq
  linarith [mul_nonneg (sub_nonneg.2 h2) hR]

/-- Below the first boundary `cot² α < √2 - 1`. -/
theorem upper {d v : ℝ} (h1 : -r ≤ d) (h2 : d < r) (hv : mm d ^ 2 * D d < 4 * N d * v)
    (hv2 : 2 * v ≤ mm d ^ 2) : (mm d ^ 2 - 2 * v) ^ 2 < 4 * r * (v * (1 - v)) := by
  have g := r_gt; have l := r_lt
  have hN : 0 < N d := by simp only [N]; nlinarith
  have hr := r_sq
  have hm : 1 ≤ mm d := by
    simp only [mm]
    nlinarith [mul_nonneg (show 0 ≤ d + r by linarith) (show 0 ≤ r + 2 - d by linarith)]
  have he : mm d ^ 2 < 2 := by
    have h4 : mm d < 1 + r := by
      simp only [mm]
      nlinarith [mul_pos (sub_pos.2 h2) (show 0 < 2 - r - d by linarith)]
    nlinarith
  have hc := core h1 h2.le
  obtain ⟨p, hp⟩ : ∃ p, mm d ^ 2 * D d = 4 * N d * p :=
    ⟨mm d ^ 2 * D d / (4 * N d), by field_simp⟩
  have hpv : p < v := by
    rw [hp] at hv; exact lt_of_mul_lt_mul_left hv (by positivity)
  have hh : 0 ≤ 4 * r * (p * (1 - p)) - (mm d ^ 2 - 2 * p) ^ 2 := by
    have e1 : 2 * N d * (mm d ^ 2 - 2 * p) = mm d ^ 2 * (7 - 6 * d + d ^ 2) := by
      have : 2 * N d - D d = 7 - 6 * d + d ^ 2 := by simp only [N, D]; ring
      rw [← this]; linear_combination hp
    have e2 : 64 * N d * (1 - p) = (7 - 6 * d + d ^ 2) * K d := by
      have : 64 * N d - 16 * (mm d ^ 2 * D d) = (7 - 6 * d + d ^ 2) * K d := by
        simp only [N, D, K, mm]; ring
      rw [← this]; linear_combination 16 * hp
    have e3 : 64 * N d ^ 2 * (4 * r * (p * (1 - p)) - (mm d ^ 2 - 2 * p) ^ 2) =
        mm d ^ 2 * (7 - 6 * d + d ^ 2) *
          (r * D d * K d - 16 * mm d ^ 2 * (7 - 6 * d + d ^ 2)) := by
      linear_combination -r * 64 * N d * (1 - p) * hp + r * mm d ^ 2 * D d * e2 -
        16 * (2 * N d * (mm d ^ 2 - 2 * p) + mm d ^ 2 * (7 - 6 * d + d ^ 2)) * e1
    have h7 : 0 ≤ 7 - 6 * d + d ^ 2 := by nlinarith
    have h8 : 0 ≤ mm d ^ 2 * (7 - 6 * d + d ^ 2) *
          (r * D d * K d - 16 * mm d ^ 2 * (7 - 6 * d + d ^ 2)) :=
      mul_nonneg (by positivity) (by linarith)
    rw [← e3] at h8
    exact nonneg_of_mul_nonneg_right h8 (by positivity)
  set E := mm d ^ 2 with hE
  have hE1 : 1 ≤ E := by nlinarith
  have k : (4 * r * (v * (1 - v)) - (E - 2 * v) ^ 2) * (E / 2 - p) =
      (4 * r * (p * (1 - p)) - (E - 2 * p) ^ 2) * (E / 2 - v) +
      r * E * (2 - E) * (v - p) + (4 + 4 * r) * ((v - p) * (E / 2 - v) * (E / 2 - p)) := by
    ring
  have hp2 : 0 < E / 2 - p := by linarith
  have t1 : 0 < r * E * (2 - E) * (v - p) := by
    have := sub_pos.2 hpv; have := sub_pos.2 he; positivity
  have t2 := mul_nonneg hh (show 0 ≤ E / 2 - v by linarith)
  have t3 : 0 ≤ (4 + 4 * r) * ((v - p) * (E / 2 - v) * (E / 2 - p)) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hp2.le)
  have : 0 < (4 * r * (v * (1 - v)) - (E - 2 * v) ^ 2) * (E / 2 - p) := by rw [k]; linarith
  linarith [pos_of_mul_pos_left this hp2.le]

/-- Above the second boundary `(√2 - 1)/2 < cot² α`, and `α` is acute. -/
theorem lower {d v : ℝ} (h1 : -r ≤ d) (h2 : d ≤ r)
    (hv : mm (-d) ^ 2 * D (-d) < 4 * N (-d) * (1 - v)) :
    2 * v < mm d ^ 2 ∧ 2 * r * (v * (1 - v)) < (mm d ^ 2 - 2 * v) ^ 2 := by
  have g := r_gt; have l := r_lt; have hr := r_sq
  have hN : 0 < N (-d) := by simp only [N]; nlinarith
  have hN2 : N (-d) ≤ 10 := by simp only [N]; nlinarith
  have hD : 9 ≤ D (-d) := by simp only [D]; nlinarith
  have hd2 : d ^ 2 ≤ 0.172 := by nlinarith
  have hK : 31 ≤ K (-d) := by
    simp only [K]
    have a3 : -0.08 ≤ -d ^ 3 := by nlinarith [sq_nonneg d]
    nlinarith [sq_nonneg (d ^ 2)]
  have hc := core (d := -d) (by linarith) (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, mm (-d) ^ 2 * D (-d) = 4 * N (-d) * (1 - u) :=
    ⟨1 - mm (-d) ^ 2 * D (-d) / (4 * N (-d)), by field_simp; ring⟩
  have huv : v < u := by
    rw [hu] at hv; linarith [lt_of_mul_lt_mul_left hv (by positivity)]
  obtain ⟨X, hX⟩ : ∃ X, X = 16 * mm (-d) ^ 2 * (7 - 6 * -d + (-d) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = D (-d) * K (-d) := ⟨_, rfl⟩
  have hXY : X ≤ r * Y := by rw [hX, hY]; linarith
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (by positivity) (by nlinarith)
  have hY0 : 279 ≤ Y := by rw [hY]; nlinarith
  have e1 : 64 * N (-d) * (mm d ^ 2 - 2 * u) = Y - X := by
    have : 64 * N (-d) * (mm d ^ 2 - 2) + 32 * (mm (-d) ^ 2 * D (-d)) = Y - X := by
      rw [hX, hY]; simp only [N, D, K, mm]; ring
    rw [← this]; linear_combination -32 * hu
  have e2 : 64 * N (-d) * u = (7 - 6 * -d + (-d) ^ 2) * K (-d) := by
    have : 64 * N (-d) - 16 * (mm (-d) ^ 2 * D (-d)) = (7 - 6 * -d + (-d) ^ 2) * K (-d) := by
      simp only [N, D, K, mm]; ring
    rw [← this]; linear_combination 16 * hu
  have e3 : 4096 * N (-d) ^ 2 * (u * (1 - u)) = X * Y := by
    rw [hX, hY]
    linear_combination 64 * N (-d) * (1 - u) * e2 -
      16 * (7 - 6 * -d + (-d) ^ 2) * K (-d) * hu
  have hYX : 0 ≤ Y - X - (1 - r) * Y := by linarith
  have e4 : 2 * r * (X * Y) ≤ (Y - X) ^ 2 := by
    have a1 : ((1 - r) * Y) ^ 2 ≤ (Y - X) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by linarith) 2
    have a2 : 2 * r * (X * Y) ≤ 2 * r * (r * Y * Y) := by
      have := mul_le_mul_of_nonneg_right hXY (show 0 ≤ Y by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a3 : 2 * r * (r * Y * Y) = ((1 - r) * Y) ^ 2 := by linear_combination Y ^ 2 * hr
    linarith
  have h5 : 2 * r * (u * (1 - u)) ≤ (mm d ^ 2 - 2 * u) ^ 2 := by
    have : 4096 * N (-d) ^ 2 * (2 * r * (u * (1 - u))) ≤
        4096 * N (-d) ^ 2 * (mm d ^ 2 - 2 * u) ^ 2 := by
      calc _ = 2 * r * (X * Y) := by rw [← e3]; ring
        _ ≤ (Y - X) ^ 2 := e4
        _ = _ := by rw [← e1]; ring
    exact le_of_mul_le_mul_left this (by positivity)
  have h6 : 0.22 ≤ mm d ^ 2 - 2 * u := by
    have : 0.585 * 279 ≤ Y - X := by nlinarith
    rw [← e1] at this
    by_contra! h
    nlinarith
  have h7 : u ≤ 1 := by
    have : 0 ≤ 4 * N (-d) * (1 - u) := by rw [← hu]; positivity
    linarith [nonneg_of_mul_nonneg_right this (by positivity)]
  refine ⟨by linarith, ?_⟩
  have k : (mm d ^ 2 - 2 * v) ^ 2 - 2 * r * (v * (1 - v)) =
      ((mm d ^ 2 - 2 * u) ^ 2 - 2 * r * (u * (1 - u))) +
      (u - v) * (4 * (mm d ^ 2 - 2 * u) + 2 * r * (1 - 2 * u) + (4 + 2 * r) * (u - v)) := by
    ring
  have h8 : 0 < (u - v) *
      (4 * (mm d ^ 2 - 2 * u) + 2 * r * (1 - 2 * u) + (4 + 2 * r) * (u - v)) := by
    have := sub_pos.2 huv
    refine mul_pos this ?_
    have : 0 < (4 + 2 * r) * (u - v) := by positivity
    nlinarith
  linarith

/-! ### The exceptional cases -/

/-- The equations of `a` and `b` in `d` and `v = cos² Φ`. -/
theorem param {a b t d : ℝ} (ht : 0 < t)
    (ha : a = mm d ^ 2 * ((1 + t * t) / (2 * t)) - 1 / t)
    (hb : b = mm (-d) ^ 2 * ((1 + t * t) / (2 * t)) - t) :
    let v := 1 / (1 + t * t)
    0 < v ∧ v < 1 ∧ 4 * a ^ 2 * (v * (1 - v)) = (mm d ^ 2 - 2 * v) ^ 2 ∧
    2 * a * t * v = mm d ^ 2 - 2 * v ∧
    64 * (v * (1 - v)) * (a ^ 2 + 2 * a * b - 1) =
      (1 - 2 * d - d ^ 2) * (mm d ^ 2 * D d - 4 * N d * v) ∧
    64 * (v * (1 - v)) * (b ^ 2 + 2 * a * b - 1) =
      (1 + 2 * d - d ^ 2) * (mm (-d) ^ 2 * D (-d) - 4 * N (-d) * (1 - v)) := by
  intro v
  have hw : 0 < 1 + t * t := by positivity
  have hv : v * (1 + t * t) = 1 := one_div_mul_cancel hw.ne'
  have hv0 : 0 < v := by positivity
  have htv : t ^ 2 * v = 1 - v := by linear_combination hv
  have hv1 : 0 < 1 - v := by rw [← htv]; positivity
  have ea : 2 * a * t * v = mm d ^ 2 - 2 * v := by
    have : 2 * a * t = mm d ^ 2 * (1 + t * t) - 2 := by rw [ha]; field_simp
    rw [this]; linear_combination mm d ^ 2 * hv
  have eb : 2 * b * t * v = mm (-d) ^ 2 - 2 * (1 - v) := by
    have : 2 * b * t = mm (-d) ^ 2 * (1 + t * t) - 2 * t ^ 2 := by rw [hb]; field_simp
    rw [this]; linear_combination mm (-d) ^ 2 * hv - 2 * htv
  have eaa : 4 * a ^ 2 * (v * (1 - v)) = (mm d ^ 2 - 2 * v) ^ 2 := by
    rw [← ea]; linear_combination -4 * a ^ 2 * v * htv
  have ebb : 4 * b ^ 2 * (v * (1 - v)) = (mm (-d) ^ 2 - 2 * (1 - v)) ^ 2 := by
    rw [← eb]; linear_combination -4 * b ^ 2 * v * htv
  have eab : 4 * a * b * (v * (1 - v)) =
      (mm d ^ 2 - 2 * v) * (mm (-d) ^ 2 - 2 * (1 - v)) := by
    rw [← ea, ← eb]; linear_combination -4 * a * b * v * htv
  refine ⟨hv0, by linarith, eaa, ea, ?_, ?_⟩
  · have : (1 - 2 * d - d ^ 2) * (mm d ^ 2 * D d - 4 * N d * v) =
        16 * (mm d ^ 2 - 2 * v) ^ 2 +
        32 * ((mm d ^ 2 - 2 * v) * (mm (-d) ^ 2 - 2 * (1 - v))) - 64 * (v * (1 - v)) := by
      simp only [mm, D, N]; ring
    rw [this]; linear_combination 16 * eaa + 32 * eab
  · have : (1 + 2 * d - d ^ 2) * (mm (-d) ^ 2 * D (-d) - 4 * N (-d) * (1 - v)) =
        16 * (mm (-d) ^ 2 - 2 * (1 - v)) ^ 2 +
        32 * ((mm d ^ 2 - 2 * v) * (mm (-d) ^ 2 - 2 * (1 - v))) - 64 * (v * (1 - v)) := by
      simp only [mm, D, N]; ring
    rw [this]; linear_combination 16 * ebb + 32 * eab

theorem lt_b₁_iff {a b : ℝ} (ha : 0 < a) : b < b₁ a ↔ a ^ 2 + 2 * a * b - 1 < 0 := by
  rw [b₁, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem b₁_lt_iff {a b : ℝ} (ha : 0 < a) : b₁ a < b ↔ 0 < a ^ 2 + 2 * a * b - 1 := by
  rw [b₁, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem lt_b₂_iff {a b : ℝ} (hab : 0 < a + b) : b < b₂ a ↔ b ^ 2 + 2 * a * b - 1 < 0 := by
  rw [b₂, lt_sub_iff_add_lt, lt_sqrt (by linarith)]
  constructor <;> intro h <;> linarith

theorem b₂_lt_iff {a b : ℝ} (hab : 0 < a + b) : b₂ a < b ↔ 0 < b ^ 2 + 2 * a * b - 1 := by
  rw [b₂, sub_lt_iff_lt_add, sqrt_lt' (by linarith)]
  constructor <;> intro h <;> linarith

/-- The two boundaries never cross: an exception has `β` above both `β'` and `β''`, never below. -/
theorem no_cross {d v : ℝ} (h1 : -r ≤ d) (h2 : d ≤ r) :
    mm d ^ 2 * D d < 4 * N d * v ∨
      mm (-d) ^ 2 * D (-d) < 4 * N (-d) * (1 - v) := by
  have g := r_gt; have l := r_lt
  have hN : 0 < N d := by simp only [N]; nlinarith
  have hN' : 0 < N (-d) := by simp only [N]; nlinarith
  by_contra! h
  have e : 8 * (4 * N d * N (-d)) - 8 * (mm d ^ 2 * D d * N (-d) + mm (-d) ^ 2 * D (-d) * N d) =
      (3 - d ^ 2) ^ 2 * (13 + 2 * d ^ 2 - 3 * d ^ 4) := by
    simp only [mm, D, N]; ring
  have hd2 : d ^ 2 ≤ 0.172 := by nlinarith
  have h3 : 0 < (3 - d ^ 2) ^ 2 * (13 + 2 * d ^ 2 - 3 * d ^ 4) :=
    mul_pos (pow_pos (by linarith) 2) (by nlinarith [sq_nonneg d])
  nlinarith [mul_le_mul_of_nonneg_right h.1 hN'.le, mul_le_mul_of_nonneg_right h.2 hN.le]

/-- **§ 64 corrected, first half**: the exceptions lie in the range. -/
theorem Exceptional.range {a b : ℝ} (ha : 0 < a) (h : Exceptional a b) :
    r / 2 < a ^ 2 ∧ a ^ 2 < r ∧ b < b₁ a ∧ b < b₂ a := by
  obtain ⟨⟨t, hS⟩, hb⟩ := h
  obtain ⟨d, h1, h2, e1, e2⟩ := hS.exists_d
  obtain ⟨hv0, hv1, eaa, ea, eP, eQ⟩ := param hS.t_pos e1 e2
  set v := 1 / (1 + t * t)
  have g0 : 0 ≤ 1 - 2 * d - d ^ 2 := by simp only [mm] at h2; linarith
  have g0' : 0 ≤ 1 + 2 * d - d ^ 2 := by simp only [mm] at h1; linarith
  have hd2 : d ≤ r := le_r g0
  have hd1 : -r ≤ d := by linarith [le_r (d := -d) (by linarith)]
  have hvv : 0 < v * (1 - v) := mul_pos hv0 (by linarith)
  have hvv' : 0 < 64 * (v * (1 - v)) := by positivity
  have hP : a ^ 2 + 2 * a * b - 1 < 0 ∧ b ^ 2 + 2 * a * b - 1 < 0 := by
    have cross : 0 < a ^ 2 + 2 * a * b - 1 → 0 < b ^ 2 + 2 * a * b - 1 → False := by
      intro p1 p2
      have q1 := mul_pos hvv' p1
      have q2 := mul_pos hvv' p2
      rw [eP] at q1
      rw [eQ] at q2
      have q3 := pos_of_mul_pos_right q1 g0
      have q4 := pos_of_mul_pos_right q2 g0'
      rcases no_cross (v := v) hd1 hd2 with h | h <;> linarith
    rcases le_total (b₁ a) (b₂ a) with h12 | h12
    · rw [uIcc_of_le h12, mem_Icc, not_and_or, not_le, not_le] at hb
      rcases hb with h | h
      · exact ⟨(lt_b₁_iff ha).1 h, (lt_b₂_iff hS.sum_pos).1 (h.trans_le h12)⟩
      · exact (cross ((b₁_lt_iff ha).1 (h12.trans_lt h)) ((b₂_lt_iff hS.sum_pos).1 h)).elim
    · rw [uIcc_of_ge h12, mem_Icc, not_and_or, not_le, not_le] at hb
      rcases hb with h | h
      · exact ⟨(lt_b₁_iff ha).1 (h.trans_le h12), (lt_b₂_iff hS.sum_pos).1 h⟩
      · exact (cross ((b₁_lt_iff ha).1 h) ((b₂_lt_iff hS.sum_pos).1 (h12.trans_lt h))).elim
  have k1 : (1 - 2 * d - d ^ 2) * (mm d ^ 2 * D d - 4 * N d * v) < 0 := by
    rw [← eP]; exact mul_neg_of_pos_of_neg hvv' hP.1
  have k2 : (1 + 2 * d - d ^ 2) * (mm (-d) ^ 2 * D (-d) - 4 * N (-d) * (1 - v)) < 0 := by
    rw [← eQ]; exact mul_neg_of_pos_of_neg hvv' hP.2
  have g1 : 0 < 1 - 2 * d - d ^ 2 := g0.lt_of_ne' fun h ↦ by rw [h] at k1; simp at k1
  have m1 : mm d ^ 2 * D d < 4 * N d * v := by
    linarith [neg_of_mul_neg_right k1 g0]
  have m2 : mm (-d) ^ 2 * D (-d) < 4 * N (-d) * (1 - v) := by
    linarith [neg_of_mul_neg_right k2 g0']
  have hdr : d < r := hd2.lt_of_ne fun h ↦ by
    have := r_sq; rw [h] at g1; linarith
  have hu := upper hd1 hdr m1 (by
    have : 0 < 2 * a * t * v := by have := hS.t_pos; positivity
    linarith)
  have hl := (lower hd1 hd2 m2).2
  rw [← eaa] at hu hl
  refine ⟨?_, ?_, (lt_b₁_iff ha).2 hP.1, (lt_b₂_iff hS.sum_pos).2 hP.2⟩
  · by_contra! h; nlinarith
  · by_contra! h; nlinarith

/-- The value of `v` along the path that goes through the region of the exceptions. -/
noncomputable def pv (s : ℝ) : ℝ :=
  let d := r * (2 * s - 1)
  s * (mm d ^ 2 * D d / (4 * N d)) + (1 - s) * (1 - mm (-d) ^ 2 * D (-d) / (4 * N (-d)))

/-- The value of `a = cot α` along that path. -/
noncomputable def pa (s : ℝ) : ℝ :=
  (mm (r * (2 * s - 1)) ^ 2 - 2 * pv s) / (2 * √(pv s * (1 - pv s)))

theorem path_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    -r ≤ r * (2 * s - 1) ∧ r * (2 * s - 1) ≤ r := by
  have := r_gt
  constructor <;> nlinarith

theorem N_pos {d : ℝ} (h1 : -r ≤ d) (h2 : d ≤ r) : 0 < N d := by
  have := r_lt
  simp only [N]; nlinarith

theorem D_pos {d : ℝ} (h1 : -r ≤ d) (h2 : d ≤ r) : 0 < D d := by
  have := r_lt
  simp only [D]; nlinarith

theorem mm_pos {d : ℝ} (h1 : -r ≤ d) (h2 : d ≤ r) : 0 < mm d := by
  have := r_lt
  simp only [mm]; nlinarith

theorem pv_bounds {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    let d := r * (2 * s - 1)
    mm d ^ 2 * D d < 4 * N d * pv s ∧
      mm (-d) ^ 2 * D (-d) < 4 * N (-d) * (1 - pv s) := by
  intro d
  obtain ⟨m1, m2⟩ := path_mem h0.le h1.le
  have hN := N_pos m1 m2
  have hN' := N_pos (d := -d) (by linarith) (by linarith)
  obtain ⟨p, hp⟩ : ∃ p, mm d ^ 2 * D d / (4 * N d) = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, mm (-d) ^ 2 * D (-d) / (4 * N (-d)) = q := ⟨_, rfl⟩
  have e : pv s = s * p + (1 - s) * (1 - q) := by rw [← hp, ← hq]; rfl
  have hpq : p < 1 - q := by
    by_contra! h
    rcases no_cross (v := p) m1 m2 with h' | h'
    · rw [← div_lt_iff₀' (by positivity), hp] at h'; exact lt_irrefl _ h'
    · rw [← div_lt_iff₀' (by positivity), hq] at h'; linarith
  rw [← div_lt_iff₀' (by positivity), ← div_lt_iff₀' (by positivity), hp, hq, e]
  constructor <;> nlinarith

theorem pv_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 < pv s ∧ pv s < 1 := by
  obtain ⟨m1, m2⟩ := path_mem h0 h1
  set d := r * (2 * s - 1) with hd
  have hN := N_pos m1 m2
  have hN' := N_pos (d := -d) (by linarith) (by linarith)
  have hD := D_pos m1 m2
  have hD' := D_pos (d := -d) (by linarith) (by linarith)
  have hm := mm_pos m1 m2
  have hm' := mm_pos (d := -d) (by linarith) (by linarith)
  obtain ⟨p, hp⟩ : ∃ p, mm d ^ 2 * D d / (4 * N d) = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, mm (-d) ^ 2 * D (-d) / (4 * N (-d)) = q := ⟨_, rfl⟩
  have e : pv s = s * p + (1 - s) * (1 - q) := by rw [← hp, ← hq]; rfl
  have hp0 : 0 < p := by rw [← hp]; positivity
  have hq0 : 0 < q := by rw [← hq]; positivity
  have hpq : p < 1 - q := by
    by_contra! h
    rcases no_cross (v := p) m1 m2 with h' | h'
    · rw [← div_lt_iff₀' (by positivity), hp] at h'; exact lt_irrefl _ h'
    · rw [← div_lt_iff₀' (by positivity), hq] at h'; linarith
  rw [e]
  constructor <;> nlinarith

theorem continuousOn_pa : ContinuousOn pa (Icc 0 1) := by
  have hN : ∀ s ∈ Icc (0 : ℝ) 1, 4 * N (r * (2 * s - 1)) ≠ 0 := fun s hs ↦ by
    obtain ⟨m1, m2⟩ := path_mem hs.1 hs.2
    have := N_pos m1 m2; positivity
  have hN' : ∀ s ∈ Icc (0 : ℝ) 1, 4 * N (-(r * (2 * s - 1))) ≠ 0 := fun s hs ↦ by
    obtain ⟨m1, m2⟩ := path_mem hs.1 hs.2
    have := N_pos (d := -(r * (2 * s - 1))) (by linarith) (by linarith); positivity
  have hv : ContinuousOn pv (Icc 0 1) := by
    unfold pv
    refine .add (.mul continuousOn_id (.div ?_ ?_ hN))
      (.mul (by fun_prop) (.sub continuousOn_const (.div ?_ ?_ hN'))) <;>
    · simp only [mm, D, N]; fun_prop
  unfold pa
  refine .div (.sub (by unfold mm; fun_prop) (.mul continuousOn_const hv)) (by fun_prop) ?_
  intro s hs
  have := pv_mem hs.1 hs.2
  have : 0 < pv s * (1 - pv s) := mul_pos this.1 (by linarith)
  positivity

theorem pa_sq {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    pa s ^ 2 * (4 * (pv s * (1 - pv s))) = (mm (r * (2 * s - 1)) ^ 2 - 2 * pv s) ^ 2 := by
  have hv := pv_mem h0 h1
  have : 0 < pv s * (1 - pv s) := mul_pos hv.1 (by linarith)
  rw [pa, div_pow, mul_pow, sq_sqrt this.le, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

theorem pa_zero : pa 0 ^ 2 = r / 2 := by
  have g := r_gt; have hr := r_sq
  have e : pv 0 = (1 - r) / 2 := by
    have hN : N r ≠ 0 := (N_pos (by linarith) le_rfl).ne'
    have h1 : mm r ^ 2 = 2 := by simp only [mm]; linear_combination (r ^ 2 - 6 * r + 7) / 16 * hr
    have h2 : D r = 8 + 8 * r := by simp only [D]; linear_combination -3 * hr
    have h3 : N r = 8 := by simp only [N]; linear_combination -hr
    simp only [pv]
    norm_num [h1, h2, h3]
    ring
  have h := pa_sq le_rfl zero_le_one
  have h1 : mm (r * (2 * 0 - 1)) = 1 := by simp only [mm]; linear_combination -hr / 4
  rw [e, h1] at h
  have : pa 0 ^ 2 * (2 * r) = r ^ 2 := by linear_combination h + pa 0 ^ 2 * hr
  have : 2 * r * (pa 0 ^ 2 - r / 2) = 0 := by linear_combination this
  rcases mul_eq_zero.1 this with h | h <;> linarith

theorem pa_one : pa 1 ^ 2 = r := by
  have g := r_gt; have hr := r_sq
  have h1 : mm r ^ 2 = 2 := by simp only [mm]; linear_combination (r ^ 2 - 6 * r + 7) / 16 * hr
  have e : pv 1 = (1 + r) / 2 := by
    have h2 : D r = 8 + 8 * r := by simp only [D]; linear_combination -3 * hr
    have h3 : N r = 8 := by simp only [N]; linear_combination -hr
    simp only [pv]
    norm_num [h1, h2, h3]
    ring
  have h := pa_sq zero_le_one le_rfl
  rw [e, show r * (2 * 1 - 1) = r by ring, h1] at h
  have : 2 * r * (pa 1 ^ 2 - r) = 0 := by linear_combination h + (pa 1 ^ 2 - 1) * hr
  rcases mul_eq_zero.1 this with h | h <;> linarith

theorem pa_nonneg {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < pa s := by
  obtain ⟨m1, m2⟩ := path_mem h0.le h1.le
  have hl := (lower m1 m2 (pv_bounds h0 h1).2).1
  have hv := pv_mem h0.le h1.le
  have : 0 < pv s * (1 - pv s) := mul_pos hv.1 (by linarith)
  rw [pa]
  exact div_pos (by linarith) (by positivity)

/-- **§ 64 corrected, second half**: every `α` of the range has an exceptional `β`. -/
theorem exists_exceptional {a : ℝ} (ha : 0 < a) (h1 : r / 2 < a ^ 2) (h2 : a ^ 2 < r) :
    ∃ b, Exceptional a b := by
  have hc : ContinuousOn (fun s ↦ pa s ^ 2) (Icc 0 1) := continuousOn_pa.pow 2
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Ioo zero_le_one hc
    (show a ^ 2 ∈ Ioo (pa 0 ^ 2) (pa 1 ^ 2) by rw [pa_zero, pa_one]; exact ⟨h1, h2⟩)
  have hpa : pa s = a := (pow_left_inj₀ (pa_nonneg hs0 hs1).le ha.le two_ne_zero).1 hs
  obtain ⟨m1, m2⟩ := path_mem hs0.le hs1.le
  obtain ⟨b1, b2⟩ := pv_bounds hs0 hs1
  have hv := pv_mem hs0.le hs1.le
  have hr := r_sq; have g := r_gt; have l := r_lt
  set d := r * (2 * s - 1) with hd
  set v := pv s with hvdef
  have hd1 : -r < d := by nlinarith
  have hd2 : d < r := by nlinarith
  have g1 : 0 < 1 - 2 * d - d ^ 2 := by nlinarith
  have g2 : 0 < 1 + 2 * d - d ^ 2 := by nlinarith
  have hvv : 0 < v * (1 - v) := mul_pos hv.1 (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, t = √((1 - v) / v) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact sqrt_pos.2 (div_pos (by linarith) hv.1)
  have ht2 : t * t = (1 - v) / v := by
    rw [ht, mul_self_sqrt (div_pos (by linarith) hv.1).le]
  have htv : 1 + t * t = 1 / v := by rw [ht2]; have := hv.1.ne'; field_simp; ring
  have hsq : √(v * (1 - v)) = t * v := by
    rw [sqrt_eq_iff_mul_self_eq hvv.le (by have := hv.1; positivity)]
    have := hv.1.ne'
    rw [show t * v * (t * v) = t * t * v ^ 2 by ring, ht2]; field_simp
  have hae : a = mm d ^ 2 * ((1 + t * t) / (2 * t)) - 1 / t := by
    rw [← hpa, pa, ← hd, ← hvdef, hsq, htv]
    have := hv.1.ne'
    field_simp
  refine ⟨mm (-d) ^ 2 * ((1 + t * t) / (2 * t)) - t, ⟨t, ?_⟩, ?_⟩
  · refine sol_of ht0 (by simp only [mm]; linarith) (by simp only [mm]; linarith)
      (.inl (by simp only [mm]; linarith)) hae rfl
  · obtain ⟨-, -, -, -, eP, eQ⟩ := param ht0 hae rfl
    have hS := sol_of ht0 (d := d) (by simp only [mm]; linarith) (by simp only [mm]; linarith)
      (.inl (by simp only [mm]; linarith)) hae rfl
    set b := mm (-d) ^ 2 * ((1 + t * t) / (2 * t)) - t
    rw [htv, one_div_one_div] at eP eQ
    have q1 : b < b₁ a := (lt_b₁_iff ha).2 <| by
      have : 64 * (v * (1 - v)) * (a ^ 2 + 2 * a * b - 1) < 0 := by
        rw [eP]; exact mul_neg_of_pos_of_neg g1 (by linarith)
      exact neg_of_mul_neg_right this (by positivity)
    have q2 : b < b₂ a := (lt_b₂_iff hS.sum_pos).2 <| by
      have : 64 * (v * (1 - v)) * (b ^ 2 + 2 * a * b - 1) < 0 := by
        rw [eQ]; exact mul_neg_of_pos_of_neg g2 (by linarith)
      exact neg_of_mul_neg_right this (by positivity)
    exact fun h ↦ absurd h.1 (not_le.2 (lt_inf_iff.2 ⟨q1, q2⟩))

/-- **§ 64 corrected**: an acute angle `α` has an exceptional `β` if and only if
`(√2 - 1)/2 < cot² α < √2 - 1`. Euler has `149²/(175 · 473) ≤ cot² α ≤ 175/473`. -/
@[euler "E730, 64"]
theorem exceptional_iff {a : ℝ} (ha : 0 < a) :
    (∃ b, Exceptional a b) ↔ (√2 - 1) / 2 < a ^ 2 ∧ a ^ 2 < √2 - 1 :=
  ⟨fun ⟨_, h⟩ ↦ ⟨(h.range ha).1, (h.range ha).2.1⟩, fun h ↦ exists_exceptional ha h.1 h.2⟩

/-- **§ 64 is false**: a rational exception with `α` below Euler's limit, whose `cot² α` is
`175/473`. In degrees `α = 57° 50'`, `β = 64° 21'`. -/
@[euler "E730, 64"]
theorem counterexample :
    Exceptional (579713 / 921984) (147579 / 307328) ∧
      (175 / 473 : ℝ) < (579713 / 921984) ^ 2 := by
  have hS : Sol (579713 / 921984) (147579 / 307328) (3 / 4) :=
    sol_of (d := 2 / 7) (by norm_num) (by norm_num [mm]) (by norm_num [mm])
      (.inl (by norm_num [mm])) (by norm_num [mm]) (by norm_num [mm])
  refine ⟨⟨⟨_, hS⟩, fun h ↦ absurd h.1 (not_le.2 (lt_inf_iff.2 ⟨?_, ?_⟩))⟩, by norm_num⟩
  · rw [lt_b₁_iff (by norm_num)]; norm_num
  · rw [lt_b₂_iff (by norm_num)]; norm_num

/-! ### The figure -/

/-- Twice the signed area of a triangle. -/
def det (A B C : ℝ × ℝ) : ℝ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- The figure of **§ 4**: the lines `XP`, `YQ` cross at right angles in `O`; `AXP` and `YBQ` are
halves of the triangle `ABC`, and `YXO` is a quarter; hence so are the three other parts. -/
structure IsQuadrisection (A B C X Y P Q O : ℝ × ℝ) : Prop where
  pos : 0 < det A B C
  X_mem : X ∈ segment ℝ A B
  Y_mem : Y ∈ segment ℝ A B
  P_mem : P ∈ segment ℝ A C
  Q_mem : Q ∈ segment ℝ B C
  O_mem₁ : O ∈ segment ℝ X P
  O_mem₂ : O ∈ segment ℝ Y Q
  perp : (P.1 - X.1) * (Q.1 - Y.1) + (P.2 - X.2) * (Q.2 - Y.2) = 0
  half₁ : 2 * det A X P = det A B C
  half₂ : 2 * det Y B Q = det A B C
  quarter : 4 * det Y X O = det A B C

theorem mem_seg {P Q R : ℝ × ℝ} {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (e1 : R.1 = P.1 + u * (Q.1 - P.1)) (e2 : R.2 = P.2 + u * (Q.2 - P.2)) :
    R ∈ segment ℝ P Q := by
  rw [segment_eq_image']
  exact ⟨u, ⟨h0, h1⟩, by ext <;> simp [e1, e2]⟩

/-- The figure from the lengths `c = AB`, `x = AX`, `y = BY`, `z = XY` of **§ 9**. -/
theorem cut {a b t c x y z : ℝ} (ht : 0 < t) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc2 : c ^ 2 = 2 * (a + b)) (hx2 : x ^ 2 = a + 1 / t) (hy2 : y ^ 2 = b + t)
    (hz2 : 2 * t * z ^ 2 = 1 + t * t) (he : x + y = c + z) (hxc : x ≤ c) (hyc : y ≤ c)
    (hcx : c ≤ 2 * x) (hcy : c ≤ 2 * y) (hxz : x ≤ 2 * z) (hyz : y ≤ 2 * z) :
    IsQuadrisection (0, 0) (c, 0) (2 * a / c, 2 / c) (x, 0) (c - y, 0)
      (a / x, 1 / x) (c - b / y, 1 / y) (x - z / (1 + t * t), z * t / (1 + t * t)) := by
  have hW : 0 < 1 + t * t := by positivity
  have ux : a / x - x = -(1 / (t * x)) := by
    rw [show a = x ^ 2 - 1 / t by linarith]; field_simp; ring
  have uy : c - b / y - (c - y) = t / y := by
    rw [show b = y ^ 2 - t by linarith]; field_simp; ring
  have hcc : c * (2 / c) = 2 := by field_simp
  have hxx : x * (1 / x) = 1 := by field_simp
  have hyy : y * (1 / y) = 1 := by field_simp
  have hzz : z * (z * t / (1 + t * t)) = 1 / 2 := by rw [← hz2]; field_simp
  have hcyz : c - y = x - z := by linarith
  have k1 : z * t * x / (1 + t * t) ≤ 1 := by
    rw [div_le_one hW, ← hz2]
    linarith [mul_le_mul_of_nonneg_left hxz (mul_pos hz ht).le]
  have k2 : z * t * y / (1 + t * t) ≤ 1 := by
    rw [div_le_one hW, ← hz2]
    linarith [mul_le_mul_of_nonneg_left hyz (mul_pos hz ht).le]
  have hdet : det (0, 0) (c, 0) (2 * a / c, 2 / c) = 2 := by
    simp only [det]; linear_combination hcc
  have hQ : c - b / y = c + c / (2 * y) * (2 * a / c - c) := by
    field_simp; linear_combination hc2
  constructor
  · rw [hdet]; norm_num
  · exact mem_seg (u := x / c) (by positivity) ((div_le_one hc).2 hxc) (by field_simp; ring)
      (by ring)
  · exact mem_seg (u := (c - y) / c) (div_nonneg (by linarith) hc.le)
      ((div_le_one hc).2 (by linarith)) (by field_simp; ring) (by ring)
  · exact mem_seg (u := c / (2 * x)) (by positivity) ((div_le_one (by positivity)).2 hcx)
      (by field_simp; ring) (by field_simp; ring)
  · exact mem_seg (u := c / (2 * y)) (by positivity) ((div_le_one (by positivity)).2 hcy)
      hQ (by field_simp; ring)
  · refine mem_seg (u := z * t * x / (1 + t * t)) (by positivity) k1 ?_ ?_
    · simp only
      rw [ux]; field_simp; ring
    · simp only
      field_simp; ring
  · refine mem_seg (u := z * t * y / (1 + t * t)) (by positivity) k2 ?_ ?_
    · simp only
      rw [uy, hcyz]; field_simp; ring
    · simp only
      field_simp; ring
  · simp only
    rw [ux, uy]; field_simp; ring
  · rw [hdet]; simp only [det]; linear_combination 2 * hxx
  · rw [hdet]; simp only [det]; linear_combination 2 * hyy
  · rw [hdet]; simp only [det]
    linear_combination 4 * hzz + 4 * (z * t / (1 + t * t)) * he

/-- **§§ 5–9**: a solution cuts the triangle. The area is `1`, `A` is the origin, `B = (c, 0)`, the
height is `2/c`, and `C = (2a/c, 2/c)`, so that `a`, `b` are the cotangents of its angles. -/
@[euler "E730, 9"]
theorem isQuadrisection {a b t : ℝ} (h : Sol a b t) :
    ∃ c x y z : ℝ, c = √(2 * (a + b)) ∧ x = √(a + 1 / t) ∧ y = √(b + t) ∧
      z = √((1 + t * t) / (2 * t)) ∧ c - 2 * a / c = 2 * b / c ∧
      IsQuadrisection (0, 0) (c, 0) (2 * a / c, 2 / c) (x, 0) (c - y, 0)
        (a / x, 1 / x) (c - b / y, 1 / y) (x - z / (1 + t * t), z * t / (1 + t * t)) := by
  obtain ⟨d, h1, h2, e1, e2⟩ := h.exists_d
  obtain ⟨ht, hab, he, hxc, hyc, -, -⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * (a + b)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = √(a + 1 / t) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = √(b + t) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = √((1 + t * t) / (2 * t)) := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; exact sqrt_pos.2 (by positivity)
  have hz2 : z ^ 2 = (1 + t * t) / (2 * t) := by rw [hz]; exact sq_sqrt (by positivity)
  have hxm : x = mm d * z := by
    rw [hx, hz, e1, sub_add_cancel, sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]
  have hym : y = mm (-d) * z := by
    rw [hy, hz, e2, sub_add_cancel, sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]
  have hx0 : 0 < x := by rw [hxm]; positivity
  have hy0 : 0 < y := by rw [hym]; positivity
  have hx2 : x ^ 2 = a + 1 / t := by rw [hx]; exact sq_sqrt (sqrt_pos.1 (hx ▸ hx0)).le
  have hy2 : y ^ 2 = b + t := by rw [hy]; exact sq_sqrt (sqrt_pos.1 (hy ▸ hy0)).le
  have hc0 : 0 < c := by rw [hc]; exact sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 = 2 * (a + b) := by rw [hc]; exact sq_sqrt (by linarith)
  rw [← hx, ← hy, ← hz, ← hc] at he
  rw [← hx, ← hc] at hxc
  rw [← hy, ← hc] at hyc
  have g1 : 0 ≤ 1 - 2 * d - d ^ 2 := by simp only [mm] at h2; linarith
  have g2 : 0 ≤ 1 + 2 * d - d ^ 2 := by simp only [mm] at h1; linarith
  have l := r_lt
  have hd2 : d ≤ r := le_r g1
  have hd1 : -r ≤ d := by linarith [le_r (d := -d) (by linarith)]
  have m1 : mm d ≤ 2 := by simp only [mm]; nlinarith
  have m2 : mm (-d) ≤ 2 := by simp only [mm]; nlinarith
  have m3 : mm d + mm (-d) - 1 ≤ 2 * mm d := by simp only [mm]; linarith
  have m4 : mm d + mm (-d) - 1 ≤ 2 * mm (-d) := by simp only [mm]; linarith
  have hcm : c = (mm d + mm (-d) - 1) * z := by linear_combination -he + hxm + hym
  refine ⟨c, x, y, z, hc, hx, hy, hz, ?_, cut ht hc0 hx0 hy0 hz0 hc2 hx2 hy2 ?_ he hxc hyc
    ?_ ?_ ?_ ?_⟩
  · field_simp; linear_combination hc2
  · rw [hz2]; field_simp
  · rw [hcm, hxm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right m3 hz0.le
  · rw [hcm, hym, ← mul_assoc]; exact mul_le_mul_of_nonneg_right m4 hz0.le
  · rw [hxm]; exact mul_le_mul_of_nonneg_right m1 hz0.le
  · rw [hym]; exact mul_le_mul_of_nonneg_right m2 hz0.le

/-- **§ 2**: the isosceles triangle whose base angles have the tangent `16/9` is cut from its base,
which is the triangle that contradicted Euler's earlier rule: E729, p. 42, admits only the middle
side as base, and here the base is the least side. -/
@[euler "E730, 2", euler "E729, 42"]
theorem isosceles : IsQuadrisection (0, 0) (6, 0) (3, 16 / 3) (5, 0) (1, 0)
    (9 / 5, 16 / 5) (21 / 5, 16 / 5) (3, 2) := by
  refine ⟨by norm_num [det], mem_seg (u := 5 / 6) ?_ ?_ ?_ ?_, mem_seg (u := 1 / 6) ?_ ?_ ?_ ?_,
    mem_seg (u := 3 / 5) ?_ ?_ ?_ ?_, mem_seg (u := 3 / 5) ?_ ?_ ?_ ?_,
    mem_seg (u := 5 / 8) ?_ ?_ ?_ ?_, mem_seg (u := 5 / 8) ?_ ?_ ?_ ?_, by norm_num,
    by norm_num [det], by norm_num [det], by norm_num [det]⟩ <;> norm_num

/-! ### The converse: every quadrisection comes from the equation -/

/-- A point of a segment, in coordinates. -/
theorem of_mem_seg {P Q R : ℝ × ℝ} (h : R ∈ segment ℝ P Q) :
    ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ R.1 = P.1 + u * (Q.1 - P.1) ∧ R.2 = P.2 + u * (Q.2 - P.2) := by
  rw [segment_eq_image'] at h
  obtain ⟨u, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨u, h0, h1, by simp, by simp⟩

/-- **§§ 4–9**, the converse of `isQuadrisection`: every quadrisection standing on `AB` comes from
a solution `t > 0` of the equation, with its conditions. The area is `1`, `A` is the origin,
`B = (c, 0)` and `C = (2a/c, 2/c)`, so that `a`, `b` are the cotangents of the angles at `A`, `B`.
The pieces are `AX = √(a + 1/t)`, `BY = √(b + t)`, `XY = √((1+tt)/(2t))`, `AB = √(2(a+b))`, the
points are those of `isQuadrisection`, and `t` is the tangent of the angle `YXO`. -/
@[euler "E730, 9"]
theorem sol_of_isQuadrisection {a b c : ℝ} {X Y P Q O : ℝ × ℝ} (hc : 0 < c)
    (hb : c - 2 * a / c = 2 * b / c)
    (h : IsQuadrisection (0, 0) (c, 0) (2 * a / c, 2 / c) X Y P Q O) :
    ∃ t x y z : ℝ, Sol a b t ∧ c = √(2 * (a + b)) ∧ x = √(a + 1 / t) ∧ y = √(b + t) ∧
      z = √((1 + t * t) / (2 * t)) ∧ X = (x, 0) ∧ Y = (c - y, 0) ∧ P = (a / x, 1 / x) ∧
      Q = (c - b / y, 1 / y) ∧ O = (x - z / (1 + t * t), z * t / (1 + t * t)) ∧
      t * (X.1 - O.1) = O.2 := by
  obtain ⟨-, hX, hY, hP, hQ, hO1, hO2, hperp, h1, h2, h4⟩ := h
  obtain ⟨u, u0, u1, X1, X2⟩ := of_mem_seg hX
  obtain ⟨w, w0, w1, Y1, Y2⟩ := of_mem_seg hY
  obtain ⟨l, l0, -, P1, P2⟩ := of_mem_seg hP
  obtain ⟨m, m0, -, Q1, Q2⟩ := of_mem_seg hQ
  obtain ⟨θ, θ0, -, O1, O2⟩ := of_mem_seg hO1
  obtain ⟨φ, -, -, O1', O2'⟩ := of_mem_seg hO2
  have hdet : (c - 0) * (2 / c - 0) - (0 - 0) * (2 * a / c - 0) = 2 := by field_simp; ring
  simp only [det, hdet] at h1 h2 h4
  simp only at X1 X2 Y1 Y2 P1 P2 Q1 Q2
  have hc2 : c ^ 2 = 2 * (a + b) := by
    field_simp at hb; linear_combination hb
  have hX2 : X.2 = 0 := by rw [X2]; ring
  have hY2 : Y.2 = 0 := by rw [Y2]; ring
  have hP1 : P.1 = a * P.2 := by rw [P1, P2]; ring
  have hQ1 : Q.1 = c - b * Q.2 := by rw [Q1, Q2]; linear_combination (-m) * hb
  obtain ⟨y, hy⟩ : ∃ y, Y.1 = c - y := ⟨c - Y.1, by ring⟩
  set x := X.1 with hx
  set p := P.2 with hp
  set q := Q.2 with hq
  set k := O.2 with hk
  have hx0 : 0 ≤ x := by rw [X1]; simp only [sub_zero, zero_add]; positivity
  have hxc : x ≤ c := by rw [X1]; nlinarith [mul_le_mul_of_nonneg_right u1 hc.le]
  have hy0 : 0 ≤ y := by nlinarith [mul_le_mul_of_nonneg_right w1 hc.le]
  have hyc : y ≤ c := by nlinarith [mul_nonneg w0 hc.le]
  have hp0 : 0 ≤ p := by rw [P2]; simp only [sub_zero, zero_add]; positivity
  have hq0 : 0 ≤ q := by rw [Q2]; simp only [sub_zero, zero_add]; positivity
  have hxp : x * p = 1 := by rw [hX2, hP1] at h1; linear_combination h1 / 2
  have hyq : y * q = 1 := by rw [hY2, hy] at h2; linear_combination h2 / 2
  have hkθ : k = θ * p := by rw [O2, hX2]; ring
  have hkφ : k = φ * q := by rw [O2', hY2]; ring
  have hO1x : O.1 = x + θ * (a * p - x) := by rw [O1, hP1]
  have hO1y : O.1 = c - y + φ * (y - b * q) := by rw [O1', hQ1, hy]; ring
  have hzk : (x + y - c) * k = 1 / 2 := by
    rw [hX2, hY2, hy] at h4; linear_combination h4 / 4
  have hpe : (a * p - x) * (y - b * q) + p * q = 0 := by
    rw [hP1, hQ1, hy, hX2, hY2] at hperp; linear_combination hperp
  have hx1 : 0 < x := by
    rcases hx0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hxp; simp at hxp
  have hy1 : 0 < y := by
    rcases hy0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hyq; simp at hyq
  have hpx : p = 1 / x := by field_simp; linear_combination hxp
  have hqy : q = 1 / y := by field_simp; linear_combination hyq
  obtain ⟨t, ht⟩ : ∃ t, t = y ^ 2 - b := ⟨_, rfl⟩
  have hst : (x ^ 2 - a) * t = 1 := by
    rw [ht]; rw [hpx, hqy] at hpe; field_simp at hpe; linear_combination -hpe
  obtain ⟨z, hz⟩ : ∃ z, z = x + y - c := ⟨_, rfl⟩
  have e1 : θ * (a * p - x) = k * (a - x ^ 2) := by
    rw [hkθ]; linear_combination θ * x * hxp
  have hzk' : z = k * (t + (x ^ 2 - a)) := by
    rw [hz]
    have e2 : φ * (y - b * q) = k * t := by
      rw [hkφ, ht]; linear_combination -φ * y * hyq
    linear_combination hO1y - hO1x + e2 - e1
  rw [← hz] at hzk
  have hk0 : 0 ≤ k := by rw [hkθ]; positivity
  have hsum : 0 < t + (x ^ 2 - a) := by
    by_contra! hn
    have : z * k ≤ 0 := by
      rw [hzk']; nlinarith [mul_nonneg (mul_nonneg hk0 hk0) (neg_nonneg.2 hn)]
    linarith
  have ht0 : 0 < t := by
    by_contra! hn
    have : (x ^ 2 - a) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hn
    linarith
  have hk1 : 0 < k := by
    rcases hk0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hzk; simp at hzk
  have hz0 : 0 < z := by rw [hzk']; positivity
  have hz2 : 2 * t * z ^ 2 = 1 + t * t := by
    linear_combination 2 * t * z * hzk' + 2 * t * (t + (x ^ 2 - a)) * hzk + hst
  have hs : x ^ 2 - a = 1 / t := by field_simp; linear_combination hst
  have hkz : k = 1 / (2 * z) := by field_simp; linear_combination 2 * hzk
  have hW : 1 + t * t = 2 * t * z ^ 2 := hz2.symm
  have hOx : O.1 = x - z / (1 + t * t) := by
    rw [hO1x, e1, hW, show a - x ^ 2 = -(x ^ 2 - a) by ring, hs, hkz]; field_simp; ring
  have hOy : k = z * t / (1 + t * t) := by rw [hW, hkz]; field_simp
  have hcs : c = √(2 * (a + b)) := by rw [← hc2, sqrt_sq hc.le]
  have hxs : x = √(a + 1 / t) := by rw [← hs, add_sub_cancel, sqrt_sq hx1.le]
  have hys : y = √(b + t) := by rw [ht, add_sub_cancel, sqrt_sq hy1.le]
  have hzs : z = √((1 + t * t) / (2 * t)) := by
    rw [hW, mul_div_cancel_left₀ _ (by positivity), sqrt_sq hz0.le]
  have hab : 0 < a + b := by have := pow_pos hc 2; linarith
  refine ⟨t, x, y, z, ⟨ht0, hab, ?_, ?_, ?_, ?_, ?_⟩, hcs, hxs, hys, hzs,
    Prod.ext rfl hX2, Prod.ext hy hY2, Prod.ext (by rw [hP1, hpx]; ring) hpx,
    Prod.ext (by rw [hQ1, hqy]; ring) hqy, Prod.ext hOx hOy, ?_⟩
  · rw [← hcs, ← hxs, ← hys, ← hzs]; linarith only [hz]
  · rw [← hcs, ← hxs]; exact hxc
  · rw [← hcs, ← hys]; exact hyc
  · rw [← hxs, ← hzs]; linarith only [hz, hyc]
  · rw [← hys, ← hzs]; linarith only [hz, hxc]
  · rw [hOx, hOy]; field_simp; ring

/-! ### A right or obtuse angle `α` -/

/-- `β ≤ β''` in cotangents. -/
theorem b₂_le_iff {a b : ℝ} (hab : 0 < a + b) : b₂ a ≤ b ↔ 0 ≤ b ^ 2 + 2 * a * b - 1 := by
  rw [b₂, sub_le_iff_le_add, sqrt_le_iff]
  constructor
  · intro h; linarith [h.2]
  · intro h; exact ⟨by linarith, by linarith⟩

/-- The polynomial behind `Sol.b₂_le`; it is at least `6.6` on `[-r, r]`. -/
theorem obtuse_poly_pos {d : ℝ} (h1 : -r ≤ d) (h2 : d ≤ r) :
    0 < mm (-d) ^ 2 * D (-d) - 2 * N (-d) * (2 - mm d ^ 2) := by
  have g := r_gt; have l := r_lt
  have a1 : |d| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : d ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 a1]
  have a3 := abs_le.1 (show |d ^ 3| ≤ 1 / 8 by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg d) a1 3).trans (by norm_num))
  have a5 := abs_le.1 (show |d ^ 5| ≤ 1 / 32 by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg d) a1 5).trans (by norm_num))
  have a4 : d ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg d]
  have a6 : d ^ 6 ≤ 1 / 64 := by nlinarith [sq_nonneg d, sq_nonneg (d ^ 2)]
  have e : mm (-d) ^ 2 * D (-d) - 2 * N (-d) * (2 - mm d ^ 2) =
      (149 + 62 * d - 115 * d ^ 2 - 20 * d ^ 3 + 35 * d ^ 4 - 2 * d ^ 5 - 5 * d ^ 6) / 16 := by
    simp only [mm, D, N]; ring
  rw [e]; nlinarith [sq_nonneg (d ^ 2)]

/-- A right or obtuse `α`: every quadrisection from `AB` has `cot β ≥ cot β''`. -/
theorem Sol.b₂_le {a b t : ℝ} (ha : a ≤ 0) (h : Sol a b t) : b₂ a ≤ b := by
  obtain ⟨d, h1, h2, e1, e2⟩ := h.exists_d
  obtain ⟨hv0, hv1, -, ea, -, eQ⟩ := param h.t_pos e1 e2
  set v := 1 / (1 + t * t)
  have g0 : 0 ≤ 1 - 2 * d - d ^ 2 := by simp only [mm] at h2; linarith
  have g0' : 0 ≤ 1 + 2 * d - d ^ 2 := by simp only [mm] at h1; linarith
  have hd2 : d ≤ r := le_r g0
  have hd1 : -r ≤ d := by linarith [le_r (d := -d) (by linarith)]
  have hN := N_pos (d := -d) (by linarith) (by linarith)
  have hF := obtuse_poly_pos hd1 hd2
  have hm : mm d ^ 2 ≤ 2 * v := by
    have : 2 * a * t * v ≤ 0 := by
      have := h.t_pos
      have : 0 ≤ t * v := by positivity
      nlinarith
    linarith
  have k : 0 ≤ mm (-d) ^ 2 * D (-d) - 4 * N (-d) * (1 - v) := by nlinarith
  have hvv : 0 < 64 * (v * (1 - v)) := by
    have : 0 < 1 - v := by linarith
    positivity
  rw [b₂_le_iff h.sum_pos]
  have : 0 ≤ 64 * (v * (1 - v)) * (b ^ 2 + 2 * a * b - 1) := by rw [eQ]; positivity
  exact nonneg_of_mul_nonneg_right this hvv

/-- The cotangent decreases on `(0, π)`. -/
theorem cot_strictAntiOn : StrictAntiOn (fun x ↦ cos x / sin x) (Ioo 0 π) := by
  intro x hx y hy hxy
  simp only
  rw [div_lt_div_iff₀ (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  have := sin_pos_of_pos_of_lt_pi (x := y - x) (by linarith) (by linarith [hx.1, hy.2])
  rw [sin_sub] at this
  linarith

/-- Betweenness of angles in `(0, π)` is betweenness of their cotangents. -/
theorem mem_uIcc_iff_cot {x p q : ℝ} (hx : x ∈ Ioo 0 π) (hp : p ∈ Ioo 0 π) (hq : q ∈ Ioo 0 π) :
    x ∈ uIcc p q ↔ cos x / sin x ∈ uIcc (cos p / sin p) (cos q / sin q) := by
  have hf : StrictAntiOn (fun x ↦ cos x / sin x) (Ioo 0 π) := cot_strictAntiOn
  rcases le_total p q with h | h
  · rw [uIcc_of_le h, uIcc_of_ge ((hf.le_iff_ge hq hp).2 h), mem_Icc, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hf.le_iff_ge hq hx).2 h2, (hf.le_iff_ge hx hp).2 h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hf.le_iff_ge hx hp).1 h2, (hf.le_iff_ge hq hx).1 h1⟩⟩
  · rw [uIcc_of_ge h, uIcc_of_le ((hf.le_iff_ge hp hq).2 h), mem_Icc, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hf.le_iff_ge hp hx).2 h2, (hf.le_iff_ge hx hq).2 h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hf.le_iff_ge hx hq).1 h2, (hf.le_iff_ge hp hx).1 h1⟩⟩

/-- **§ 64** for a right or obtuse `α`: every quadrisection from `AB` has `β` between
`β' = 180° - 2α` and `β'' = 90° - α/2`, at most `β''`. -/
@[euler "E730, 64"]
theorem angle_mem_of_not_acute {α β t : ℝ} (h0 : π / 2 ≤ α) (h1 : α < π) (hβ0 : 0 < β)
    (hβ1 : β < π) (h : Sol (cos α / sin α) (cos β / sin β) t) :
    π - 2 * α < β ∧ β ≤ π / 2 - α / 2 := by
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hc : cos α ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h0 (by linarith)
  have hb := h.b₂_le (div_nonpos_of_nonpos_of_nonneg hc hs.le)
  rw [b₂_eq_cot (by linarith [pi_pos]) h1] at hb
  have hp := pi_pos
  have m : π / 2 - α / 2 ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  exact ⟨by linarith, (cot_strictAntiOn.le_iff_ge m ⟨hβ0, hβ1⟩).1 hb⟩

/-- `cot β' ≤ cot β''` when `α` is not acute. -/
theorem b₁_le_b₂ {a : ℝ} (ha : a ≤ 0) : b₁ a ≤ b₂ a := by
  rcases ha.lt_or_eq with ha | rfl
  · have hs := sqrt_nonneg (1 + a ^ 2)
    have hsq := sq_sqrt (show (0 : ℝ) ≤ 1 + a ^ 2 by positivity)
    rw [b₁, b₂, div_le_iff_of_neg (by linarith)]
    nlinarith
  · simp [b₁, b₂]

/-- For a right or obtuse `α` the definition `Exceptional`, made for an acute `α`, says only
`β ≠ β''`: all quadrisections have `cot β ≥ cot β''`. -/
theorem exceptional_iff_of_nonpos {a b : ℝ} (ha : a ≤ 0) :
    Exceptional a b ↔ (∃ t, Sol a b t) ∧ b ≠ b₂ a := by
  refine and_congr_right fun ⟨t, h⟩ ↦ ?_
  have h2 := h.b₂_le ha
  rw [uIcc_of_le (b₁_le_b₂ ha), mem_Icc]
  constructor
  · intro hn he; exact hn ⟨by rw [he]; exact b₁_le_b₂ ha, he.le⟩
  · intro hn hm; exact hn (le_antisymm hm.2 h2)

/-- **§ 64 corrected**, in angles and for every `α`: there is a `β` whose triangle is cut from
`AB` and which is not between `β' = 180° - 2α` and `β'' = 90° - α/2` if and only if `α` is acute
and `(√2 - 1)/2 < cot² α < √2 - 1`. -/
@[euler "E730, 64"]
theorem exceptional_angle_iff {α : ℝ} (h0 : 0 < α) (h1 : α < π) :
    (∃ β t, 0 < β ∧ β < π ∧ Sol (cos α / sin α) (cos β / sin β) t ∧
      β ∉ uIcc (π - 2 * α) (π / 2 - α / 2)) ↔
    α < π / 2 ∧ (√2 - 1) / 2 < (cos α / sin α) ^ 2 ∧ (cos α / sin α) ^ 2 < √2 - 1 := by
  have hp := pi_pos
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 h1
  have m2 : π / 2 - α / 2 ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  constructor
  · rintro ⟨β, t, hβ0, hβ1, hS, hn⟩
    by_cases hα : α < π / 2
    · have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
      have m1 : π - 2 * α ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
      have hE : Exceptional (cos α / sin α) (cos β / sin β) := by
        refine ⟨⟨t, hS⟩, ?_⟩
        rwa [b₁_eq_cot hs.ne' hc.ne', b₂_eq_cot h0 h1, ← mem_uIcc_iff_cot ⟨hβ0, hβ1⟩ m1 m2]
      exact ⟨hα, (exceptional_iff (by positivity)).1 ⟨_, hE⟩⟩
    · obtain ⟨k1, k2⟩ := angle_mem_of_not_acute (not_lt.1 hα) h1 hβ0 hβ1 hS
      exact (hn (Icc_subset_uIcc ⟨k1.le, k2⟩)).elim
  · rintro ⟨hα, hr1, hr2⟩
    have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
    have m1 : π - 2 * α ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
    obtain ⟨b, ⟨t, hS⟩, hb⟩ := (exceptional_iff (by positivity)).2 ⟨hr1, hr2⟩
    have hcot : cos (π / 2 - arctan b) / sin (π / 2 - arctan b) = b := by
      rw [cos_pi_div_two_sub, sin_pi_div_two_sub, ← tan_eq_sin_div_cos, tan_arctan]
    have mβ : π / 2 - arctan b ∈ Ioo 0 π :=
      ⟨by linarith [arctan_lt_pi_div_two b], by linarith [neg_pi_div_two_lt_arctan b]⟩
    refine ⟨π / 2 - arctan b, t, mβ.1, mβ.2, by rwa [hcot], fun hm ↦ hb ?_⟩
    rw [b₁_eq_cot hs.ne' hc.ne', b₂_eq_cot h0 h1, ← hcot]
    exact (mem_uIcc_iff_cot mβ m1 m2).1 hm

end Euler.E730
