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
# Euler, E65: places of the method of finding curves

Leonhard Euler, « Methodus inveniendi lineas curvas maximi minimive proprietate gaudentes »,
Lausanne and Geneva 1744.

**What the pages state.** If the method gives one curve only and this is a maximum, the integral can
decrease without limit (§ 14, p. 37). For the integral of
`(3ax − 3xx − yy)(ax − xx − (4/3)xy + yy)` both lines found, `y = x` and a circle, make a maximum
(p. 41). The curve which makes `∫ yⁿ ds` least can be drawn through any two points (p. 51). The sum
`(y + x√−1)^(2n+1) + (y − x√−1)^(2n+1)` is expressed by the cosine of `2n` times the arc of tangent
`x/y` (p. 55). The curves found for `∫ yⁿ ddy/(xᵐ dy)` make a maximum, as the integral is less for a
straight line, for which it is zero (p. 62). The curve `xxy = bbc` satisfies the problem in which
`Z = yp/q` (p. 69). From `4bf = πaa` and `f = πa/(2√2)·1,1803206` it follows that `b/a = 0,834612`
(p. 262). An elastic strip with both ends free cannot vibrate with an odd number of nodes, since the
forces would turn it (p. 298). The number for its lowest tone is `4,7300350232` (p. 301).

**What this file proves.** For `1/(1 + yy)` the line `y = 0` makes a maximum and the integral is
never less than zero (`page_37`). When `x < a/2` the line `y = x` makes the formula of p. 41 least
(`page_41`). For `n = 1` no catenary passes through `(0, 1)` and `(2, 1)` (`page_51`). The multiple
of the arc is `2n + 1` (`page_55`). For `n = 0`, `m = 1` the curve `y = 3 − 1/x` gives `−1` from `1`
to `2`, less than the straight line (`page_62`). The curve `xxy = bbc` leaves `−x/3` in the equation
of the problem, and `y = kx⁴` leaves `0` (`page_69`). `b/a` is `0,59908` (`page_262`). For a motion
with free ends the forces have no moment (`moment`), and there are such motions, odd about the
middle, with a node there (`odd_motion`). The first error of p. 300 is `−2621559` and not `636341`,
which gives `4,7300407` (`page_301`).

**Already known.** Euler himself withdraws the statement of p. 298 in E84, after a warning from
Daniel Bernoulli.

**Limits.** `page_41` treats the formula under the integral at a given `x`. `page_51` treats the
catenaries whose directrix is the axis, which are the curves of Euler's equation.
-/

open Real

namespace Euler.E065

/-! ### The first chapters -/

/-- **§ 14, p. 37**: for `1/(1 + yy)`, on the abscissa from `0` to `a`. -/
@[euler "E65, 37"]
theorem page_37 {a : ℝ} (ha : 0 ≤ a) {y : ℝ → ℝ} (hy : Continuous y) :
    0 ≤ ∫ x in (0 : ℝ)..a, 1 / (1 + y x ^ 2) ∧
    ∫ x in (0 : ℝ)..a, 1 / (1 + y x ^ 2) ≤ ∫ _ in (0 : ℝ)..a, 1 / (1 + (0 : ℝ) ^ 2) := by
  have hc : Continuous fun x ↦ 1 / (1 + y x ^ 2) :=
    continuous_const.div (by fun_prop) fun x ↦ by positivity
  refine ⟨intervalIntegral.integral_nonneg ha fun x _ ↦ by positivity,
    intervalIntegral.integral_mono_on ha (hc.intervalIntegrable _ _) (by simp) fun x _ ↦ ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (y x)]

/-- The formula of p. 41. -/
noncomputable def Z (a x y : ℝ) : ℝ :=
  (3 * a * x - 3 * x ^ 2 - y ^ 2) * (a * x - x ^ 2 - 4 / 3 * x * y + y ^ 2)

/-- **p. 41**: when `x < a/2` the ordinate `y = x` makes the formula least among those near it. -/
@[euler "E65, 41"]
theorem page_41 {a x : ℝ} (hx : 0 < x) (h : x < a / 2) :
    ∃ δ, 0 < δ ∧ ∀ k, k ≠ 0 → |k| < δ → Z a x x < Z a x (x + k) := by
  have hc : 0 < 2 * x * (a - 2 * x) := by
    have : 0 < a - 2 * x := by linarith
    positivity
  have hd : 0 < 8 / 3 * x + 1 := by positivity
  refine ⟨min 1 (2 * x * (a - 2 * x) / (8 / 3 * x + 1)), by positivity, fun k hk h1 ↦ ?_⟩
  have k1 : |k| < 1 := h1.trans_le (min_le_left _ _)
  have k2 := h1.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hd] at k2
  have e : Z a x (x + k) - Z a x x = k ^ 2 * (2 * x * (a - 2 * x) - 8 / 3 * x * k - k ^ 2) := by
    unfold Z; ring
  have p1 : 0 < k ^ 2 := by positivity
  have p2 : k ≤ |k| := le_abs_self k
  have p3 : k ^ 2 ≤ |k| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg k]
  have p4 : 8 / 3 * x * k ≤ 8 / 3 * x * |k| := mul_le_mul_of_nonneg_left p2 (by positivity)
  have : 0 < k ^ 2 * (2 * x * (a - 2 * x) - 8 / 3 * x * k - k ^ 2) :=
    mul_pos p1 (by linarith)
  linarith

/-- **p. 51**: no catenary `y = c cosh ((x − b)/c)` passes through `(0, 1)` and `(2, 1)`. -/
@[euler "E65, 51"]
theorem page_51 : ¬ ∃ b c : ℝ, c * cosh ((0 - b) / c) = 1 ∧ c * cosh ((2 - b) / c) = 1 := by
  rintro ⟨b, c, h1, h2⟩
  have hc : 0 < c := by
    by_contra h
    nlinarith [cosh_pos ((0 - b) / c)]
  have h3 : cosh ((0 - b) / c) = cosh ((2 - b) / c) := mul_left_cancel₀ hc.ne' (h1.trans h2.symm)
  rw [← cosh_abs, ← cosh_abs ((2 - b) / c)] at h3
  have h4 := cosh_strictMonoOn.injOn (abs_nonneg _) (abs_nonneg _) h3
  rw [abs_div, abs_div, div_left_inj₀ (abs_pos.2 hc.ne').ne', abs_eq_abs] at h4
  have hb : b = 1 := by rcases h4 with h | h <;> linarith
  subst hb
  have h5 : 1 + ((2 - 1) / c) ^ 2 / 2 ≤ cosh ((2 - 1) / c) := by
    have p : 0 ≤ (2 - 1) / c / 2 := by norm_num; positivity
    have q := self_le_sinh_iff.2 p
    have e := cosh_two_mul ((2 - 1) / c / 2)
    rw [cosh_sq, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at e
    rw [e]
    nlinarith
  have h6 : c * (1 + ((2 - 1) / c) ^ 2 / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h5 hc.le).trans h2.le
  have h7 : c * (1 + ((2 - 1) / c) ^ 2 / 2) = c + 1 / (2 * c) := by field_simp; ring
  rw [h7] at h6
  have h8 : (c + 1 / (2 * c)) * (2 * c) = 2 * c ^ 2 + 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ 2 * c), sq_nonneg (c - 1 / 2)]

open Complex in
/-- **p. 55**: the multiple of the arc is the exponent itself, that is `2n + 1`. -/
@[euler "E65, 55"]
theorem page_55 (k : ℕ) {x y : ℝ} (hy : 0 < y) :
    ((y : ℂ) + x * I) ^ k + ((y : ℂ) - x * I) ^ k =
      ((2 * √(y ^ 2 + x ^ 2) ^ k * Real.cos (k * Real.arctan (x / y)) : ℝ) : ℂ) := by
  have hr : √(y ^ 2 + x ^ 2) = y * √(1 + (x / y) ^ 2) := by
    rw [show y ^ 2 + x ^ 2 = y ^ 2 * (1 + (x / y) ^ 2) by field_simp, sqrt_mul (sq_nonneg y),
      sqrt_sq hy.le]
  have hs : 0 < √(1 + (x / y) ^ 2) := by positivity
  have hc : y = √(y ^ 2 + x ^ 2) * Real.cos (Real.arctan (x / y)) := by
    rw [hr, Real.cos_arctan]; field_simp
  have hn : x = √(y ^ 2 + x ^ 2) * Real.sin (Real.arctan (x / y)) := by
    rw [hr, Real.sin_arctan]; field_simp
  generalize Real.arctan (x / y) = θ at hc hn ⊢
  generalize √(y ^ 2 + x ^ 2) = r at hc hn ⊢
  have e1 : (y : ℂ) + x * I = r * (Complex.cos θ + Complex.sin θ * I) := by
    rw [hc, hn]; push_cast; ring
  have e2 : (y : ℂ) - x * I = r * (Complex.cos (-θ) + Complex.sin (-θ) * I) := by
    rw [hc, hn, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  rw [e1, e2, mul_pow, mul_pow, Complex.cos_add_sin_mul_I_pow, Complex.cos_add_sin_mul_I_pow,
    mul_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- **p. 62**: the curve `y = 3 − 1/x`, for `n = 0`, `m = 1`: the integral of `ddy/(x dy)`. -/
@[euler "E65, 62"]
theorem page_62 : (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x ↦ 3 - x⁻¹) (1 / x ^ 2) x ∧
      HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2) (-2 / x ^ 3) x) ∧
    ∫ x in (1 : ℝ)..2, -2 / x ^ 3 / (x * (1 / x ^ 2)) = -1 := by
  refine ⟨fun x hx ↦ ⟨((hasDerivAt_inv hx).const_sub 3).congr_deriv (by field_simp), ?_⟩, ?_⟩
  · simp only [one_div]
    exact ((hasDerivAt_pow 2 x).inv (by positivity)).congr_deriv (by field_simp; ring)
  · have h : ∀ x ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt (fun x ↦ 2 * x⁻¹)
        (-2 / x ^ 3 / (x * (1 / x ^ 2))) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have h0 : x ≠ 0 := by linarith [hx.1]
      exact ((hasDerivAt_inv h0).const_mul 2).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
    · norm_num
    · refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have h0 : x ≠ 0 := by linarith [hx.1]
      have h1 : x * (1 / x ^ 2) ≠ 0 := by positivity
      have h2 : x ^ 2 ≠ 0 := by positivity
      have h3 : x ^ 3 ≠ 0 := by positivity
      have e : ContinuousAt (fun x : ℝ ↦ -2 / x ^ 3 / (x * (1 / x ^ 2))) x := by
        fun_prop (disch := assumption)
      exact e.continuousWithinAt

/-- **p. 69**: with `Z = yp/q` the equation is `N − dP/dx + ddQ/dx² = 0`, where `N = p/q`,
`P = y/q`, `Q = −yp/qq`. The first part is for `y = kx⁴`, the second for `y = k/xx`; `P'`, `Q'` and
`Q''` are the derivatives of the values of `P` and `Q` along the curve. -/
@[euler "E65, 69"]
theorem page_69 {k x : ℝ} (hk : k ≠ 0) (hx : x ≠ 0) :
    (4 * k * x ^ 3 / (12 * k * x ^ 2) = x / 3 ∧ k * x ^ 4 / (12 * k * x ^ 2) = x ^ 2 / 12 ∧
      -(k * x ^ 4 * (4 * k * x ^ 3)) / (12 * k * x ^ 2) ^ 2 = -x ^ 3 / 36 ∧
      x / 3 - x / 6 + -x / 6 = 0) ∧
    (-2 * k / x ^ 3 / (6 * k / x ^ 4) = -x / 3 ∧ k / x ^ 2 / (6 * k / x ^ 4) = x ^ 2 / 6 ∧
      -(k / x ^ 2 * (-2 * k / x ^ 3)) / (6 * k / x ^ 4) ^ 2 = x ^ 3 / 18 ∧
      -x / 3 - x / 3 + x / 3 = -x / 3) := by
  refine ⟨⟨?_, ?_, ?_, by ring⟩, ⟨?_, ?_, ?_, by ring⟩⟩ <;>
    first | (field_simp; done) | (field_simp; norm_num)

/-! ### The elastic curves -/

/-- **p. 262**: the length `b` of the rectangular elastica. -/
@[euler "E65, 262"]
theorem page_262 {a b f : ℝ} (ha : 0 < a) (hf : f = π * a / (2 * √2) * 1.1803206)
    (h : 4 * b * f = π * a ^ 2) : |b / a - 0.59908| < 0.00001 := by
  have h2 : 0 < √2 := by positivity
  have e : b / a = √2 / 2 / 1.1803206 := by
    rw [hf] at h
    field_simp at h ⊢
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h3 : (1.41421 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h4 : √2 < (1.41422 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  rw [e, abs_lt, div_div]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by norm_num)]
    norm_num at h3 ⊢
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]
    norm_num at h4 ⊢
    linarith

/-- **p. 298**: in a motion with free ends, where the fourth derivative of `y` is `κy` and the
second and third vanish at the ends `−a` and `a`, the forces, which are as `y`, have no moment about
the middle. -/
@[euler "E65, 298"]
theorem moment {a κ : ℝ} (hκ : κ ≠ 0) {y y₂ y₃ : ℝ → ℝ} (hy : Continuous y)
    (h2 : ∀ x, HasDerivAt y₂ (y₃ x) x) (h3 : ∀ x, HasDerivAt y₃ (κ * y x) x)
    (e1 : y₂ a = 0) (e2 : y₂ (-a) = 0) (e3 : y₃ a = 0) (e4 : y₃ (-a) = 0) :
    ∫ x in (-a)..a, x * y x = 0 := by
  have h : ∀ x ∈ Set.uIcc (-a) a, HasDerivAt (fun x ↦ (x * y₃ x - y₂ x) / κ) (x * y x) x :=
    fun x _ ↦ ((((hasDerivAt_id x).mul (h3 x)).sub (h2 x)).div_const κ).congr_deriv (by
      simp only [id]; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_id.mul hy).intervalIntegrable _ _), e1, e2, e3, e4]
  simp

/-- **p. 298**: such a motion with a node in the middle. The strip goes from `−1` to `1`. -/
@[euler "E65, 298"]
theorem odd_motion : ∃ (ω : ℝ) (y₀ y₁ y₂ y₃ : ℝ → ℝ), 0 < ω ∧ (∀ x, HasDerivAt y₀ (y₁ x) x) ∧
    (∀ x, HasDerivAt y₁ (y₂ x) x) ∧ (∀ x, HasDerivAt y₂ (y₃ x) x) ∧
    (∀ x, HasDerivAt y₃ (ω ^ 4 * y₀ x) x) ∧ y₂ 1 = 0 ∧ y₂ (-1) = 0 ∧ y₃ 1 = 0 ∧ y₃ (-1) = 0 ∧
    y₀ 0 = 0 ∧ y₀ 1 = 2 := by
  have hc : ContinuousOn (fun w ↦ sin w * cosh w - cos w * sinh w) (Set.Icc π (3 * π / 2)) := by
    fun_prop
  have h1 : (0 : ℝ) ≤ sin π * cosh π - cos π * sinh π := by
    rw [sin_pi, cos_pi]
    linarith [sinh_nonneg_iff.2 pi_pos.le]
  have h2 : sin (3 * π / 2) * cosh (3 * π / 2) - cos (3 * π / 2) * sinh (3 * π / 2) ≤ 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, cos_add_pi, sin_pi_div_two,
      cos_pi_div_two]
    linarith [cosh_pos (π / 2 + π)]
  obtain ⟨ω, hω, h0⟩ := intermediate_value_Icc' (by linarith [pi_pos]) hc ⟨h2, h1⟩
  have p0 : 0 < ω := pi_pos.trans_le hω.1
  have ps : 0 < sinh ω := sinh_pos_iff.2 p0
  have hs : sin ω ≠ 0 := by
    intro h
    simp only [h, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, ps.ne', or_false] at h0
    have := sin_sq_add_cos_sq ω
    rw [h, h0] at this
    norm_num at this
  have hl : ∀ x, HasDerivAt (fun x ↦ ω * x) ω x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul ω
  have h3 : cos ω / sin ω = cosh ω / sinh ω := by
    rw [div_eq_div_iff hs ps.ne']
    simp only at h0
    linarith
  refine ⟨ω, fun x ↦ sin (ω * x) / sin ω + sinh (ω * x) / sinh ω,
    fun x ↦ ω * (cos (ω * x) / sin ω + cosh (ω * x) / sinh ω),
    fun x ↦ ω ^ 2 * (-sin (ω * x) / sin ω + sinh (ω * x) / sinh ω),
    fun x ↦ ω ^ 3 * (-cos (ω * x) / sin ω + cosh (ω * x) / sinh ω), p0, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact fun x ↦ (((hl x).sin.div_const _).add ((hl x).sinh.div_const _)).congr_deriv (by ring)
  · exact fun x ↦ ((((hl x).cos.div_const _).add ((hl x).cosh.div_const _)).const_mul ω).congr_deriv
      (by ring)
  · exact fun x ↦ ((((hl x).sin.neg.div_const _).add ((hl x).sinh.div_const _)).const_mul
      (ω ^ 2)).congr_deriv (by ring)
  · exact fun x ↦ ((((hl x).cos.neg.div_const _).add ((hl x).cosh.div_const _)).const_mul
      (ω ^ 3)).congr_deriv (by ring)
  · simp [hs, ps.ne']
  · simp [hs, ps.ne']
  · simp [neg_div, h3]
  · simp [neg_div, h3]
  · simp
  · simp only [mul_one, div_self hs, div_self ps.ne']; norm_num

/-- **pp. 300–301**: the two suppositions differ by `4,7300361984 − 4,7302983543` and by
`4,7301331611 − 4,7248186037`; between them the rule of false position gives `4,7300407`. -/
@[euler "E65, 301"]
theorem page_301 : (4.7300361984 - 4.7302983543 : ℚ) = -0.0002621559 ∧
    (4.7301331611 - 4.7248186037 : ℚ) = 0.0053145574 ∧
    |4.7300361984 + (4.7301331611 - 4.7300361984) * 0.0002621559 / (0.0002621559 + 0.0053145574) -
      (4.7300407 : ℚ)| < 0.0000001 := by
  norm_num [abs_lt]

end Euler.E065
