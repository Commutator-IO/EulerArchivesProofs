/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Geometry.E325
import Euler.Attr

@[expose] public section

/-!
# Euler, E325: the triangle exists and is the only one (§§ 30–31, pp. 120–121)

Leonhard Euler, « Solutio facilis problematum quorundam geometricorum difficillimorum », Novi
commentarii academiae scientiarum Petropolitanae 11 (1765, printed 1767), pp. 103–123.

**What the pages state.** A triangle is to be found from its orthocentre `H`, its incentre `I` and
its circumcentre `O`. With `e = HI`, `f = IO`, `k = HO`, § 31 requires `2ee + ff < kk < 2ee + 2ff`
and a third condition, which `Euler.Geometry.E325` shows to be wrong. In § 2 (p. 103) Euler says
that three of the four centres determine the triangle, unless they coincide, as in an equilateral
triangle, and then every equilateral triangle serves (again § 28, p. 119).

**What this file proves.** When `H` and `O` are different, a triangle exists exactly when the first
two conditions hold (`exists_triangle_iff`), and it is the only one (`triangle_unique`). In terms of
the circle on the diameter `GH`: `I` may be any point inside it but the nine-point centre
(`exists_triangle_iff_circle`). When `H = O`, § 2 is right: the orthocentre is the circumcentre
exactly when the triangle is equilateral (`orthocenter_eq_circumcenter_iff`), and then the incentre
is the same point (`incenter_eq_circumcenter_iff`); a triangle with the centres `O`, `O`, `I` exists
exactly when `I = O` (`exists_triangle_iff_of_eq`), every equilateral triangle about `O`, of any
size and turned any way, has these centres (`exists_equilateral`), and the triangle twice as large
has the same centres (`triangle_not_unique`). Both cases together: a triangle exists exactly when
Euler's two conditions hold or `H = I = O` (`exists_triangle_iff_all`), and the centres determine it
exactly when `H ≠ O` (`triangle_unique_iff`). The centres are those of Mathlib.

**The proof.** The conditions say that `D = H + O − 2I` is not zero and is shorter than `I − O`. The
radius must be `R = IO²/‖D‖`. The corners are `O + Ra²`, `O + Rb²`, `O + Rc²`, where `a`, `b`, `c`
have the sum `σ`, `σ² = D/R`, and are the roots of `z³ − σz² + wσ̄z − w`, `‖w‖ = 1`. As `‖σ‖ < 1`,
these roots are three different points of the unit circle (`exists_roots`), and the same inequality
makes `O − R(ab + bc + ca)` the centre of the inscribed circle, not of an escribed one
(`sines_iff`).

**Known.** The theorem is A. P. Guinand's (« Euler lines, tritangent centers, and their triangles »,
American Mathematical Monthly 91, 1984, pp. 290–300), not consulted. J. Stern, « Euler's triangle
determination problem », Forum Geometricorum 7 (2007), pp. 1–9, treats the same problem; not
consulted, so that the likeness of the proofs is not known.

**Limits.** The plane is `ℂ`.
-/

open Complex ComplexConjugate Affine

namespace Euler.E325

/-! ### Two inequalities between cosines -/

theorem sin_mul_pos {c s c' s' : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1)
    (hc : c + c' + (c * c' - s * s') < -1) : 0 < s * s' := by
  have h1 : 0 ≤ 1 + c := by nlinarith [sq_nonneg s]
  have h2 : 0 ≤ 1 + c' := by nlinarith [sq_nonneg s']
  nlinarith [mul_nonneg h1 h2]

theorem cos_sum_lt {c s c' s' : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1)
    (h1 : 0 < s * s') (h2 : 0 < s' * -(s * c' + c * s')) :
    c + c' + (c * c' - s * s') < -1 := by
  have h3 : s * s' * c' + s' ^ 2 * c < 0 := by linarith
  have h4 : s ^ 2 * c' + s * s' * c < 0 := by
    have : 0 < s' ^ 2 := by
      have : s' ≠ 0 := by rintro rfl; simp at h1
      positivity
    have h5 : s' ^ 2 * (s ^ 2 * c' + s * s' * c) = s * s' * (s * s' * c' + s' ^ 2 * c) := by ring
    have h6 : s * s' * (s * s' * c' + s' ^ 2 * c) < 0 := mul_neg_of_pos_of_neg h1 h3
    by_contra! h7
    nlinarith [mul_nonneg this.le h7]
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs' : s' ^ 2 = 1 - c' ^ 2 := by linarith
  have hP : (s * s') ^ 2 = (1 - c ^ 2) * (1 - c' ^ 2) := by rw [mul_pow, hs, hs']
  have hs0 : 0 < 1 - c ^ 2 := by
    rw [← hs]; have : s ≠ 0 := by rintro rfl; simp at h1
    positivity
  have hs0' : 0 < 1 - c' ^ 2 := by
    rw [← hs']; have : s' ≠ 0 := by rintro rfl; simp at h1
    positivity
  have hc1 : 0 < 1 + c := by nlinarith
  have hc2 : 0 < 1 + c' := by nlinarith
  have hcc : c + c' < 0 := by
    by_contra! h0
    rw [hs'] at h3
    rw [hs] at h4
    rcases le_total 0 c with hc | hc
    · have h8 : 0 < -c' := by nlinarith
      have h9 : (1 - c' ^ 2) * c < s * s' * -c' := by linarith
      have h10 := pow_lt_pow_left₀ h9 (by positivity) two_ne_zero
      rw [mul_pow, mul_pow, hP] at h10
      have h11 : (1 - c' ^ 2) * ((1 - c' ^ 2) * c ^ 2) < (1 - c' ^ 2) * ((1 - c ^ 2) * c' ^ 2) := by
        linarith
      have := lt_of_mul_lt_mul_left h11 hs0'.le
      nlinarith
    · have h8 : 0 < -c := by
        rcases hc.lt_or_eq with h | h
        · linarith
        · subst h; nlinarith
      have h9 : (1 - c ^ 2) * c' < s * s' * -c := by linarith
      have h10 := pow_lt_pow_left₀ h9 (by nlinarith) two_ne_zero
      rw [mul_pow, mul_pow, hP] at h10
      have h11 : (1 - c ^ 2) * ((1 - c ^ 2) * c' ^ 2) < (1 - c ^ 2) * ((1 - c' ^ 2) * c ^ 2) := by
        linarith
      have := lt_of_mul_lt_mul_left h11 hs0.le
      nlinarith
  have : (1 + c) * (1 + c') < s * s' := by
    refine lt_of_pow_lt_pow_left₀ 2 h1.le ?_
    rw [hP]
    have : 0 < (1 + c) * (1 + c') := by positivity
    nlinarith
  linarith

/-! ### Three points of the unit circle -/

/-- The sine of the angle from `v` to `u`, for `u` and `v` on the unit circle. -/
noncomputable def sn (u v : ℂ) : ℝ := (u * conj v).im

theorem mul_conj_one {a : ℂ} (h : ‖a‖ = 1) : a * conj a = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, h]; simp

theorem sq_sub_sq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    a ^ 2 - b ^ 2 = a * b * (2 * sn a b * Complex.I) := by
  have h : (2 * sn a b * Complex.I : ℂ) = a * conj b - conj a * b := by
    have := sub_conj (a * conj b)
    simp only [map_mul, conj_conj] at this
    rw [this, sn]; push_cast; ring
  rw [h]
  linear_combination (-a ^ 2) * mul_conj_one hb + b ^ 2 * mul_conj_one ha

theorem norm_sq_sub_sq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a ^ 2 - b ^ 2‖ = 2 * |sn a b| := by
  rw [sq_sub_sq ha hb]; simp [ha, hb]

theorem cs_sq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (a * conj b).re ^ 2 + sn a b ^ 2 = 1 := by
  have := normSq_eq_norm_sq (a * conj b)
  rw [normSq_apply, norm_mul, norm_conj, ha, hb] at this
  rw [sn]; linarith

theorem third {a b c : ℂ} (hb : ‖b‖ = 1) :
    (c * conj a).re = (a * conj b).re * (b * conj c).re - sn a b * sn b c ∧
    sn c a = -(sn a b * (b * conj c).re + (a * conj b).re * sn b c) := by
  have h : c * conj a = conj ((a * conj b) * (b * conj c)) := by
    simp only [map_mul, conj_conj]
    linear_combination (-c * conj a) * mul_conj_one hb
  constructor
  · rw [h, conj_re, mul_re, sn, sn]
  · rw [sn, h, conj_im, mul_im, sn, sn]; ring

theorem norm_sum_sq {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖a + b + c‖ ^ 2 = 3 + 2 * ((a * conj b).re + (b * conj c).re + (c * conj a).re) := by
  have h1 := normSq_eq_norm_sq a
  have h2 := normSq_eq_norm_sq b
  have h3 := normSq_eq_norm_sq c
  rw [ha, normSq_apply] at h1
  rw [hb, normSq_apply] at h2
  rw [hc, normSq_apply] at h3
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [add_re, add_im, mul_re, conj_re, conj_im]
  linarith

/-- The three sines have one sign exactly when `‖a + b + c‖ < 1`. -/
theorem sines_iff {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    (0 < sn a b * sn b c ∧ 0 < sn b c * sn c a) ↔ ‖a + b + c‖ < 1 := by
  have h0 : ‖a + b + c‖ < 1 ↔ ‖a + b + c‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).symm
  rw [h0, norm_sum_sq ha hb hc]
  constructor
  · rintro ⟨h1, h2⟩
    have := cos_sum_lt (cs_sq ha hb) (cs_sq hb hc) h1 (by rw [← (third hb).2]; exact h2)
    rw [(third (a := a) (c := c) hb).1]; linarith
  · intro h
    refine ⟨sin_mul_pos (cs_sq ha hb) (cs_sq hb hc) ?_, sin_mul_pos (cs_sq hb hc) (cs_sq hc ha) ?_⟩
    · rw [← (third hb).1]; linarith
    · rw [← (third hc).1]; linarith

/-! ### The cubic whose three roots are on the unit circle -/

/-- For `‖σ‖ < 1` and `‖w‖ = 1` the roots of `z³ − σz² + wσ̄z − w` are three different points of the
unit circle. -/
theorem exists_roots {σ w : ℂ} (hσ : ‖σ‖ < 1) (hw : ‖w‖ = 1) :
    ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ a + b + c = σ ∧
      a * b + b * c + c * a = w * conj σ ∧ a * b * c = w := by
  let g : ℝ → ℂ := fun t ↦ 1 - conj σ * exp (t * Complex.I)
  have hre (t : ℝ) : 0 < (g t).re := by
    have h1 : ‖conj σ * exp (t * Complex.I)‖ < 1 := by simpa [norm_exp_ofReal_mul_I] using hσ
    have h2 := (abs_le.1 (abs_re_le_norm (conj σ * exp (t * Complex.I)))).2
    simp only [g, sub_re, one_re]; linarith
  let F : ℝ → ℝ := fun t ↦ 3 * t - 2 * arg (g t)
  have hF : Continuous F := by
    refine (continuous_const.mul continuous_id).sub (continuous_const.mul ?_)
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    exact (continuousAt_arg (Or.inl (hre t))).comp (by fun_prop)
  have hper : F (2 * Real.pi) = F 0 + 6 * Real.pi := by
    have : g (2 * Real.pi) = g 0 := by simp [g, exp_two_pi_mul_I]
    simp only [F, this]; ring
  have hroot (t : ℝ) (k : ℤ) (h : F t = arg w + k * (2 * Real.pi)) :
      exp (t * Complex.I) ^ 3 - σ * exp (t * Complex.I) ^ 2 +
        w * conj σ * exp (t * Complex.I) - w = 0 := by
    set z := exp (t * Complex.I) with hz
    have hz1 : ‖z‖ = 1 := norm_exp_ofReal_mul_I t
    have e1 : exp (F t * Complex.I) = w := by
      rw [h]
      have : ((arg w + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          arg w * Complex.I + k * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      have := norm_mul_exp_arg_mul_I w
      rwa [hw, ofReal_one, one_mul] at this
    have e2 : exp (F t * Complex.I) * exp (arg (g t) * Complex.I) ^ 2 = z ^ 3 := by
      rw [hz, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
      congr 1; simp only [F]; push_cast; ring
    have e3 := norm_mul_exp_arg_mul_I (g t)
    have e4 : g t * conj (g t) = (‖g t‖ : ℂ) ^ 2 := by
      rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
    have hg0 : g t ≠ 0 := fun h0 ↦ by have := hre t; simp [h0] at this
    have e5 : w * g t = z ^ 3 * conj (g t) := by
      apply mul_left_cancel₀ hg0
      rw [e1] at e2
      calc g t * (w * g t) = w * (g t) ^ 2 := by ring
        _ = w * (‖g t‖ * exp (arg (g t) * Complex.I)) ^ 2 := by rw [e3]
        _ = (‖g t‖ : ℂ) ^ 2 * (w * exp (arg (g t) * Complex.I) ^ 2) := by ring
        _ = g t * (z ^ 3 * conj (g t)) := by rw [e2, ← e4]; ring
    have e6 : conj (g t) = 1 - σ * conj z := by simp [g, hz]
    have e7 : g t = 1 - conj σ * z := rfl
    rw [e6, e7] at e5
    linear_combination -e5 + σ * z ^ 2 * mul_conj_one hz1
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (Real.two_pi_pos) (arg w) (F 0)
  rw [zsmul_eq_mul] at hn
  have hpi := Real.pi_pos
  have hex (k : ℤ) (h0 : 0 ≤ k) (h2 : k ≤ 2) :
      ∃ t ∈ Set.Ico 0 (2 * Real.pi), F t = arg w + (n + k : ℤ) * (2 * Real.pi) := by
    have k0 : (0 : ℝ) ≤ k := by exact_mod_cast h0
    have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast h2
    have hv : arg w + (n + k : ℤ) * (2 * Real.pi) ∈ Set.Ico (F 0) (F (2 * Real.pi)) := by
      rw [hper]; push_cast
      constructor <;> nlinarith [hn.1, hn.2]
    exact intermediate_value_Ico Real.two_pi_pos.le hF.continuousOn hv
  have hinj {s t : ℝ} (hs : s ∈ Set.Ico 0 (2 * Real.pi)) (ht : t ∈ Set.Ico 0 (2 * Real.pi))
      (h : exp (s * Complex.I) = exp (t * Complex.I)) : s = t := by
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
    have h1 : s = t + m * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa using this
    have h2 : (m : ℝ) < 1 := by nlinarith [hs.2, ht.1]
    have h3 : (-1 : ℝ) < m := by nlinarith [hs.1, ht.2]
    have : m = 0 := by
      have h4 : m < 1 := by exact_mod_cast h2
      have h5 : -1 < m := by exact_mod_cast h3
      omega
    simp [h1, this]
  obtain ⟨r, hr, hr'⟩ := hex 0 le_rfl (by norm_num)
  obtain ⟨s, hs, hs'⟩ := hex 1 (by norm_num) (by norm_num)
  obtain ⟨t, ht, ht'⟩ := hex 2 (by norm_num) le_rfl
  have za := hroot r _ hr'
  have zb := hroot s _ hs'
  have zc := hroot t _ ht'
  push_cast at hr' hs' ht'
  have hab : exp (r * Complex.I) - exp (s * Complex.I) ≠ 0 := sub_ne_zero.2 fun h ↦ by
    rw [hinj hr hs h] at hr'; linarith
  have hbc : exp (s * Complex.I) - exp (t * Complex.I) ≠ 0 := sub_ne_zero.2 fun h ↦ by
    rw [hinj hs ht h] at hs'; linarith
  have hac : exp (r * Complex.I) - exp (t * Complex.I) ≠ 0 := sub_ne_zero.2 fun h ↦ by
    rw [hinj hr ht h] at hr'; linarith
  refine ⟨exp (r * Complex.I), exp (s * Complex.I), exp (t * Complex.I), norm_exp_ofReal_mul_I r,
    norm_exp_ofReal_mul_I s, norm_exp_ofReal_mul_I t, ?_⟩
  generalize exp (r * Complex.I) = a at *
  generalize exp (s * Complex.I) = b at *
  generalize exp (t * Complex.I) = c at *
  have d1 : a ^ 2 + a * b + b ^ 2 - σ * (a + b) + w * conj σ = 0 := by
    apply mul_left_cancel₀ hab; linear_combination za - zb
  have d2 : b ^ 2 + b * c + c ^ 2 - σ * (b + c) + w * conj σ = 0 := by
    apply mul_left_cancel₀ hbc; linear_combination zb - zc
  have d3 : a + b + c = σ := by
    apply mul_left_cancel₀ hac; linear_combination d1 - d2
  have d4 : a * b + b * c + c * a = w * conj σ := by
    linear_combination (a + b) * d3 - d1
  exact ⟨d3, d4, by linear_combination za - a ^ 2 * d3 + a * d4⟩

/-! ### The centres of a triangle -/

/-- The incentre, with the sides for weights. -/
theorem incenter_eq (T : Triangle ℝ ℂ) :
    let x := dist (T.points 1) (T.points 2)
    let y := dist (T.points 2) (T.points 0)
    let z := dist (T.points 0) (T.points 1)
    ((x + y + z : ℝ) : ℂ) * T.incenter = x * T.points 0 + y * T.points 1 + z * T.points 2 := by
  intro x y z
  have h0 := T.height_eq_sin_mul_dist (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide)
    (by decide)
  have h2 := T.height_eq_sin_mul_dist (i₁ := 2) (i₂ := 1) (i₃ := 0) (by decide) (by decide)
    (by decide)
  have h0' := T.height_eq_sin_mul_dist (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide)
    (by decide)
  have h1 := T.height_eq_sin_mul_dist (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide)
    (by decide)
  rw [EuclideanGeometry.angle_comm, dist_comm (T.points 2)] at h2
  rw [EuclideanGeometry.angle_comm] at h1
  rw [dist_comm] at h0'
  have p0 := T.height_pos 0
  have p1 := T.height_pos 1
  have p2 := T.height_pos 2
  have hx : 0 < x := dist_pos.2 (T.independent.injective.ne (by decide))
  have e2 : z * T.height 2 = x * T.height 0 := by rw [h0, h2]; ring
  have e1 : y * T.height 1 = x * T.height 0 := by rw [h0', h1]; ring
  set S := x * T.height 0 with hS
  have hS0 : 0 < S := by positivity
  have w0 : (T.height 0)⁻¹ = x / S := by rw [hS]; field_simp
  have hy : 0 < y := dist_pos.2 (T.independent.injective.ne (by decide))
  have hz : 0 < z := dist_pos.2 (T.independent.injective.ne (by decide))
  have w1 : (T.height 1)⁻¹ = y / S := by rw [← e1, div_mul_cancel_left₀ hy.ne']
  have w2 : (T.height 2)⁻¹ = z / S := by rw [← e2, div_mul_cancel_left₀ hz.ne']
  have hW : ∑ i, T.excenterWeightsUnnorm ∅ i = (x + y + z) / S := by
    refine (Fin.sum_univ_three _).trans ?_
    simp only [Simplex.excenterWeightsUnnorm_empty_apply, w0, w1, w2]
    ring
  have hL : x + y + z ≠ 0 := by positivity
  have hw (i : Fin 3) : (x + y + z) * T.excenterWeights ∅ i = S * (T.height i)⁻¹ := by
    rw [Simplex.excenterWeights, Pi.smul_apply, hW, Simplex.excenterWeightsUnnorm_empty_apply,
      smul_eq_mul]
    field_simp
  have hc := (T.incenter_eq_affineCombination.trans
    (Finset.affineCombination_eq_linear_combination _ _ _
      T.excenterExists_empty.sum_excenterWeights_eq_one)).trans (Fin.sum_univ_three _)
  rw [hc]
  have q0 := congrArg ((↑) : ℝ → ℂ) (hw 0)
  have q1 := congrArg ((↑) : ℝ → ℂ) (hw 1)
  have q2 := congrArg ((↑) : ℝ → ℂ) (hw 2)
  rw [w0, mul_div_cancel₀ _ hS0.ne'] at q0
  rw [w1, mul_div_cancel₀ _ hS0.ne'] at q1
  rw [w2, mul_div_cancel₀ _ hS0.ne'] at q2
  simp only [real_smul]
  push_cast at q0 q1 q2 ⊢
  linear_combination T.points 0 * q0 + T.points 1 * q1 + T.points 2 * q2

/-- The three centres of the triangle with the corners `O + Ra²`, `O + Rb²`, `O + Rc²`. -/
theorem centres {T : Triangle ℝ ℂ} {O a b c : ℂ} {R : ℝ} (hR : 0 < R) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h0 : T.points 0 = O + R * a ^ 2)
    (h1 : T.points 1 = O + R * b ^ 2) (h2 : T.points 2 = O + R * c ^ 2) (hs : ‖a + b + c‖ < 1) :
    T.circumcenter = O ∧ T.orthocenter = O + R * (a ^ 2 + b ^ 2 + c ^ 2) ∧
      T.incenter = O - R * (a * b + b * c + c * a) := by
  have hO : O = T.circumcenter := by
    refine T.eq_circumcenter_of_dist_eq (r := R) ?_ fun i ↦ ?_
    · rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)]
      trivial
    · fin_cases i <;> simp [h0, h1, h2, ha, hb, hc, abs_of_pos hR]
  refine ⟨hO.symm, ?_, ?_⟩
  · have := T.orthocenter_vsub_circumcenter_eq_sum_vsub.trans (Fin.sum_univ_three _)
    simp only [vsub_eq_sub, h0, h1, h2, ← hO] at this
    linear_combination this
  · obtain ⟨p1, p2⟩ := (sines_iff ha hb hc).2 hs
    have hd {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
        dist (O + R * u ^ 2) (O + R * v ^ 2) = 2 * R * |sn u v| := by
      rw [dist_eq, show O + R * u ^ 2 - (O + R * v ^ 2) = R * (u ^ 2 - v ^ 2) by ring, norm_mul,
        norm_sq_sub_sq hu hv, norm_real, Real.norm_of_nonneg hR.le]
      ring
    have h := incenter_eq T
    simp only [h0, h1, h2, hd ha hb, hd hb hc, hd hc ha] at h
    obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ |sn a b| = ε * sn a b ∧ |sn b c| = ε * sn b c ∧
        |sn c a| = ε * sn c a := by
      rcases lt_or_gt_of_ne (show sn b c ≠ 0 by rintro h; simp [h] at p1) with h | h
      · have h3 : sn a b < 0 := by nlinarith
        have h4 : sn c a < 0 := by nlinarith
        exact ⟨-1, by simp, by simp [abs_of_neg h3], by simp [abs_of_neg h],
          by simp [abs_of_neg h4]⟩
      · have h3 : 0 < sn a b := pos_of_mul_pos_left p1 h.le
        have h4 : 0 < sn c a := pos_of_mul_pos_right p2 h.le
        exact ⟨1, by simp, by simp [abs_of_pos h3], by simp [abs_of_pos h], by simp [abs_of_pos h4]⟩
    have hpos : 0 < |sn b c| + |sn c a| + |sn a b| := by
      have : 0 < |sn b c| := abs_pos.2 (by rintro h; simp [h] at p1)
      positivity
    have hW : ((2 * R * |sn b c| + 2 * R * |sn c a| + 2 * R * |sn a b| : ℝ) : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero, ← mul_add, ← mul_add]; positivity
    apply mul_left_cancel₀ hW
    rw [h, e1, e2, e3]
    have k1 := sq_sub_sq hb hc
    have k2 := sq_sub_sq hc ha
    have k3 := sq_sub_sq ha hb
    have a0 : a ≠ 0 := by rintro rfl; simp at ha
    have b0 : b ≠ 0 := by rintro rfl; simp at hb
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have m1 : (sn b c : ℂ) = (b ^ 2 - c ^ 2) / (b * c * (2 * Complex.I)) := by
      rw [k1]; field_simp
    have m2 : (sn c a : ℂ) = (c ^ 2 - a ^ 2) / (c * a * (2 * Complex.I)) := by
      rw [k2]; field_simp
    have m3 : (sn a b : ℂ) = (a ^ 2 - b ^ 2) / (a * b * (2 * Complex.I)) := by
      rw [k3]; field_simp
    push_cast
    rw [m1, m2, m3]
    field_simp
    ring

/-- Every triangle has this form. -/
theorem exists_form (T : Triangle ℝ ℂ) : ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧
    T.points 0 = T.circumcenter + T.circumradius * a ^ 2 ∧
    T.points 1 = T.circumcenter + T.circumradius * b ^ 2 ∧
    T.points 2 = T.circumcenter + T.circumradius * c ^ 2 ∧ ‖a + b + c‖ < 1 := by
  have hR := T.circumradius_pos
  have hex (i : Fin 3) : ∃ a : ℂ, ‖a‖ = 1 ∧
      T.points i = T.circumcenter + T.circumradius * a ^ 2 := by
    obtain ⟨a, ha⟩ :=
      IsAlgClosed.exists_pow_nat_eq ((T.points i - T.circumcenter) / T.circumradius) two_pos
    have hR' : (T.circumradius : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    refine ⟨a, ?_, by rw [ha]; field_simp; ring⟩
    have h := T.dist_circumcenter_eq_circumradius i
    rw [dist_eq] at h
    have h1 : ‖a‖ ^ 2 = 1 := by
      rw [← norm_pow, ha, norm_div, h, norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 h1
  obtain ⟨a, ha, h0⟩ := hex 0
  obtain ⟨b, hb, h1⟩ := hex 1
  obtain ⟨c, hc, h2⟩ := hex 2
  have hne {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {i j : Fin 3} (hij : i ≠ j)
      (hi : T.points i = T.circumcenter + T.circumradius * u ^ 2)
      (hj : T.points j = T.circumcenter + T.circumradius * v ^ 2) : sn u v ≠ 0 := fun h ↦ by
    refine hij (T.independent.injective ?_)
    have := sq_sub_sq hu hv
    rw [h, ofReal_zero] at this
    rw [hi, hj]; linear_combination (T.circumradius : ℂ) * this
  have n1 := hne ha hb (by decide) h0 h1
  have n2 := hne hb hc (by decide) h1 h2
  have n3 := hne hc ha (by decide) h2 h0
  have neg_l (u v : ℂ) : sn (-u) v = -sn u v := by simp [sn]
  have neg_r (u v : ℂ) : sn u (-v) = -sn u v := by simp [sn]
  rcases lt_or_gt_of_ne (mul_ne_zero n1 n2) with p | p <;>
    rcases lt_or_gt_of_ne (mul_ne_zero n2 n3) with q | q
  · refine ⟨-a, b, c, by simpa, hb, hc, by simpa, h1, h2, ?_⟩
    rw [← sines_iff (by simpa) hb hc, neg_l, neg_r]
    constructor <;> linarith
  · refine ⟨a, b, -c, ha, hb, by simpa, h0, h1, by simpa, ?_⟩
    rw [← sines_iff ha hb (by simpa), neg_l, neg_r]
    constructor <;> linarith
  · refine ⟨a, -b, c, ha, by simpa, hc, h0, by simpa, h2, ?_⟩
    rw [← sines_iff ha (by simpa) hc, neg_l, neg_r]
    constructor <;> linarith
  · exact ⟨a, b, c, ha, hb, hc, h0, h1, h2, (sines_iff ha hb hc).1 ⟨p, q⟩⟩

/-- The three points `O + Ra²`, `O + Rb²`, `O + Rc²` are the corners of a triangle. -/
theorem exists_triangle (O : ℂ) {R : ℝ} (hR : 0 < R) {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hs : ‖a + b + c‖ < 1) : ∃ T : Triangle ℝ ℂ, T.points 0 = O + R * a ^ 2 ∧
      T.points 1 = O + R * b ^ 2 ∧ T.points 2 = O + R * c ^ 2 := by
  obtain ⟨p1, p2⟩ := (sines_iff ha hb hc).2 hs
  have R0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hne {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : sn u v ≠ 0) :
      O + R * u ^ 2 ≠ O + R * v ^ 2 := by
    intro h3
    have h4 : u ^ 2 - v ^ 2 = 0 := by
      apply mul_left_cancel₀ R0; linear_combination h3
    have h5 := norm_sq_sub_sq hu hv
    rw [h4, norm_zero] at h5
    exact h (abs_eq_zero.1 (by linarith))
  have n1 := hne ha hb (left_ne_zero_of_mul p1.ne')
  have n2 := hne hb hc (right_ne_zero_of_mul p1.ne')
  have n3 := hne hc ha (right_ne_zero_of_mul p2.ne')
  have hd {u : ℂ} (hu : ‖u‖ = 1) : dist (O + R * u ^ 2) O = R := by
    simp [hu, abs_of_pos hR]
  have hcos : EuclideanGeometry.Cospherical
      ({O + R * a ^ 2, O + R * b ^ 2, O + R * c ^ 2} : Set ℂ) :=
    ⟨O, R, by rintro _ (rfl | rfl | rfl); exacts [hd ha, hd hb, hd hc]⟩
  exact ⟨⟨_, hcos.affineIndependent_of_ne n1 n3.symm n2⟩, rfl, rfl, rfl⟩

/-! ### Euler's problem -/

/-- Euler's two conditions, with `D = H + O − 2I`: they are `0 < ‖D‖ < IO`. -/
theorem conditions_iff_norm (O H I : ℂ) :
    (2 * dist H I ^ 2 + dist I O ^ 2 < dist H O ^ 2 ∧
      dist H O ^ 2 < 2 * dist H I ^ 2 + 2 * dist I O ^ 2) ↔
      ‖H + O - 2 * I‖ < ‖I - O‖ ∧ H + O - 2 * I ≠ 0 := by
  have h1 : ‖H + O - 2 * I‖ < ‖I - O‖ ↔ ‖H + O - 2 * I‖ ^ 2 < ‖I - O‖ ^ 2 :=
    (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).symm
  have h2 : H + O - 2 * I ≠ 0 ↔ 0 < ‖H + O - 2 * I‖ ^ 2 := by
    rw [← norm_pos_iff, sq_pos_iff, norm_pos_iff, norm_ne_zero_iff]
  rw [h1, h2]
  simp only [dist_eq, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, add_re, add_im, mul_re,
    mul_im, re_ofNat, im_ofNat]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

theorem pairs_eq {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    a * b + b * c + c * a = a * b * c * conj (a + b + c) := by
  simp only [map_add]
  linear_combination (-b * c) * mul_conj_one ha - a * c * mul_conj_one hb -
    a * b * mul_conj_one hc

theorem norm_pairs {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖a * b + b * c + c * a‖ = ‖a + b + c‖ := by
  rw [pairs_eq ha hb hc]; simp [ha, hb, hc, -map_add]

/-- **Euler's problem has a solution exactly when his first two conditions hold**: there is a
triangle with the circumcentre `O`, the orthocentre `H` and the incentre `I`. The plane is `ℂ`. The
third condition of § 31 is not needed. -/
@[euler "E325, 120-121"]
theorem exists_triangle_iff {O H I : ℂ} (hne : H ≠ O) :
    (∃ T : Triangle ℝ ℂ, T.circumcenter = O ∧ T.orthocenter = H ∧ T.incenter = I) ↔
      2 * dist H I ^ 2 + dist I O ^ 2 < dist H O ^ 2 ∧
        dist H O ^ 2 < 2 * dist H I ^ 2 + 2 * dist I O ^ 2 := by
  rw [conditions_iff_norm]
  constructor
  · rintro ⟨T, rfl, rfl, rfl⟩
    obtain ⟨a, b, c, ha, hb, hc, h0, h1, h2, hs⟩ := exists_form T
    have hR := T.circumradius_pos
    obtain ⟨-, eH, eI⟩ := centres hR ha hb hc h0 h1 h2 hs
    have hD : T.orthocenter + T.circumcenter - 2 * T.incenter =
        T.circumradius * (a + b + c) ^ 2 := by rw [eH, eI]; ring
    have hJ : ‖T.incenter - T.circumcenter‖ = T.circumradius * ‖a + b + c‖ := by
      rw [← norm_pairs ha hb hc, eI, sub_sub_cancel_left, norm_neg, norm_mul, norm_real,
        Real.norm_of_nonneg hR.le]
    have h3 : a + b + c ≠ 0 := by
      intro h3
      have h4 := norm_pairs ha hb hc
      rw [h3, norm_zero, norm_eq_zero] at h4
      apply hne
      rw [eH]
      linear_combination (T.circumradius : ℂ) * ((a + b + c) * h3 - 2 * h4)
    have h5 : 0 < ‖a + b + c‖ := norm_pos_iff.2 h3
    refine ⟨?_, by rw [hD]; exact mul_ne_zero (ofReal_ne_zero.2 hR.ne') (pow_ne_zero 2 h3)⟩
    rw [hJ, hD, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hR.le]
    nlinarith [mul_pos hR h5]
  · rintro ⟨h1, h2⟩
    set D := H + O - 2 * I with hD
    set J := I - O with hJ
    have d0 : 0 < ‖D‖ := norm_pos_iff.2 h2
    have j0 : 0 < ‖J‖ := d0.trans h1
    obtain ⟨R, hR⟩ : ∃ R, R = ‖J‖ ^ 2 / ‖D‖ := ⟨_, rfl⟩
    have R0 : 0 < R := by rw [hR]; positivity
    have R0' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 R0.ne'
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (D / R) two_pos
    have nσ : ‖σ‖ = ‖D‖ / ‖J‖ := by
      rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, ← norm_pow, hσ, norm_div,
        norm_real, Real.norm_of_nonneg R0.le, hR]
      field_simp
    have σ1 : ‖σ‖ < 1 := by rw [nσ, div_lt_one j0]; exact h1
    have σ0 : conj σ ≠ 0 := by
      rw [ne_eq, map_eq_zero, ← norm_eq_zero, nσ]; positivity
    have hw : ‖-J / R / conj σ‖ = 1 := by
      rw [norm_div, norm_div, norm_neg, norm_conj, nσ, norm_real, Real.norm_of_nonneg R0.le, hR]
      field_simp
    obtain ⟨a, b, c, ha, hb, hc, e1, e2, -⟩ := exists_roots σ1 hw
    rw [div_mul_cancel₀ _ σ0] at e2
    have hs : ‖a + b + c‖ < 1 := by rwa [e1]
    obtain ⟨T, t0, t1, t2⟩ := exists_triangle O R0 ha hb hc hs
    obtain ⟨g1, g2, g3⟩ := centres R0 ha hb hc t0 t1 t2 hs
    refine ⟨T, g1, ?_, ?_⟩
    · rw [g2, show a ^ 2 + b ^ 2 + c ^ 2 = (a + b + c) ^ 2 - 2 * (a * b + b * c + c * a) by ring,
        e1, e2, hσ]
      field_simp
      rw [hD, hJ]; ring
    · rw [g3, e2]
      field_simp
      rw [hJ]; ring

/-- The same, with `G` the centre of gravity: `I` is inside the circle on the diameter `GH`, and is
not the centre of the nine-point circle. -/
@[euler "E325, 120-121"]
theorem exists_triangle_iff_circle {O H I : ℂ} (hne : H ≠ O) :
    (∃ T : Triangle ℝ ℂ, T.circumcenter = O ∧ T.orthocenter = H ∧ T.incenter = I) ↔
      inner ℝ (I - (O + (3⁻¹ : ℝ) • (H - O))) (I - H) < 0 ∧ I ≠ midpoint ℝ O H := by
  have h := conditions_iff (H - O) (I - O)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← dist_eq, ← dist_eq, ← dist_eq] at h
  rw [exists_triangle_iff hne, h, sub_sub, midpoint_eq_smul_add, ne_eq,
    sub_eq_iff_eq_add]
  have : (2⁻¹ : ℝ) • (H - O) + O = (⅟2 : ℝ) • (O + H) := by
    simp only [real_smul, invOf_eq_inv]; push_cast; ring
  rw [this]

/-- **There is only one**: two triangles with the same three centres, `O` and `H` being different,
have the same corners. -/
@[euler "E325, 120-121"]
theorem triangle_unique {T T' : Triangle ℝ ℂ} (hne : T.orthocenter ≠ T.circumcenter)
    (hO : T'.circumcenter = T.circumcenter) (hH : T'.orthocenter = T.orthocenter)
    (hI : T'.incenter = T.incenter) : Set.range T'.points = Set.range T.points := by
  suffices key : ∀ {T T' : Triangle ℝ ℂ}, T.orthocenter ≠ T.circumcenter →
      T'.circumcenter = T.circumcenter → T'.orthocenter = T.orthocenter →
      T'.incenter = T.incenter → Set.range T'.points ⊆ Set.range T.points from
    (key hne hO hH hI).antisymm (key (by rwa [hO, hH]) hO.symm hH.symm hI.symm)
  clear * -
  intro T T' hne hO hH hI
  obtain ⟨a, b, c, ha, hb, hc, h0, h1, h2, hs⟩ := exists_form T
  obtain ⟨a', b', c', ha', hb', hc', h0', h1', h2', hs'⟩ := exists_form T'
  have hR := T.circumradius_pos
  have hR' := T'.circumradius_pos
  obtain ⟨-, eH, eI⟩ := centres hR ha hb hc h0 h1 h2 hs
  obtain ⟨-, eH', eI'⟩ := centres hR' ha' hb' hc' h0' h1' h2' hs'
  rw [hO, hH] at eH'
  rw [hO, hI] at eI'
  rw [hO] at h0' h1' h2'
  generalize T.circumradius = R at *
  generalize T'.circumradius = R' at *
  have np := norm_pairs ha hb hc
  have np' := norm_pairs ha' hb' hc'
  have k1 : (R : ℂ) * (a + b + c) ^ 2 = R' * (a' + b' + c') ^ 2 := by
    linear_combination eH' - eH - 2 * (eI' - eI)
  have k2 : (R : ℂ) * (a * b + b * c + c * a) = R' * (a' * b' + b' * c' + c' * a') := by
    linear_combination eI - eI'
  have n1 := congrArg norm k1
  have n2 := congrArg norm k2
  simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg hR'.le] at n1 n2
  rw [np, np'] at n2
  have s0 : a + b + c ≠ 0 := by
    intro h3
    rw [h3, norm_zero, norm_eq_zero] at np
    apply hne
    rw [eH]
    linear_combination (R : ℂ) * ((a + b + c) * h3 - 2 * np)
  have s1 : 0 < ‖a + b + c‖ := norm_pos_iff.2 s0
  have hss : ‖a + b + c‖ = ‖a' + b' + c'‖ := by
    have : 0 < R * ‖a + b + c‖ := by positivity
    apply mul_left_cancel₀ this.ne'
    calc R * ‖a + b + c‖ * ‖a + b + c‖ = R' * ‖a' + b' + c'‖ ^ 2 := by rw [← n1]; ring
      _ = R * ‖a + b + c‖ * ‖a' + b' + c'‖ := by rw [n2]; ring
  have hRR : R = R' := by
    rw [← hss] at n2; exact mul_right_cancel₀ s1.ne' n2
  subst hRR
  have R0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have k3 := mul_left_cancel₀ R0 k1
  have k4 := mul_left_cancel₀ R0 k2
  obtain ⟨ε, hε, k5⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ a' + b' + c' = ε * (a + b + c) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 k3 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεc : conj ε = ε := by rcases hε with rfl | rfl <;> simp
  have k6 : a' * b' * c' = ε * (a * b * c) := by
    have h3 := pairs_eq ha hb hc
    have h4 := pairs_eq ha' hb' hc'
    rw [← k4, h3, k5, map_mul, hεc] at h4
    apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 s0)
    linear_combination (-ε) * h4 - a' * b' * c' * conj (a + b + c) * hε2
  have hroot (z : ℂ) (hz : (z - a') * (z - b') * (z - c') = 0) :
      z ^ 2 = a ^ 2 ∨ z ^ 2 = b ^ 2 ∨ z ^ 2 = c ^ 2 := by
    have h3 : (ε * z - a) * (ε * z - b) * (ε * z - c) = 0 := by
      have : ε ^ 3 = ε := by linear_combination ε * hε2
      linear_combination ε * hz + z ^ 3 * this + ε * z ^ 2 * k5 + ε * z * k4 + ε * k6 +
        (a * b * c) * hε2
    have h4 {u : ℂ} (h : ε * z - u = 0) : z ^ 2 = u ^ 2 := by
      linear_combination (ε * z + u) * h - z ^ 2 * hε2
    rcases mul_eq_zero.1 h3 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (h4 h)
      · exact Or.inr (Or.inl (h4 h))
    · exact Or.inr (Or.inr (h4 h))
  have hin {z : ℂ} (hz : (z - a') * (z - b') * (z - c') = 0) :
      T.circumcenter + R * z ^ 2 ∈ Set.range T.points := by
    rcases hroot z hz with h | h | h
    · exact ⟨0, by rw [h0, h]⟩
    · exact ⟨1, by rw [h1, h]⟩
    · exact ⟨2, by rw [h2, h]⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · simpa only [Fin.zero_eta, h0'] using hin (z := a') (by ring)
  · simpa only [Fin.mk_one, h1'] using hin (z := b') (by ring)
  · simpa only [Fin.reduceFinMk, h2'] using hin (z := c') (by ring)


/-! ### The case `H = O`: the equilateral triangles -/

/-- Three points of the unit circle with the sum zero: the sum of their products in pairs is
zero. -/
theorem pairs_eq_zero {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : u + v + w = 0) : u * v + v * w + w * u = 0 := by
  rw [pairs_eq hu hv hw, h, map_zero, mul_zero]

/-- Three different points of the unit circle are the corners of an equilateral triangle exactly
when their sum is zero. -/
theorem equal_sides_iff {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (‖u - v‖ = ‖v - w‖ ∧ ‖v - w‖ = ‖w - u‖) ↔ u + v + w = 0 := by
  have cu := mul_conj_one hu
  have cv := mul_conj_one hv
  have cw := mul_conj_one hw
  constructor
  · have sq {x y : ℂ} (h : ‖x‖ = ‖y‖) : x * conj x = y * conj y := by
      rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, h]
    rintro ⟨h1, h2⟩
    have k1 := sq h1
    have k2 := sq h2
    simp only [map_sub] at k1 k2
    have e1 : (u - w) * (u * w - v ^ 2) = 0 := by
      linear_combination (-(u * v * w)) * k1 + (u * v * w - v ^ 2 * w) * cu +
        (u * w ^ 2 - u ^ 2 * w) * cv + (u * v ^ 2 - u * v * w) * cw
    have e2 : (v - u) * (v * u - w ^ 2) = 0 := by
      linear_combination (-(u * v * w)) * k2 + (u * v * w - w ^ 2 * u) * cv +
        (v * u ^ 2 - v ^ 2 * u) * cw + (v * w ^ 2 - u * v * w) * cu
    have f1 : u * w - v ^ 2 = 0 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 huw)
    have f2 : v * u - w ^ 2 = 0 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 huv.symm)
    have f3 : v ^ 2 + v * w + w ^ 2 = 0 := by
      refine (mul_eq_zero.1 (?_ : (v - w) * (v ^ 2 + v * w + w ^ 2) = 0)).resolve_left
        (sub_ne_zero.2 hvw)
      linear_combination (-v) * f1 + w * f2
    have w0 : w ≠ 0 := by rintro rfl; simp at hw
    apply mul_left_cancel₀ w0
    linear_combination f3 + f1
  · intro h
    have p := pairs_eq_zero hu hv hw h
    have g1 : (v - w) * u = v * (u - v) := by
      linear_combination v * h - p
    have g2 : (w - u) * v = u * (u - v) := by
      linear_combination (-u) * h + p
    have n1 := congrArg norm g1
    have n2 := congrArg norm g2
    simp only [norm_mul, hu, hv, mul_one, one_mul] at n1 n2
    exact ⟨n1.symm, n1.trans n2.symm⟩

/-- The corners of a triangle, the circumcentre being `O`, and its orthocentre and incentre. -/
theorem form_centres (T : Triangle ℝ ℂ) : ∃ u v w : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
    T.points 0 = T.circumcenter + T.circumradius * u ∧
    T.points 1 = T.circumcenter + T.circumradius * v ∧
    T.points 2 = T.circumcenter + T.circumradius * w ∧
    T.orthocenter = T.circumcenter + T.circumradius * (u + v + w) ∧
    (T.incenter = T.circumcenter ↔ u + v + w = 0) := by
  obtain ⟨a, b, c, ha, hb, hc, h0, h1, h2, hs⟩ := exists_form T
  have hR := T.circumradius_pos
  obtain ⟨-, eH, eI⟩ := centres hR ha hb hc h0 h1 h2 hs
  refine ⟨a ^ 2, b ^ 2, c ^ 2, by simp [ha], by simp [hb], by simp [hc], h0, h1, h2, eH, ?_⟩
  have R0 : (T.circumradius : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have np := norm_pairs ha hb hc
  rw [eI, sub_eq_self, mul_eq_zero, or_iff_right R0]
  constructor
  · intro h
    have s0 : a + b + c = 0 := by rwa [h, norm_zero, eq_comm, norm_eq_zero] at np
    linear_combination (a + b + c) * s0 - 2 * h
  · intro h
    have k : (a + b + c) ^ 2 = 2 * (a * b + b * c + c * a) := by linear_combination h
    have n := congrArg norm k
    rw [norm_pow, norm_mul, np] at n
    have : ‖a + b + c‖ = 0 := by norm_num at n; nlinarith [norm_nonneg (a + b + c)]
    rw [norm_eq_zero] at this
    rw [this] at k
    linear_combination -k / 2

/-- **p. 103, § 2; p. 119, § 28**: the orthocentre is the circumcentre exactly when the triangle is
equilateral. -/
@[euler "E325, 103"]
theorem orthocenter_eq_circumcenter_iff (T : Triangle ℝ ℂ) :
    T.orthocenter = T.circumcenter ↔ dist (T.points 0) (T.points 1) =
      dist (T.points 1) (T.points 2) ∧ dist (T.points 1) (T.points 2) =
        dist (T.points 2) (T.points 0) := by
  obtain ⟨u, v, w, hu, hv, hw, h0, h1, h2, eH, -⟩ := form_centres T
  have hR := T.circumradius_pos
  have R0 : (T.circumradius : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hd (x y : ℂ) : dist (T.circumcenter + T.circumradius * x)
      (T.circumcenter + T.circumradius * y) = T.circumradius * ‖x - y‖ := by
    rw [dist_eq, show T.circumcenter + T.circumradius * x -
      (T.circumcenter + T.circumradius * y) = T.circumradius * (x - y) by ring, norm_mul,
      norm_real, Real.norm_of_nonneg hR.le]
  have hne {i j : Fin 3} {x y : ℂ} (hij : i ≠ j) (hi : T.points i = T.circumcenter +
      T.circumradius * x) (hj : T.points j = T.circumcenter + T.circumradius * y) : x ≠ y := by
    rintro rfl; exact hij (T.independent.injective (hi.trans hj.symm))
  rw [eH, add_eq_left, mul_eq_zero, or_iff_right R0, ← equal_sides_iff hu hv hw
    (hne (by decide) h0 h1) (hne (by decide) h0 h2) (hne (by decide) h1 h2), h0, h1, h2, hd, hd,
    hd]
  simp only [mul_right_inj' hR.ne']

/-- **p. 103, § 2; p. 119, § 28**: the incentre is the circumcentre exactly when the orthocentre
is; then all the centres are one point. -/
@[euler "E325, 103"]
theorem incenter_eq_circumcenter_iff (T : Triangle ℝ ℂ) :
    T.incenter = T.circumcenter ↔ T.orthocenter = T.circumcenter := by
  obtain ⟨u, v, w, -, -, -, -, -, -, eH, eI⟩ := form_centres T
  have R0 : (T.circumradius : ℂ) ≠ 0 := ofReal_ne_zero.2 T.circumradius_pos.ne'
  rw [eI, eH, add_eq_left, mul_eq_zero, or_iff_right R0]

/-- The equilateral triangle with the centre `O`, the radius `R` and the corner `O + Ru`: its
three centres are `O`. -/
theorem exists_equilateral (O : ℂ) {R : ℝ} (hR : 0 < R) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ T : Triangle ℝ ℂ, T.points 0 = O + R * u ∧ T.circumradius = R ∧
      T.circumcenter = O ∧ T.orthocenter = O ∧ T.incenter = O := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = -1 / 2 + (√3 / 2 : ℝ) * Complex.I := ⟨_, rfl⟩
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have e : ω ^ 2 + ω + 1 = 0 := by
    rw [hω]; push_cast
    linear_combination (Complex.I ^ 2 / 4) * h3 + (3 / 4) * I_sq
  have e3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * e
  have nω : ‖ω‖ = 1 := by
    have : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, e3, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by norm_num)).1 this
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
  have ns : ‖s‖ = 1 := by
    have : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs, hu]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 this
  have sum0 : s + s * ω + s * ω ^ 2 = 0 := by linear_combination s * e
  have hsum : ‖s + s * ω + s * ω ^ 2‖ < 1 := by rw [sum0, norm_zero]; norm_num
  have nb : ‖s * ω‖ = 1 := by rw [norm_mul, ns, nω, one_mul]
  have nc : ‖s * ω ^ 2‖ = 1 := by rw [norm_mul, norm_pow, ns, nω, one_pow, one_mul]
  obtain ⟨T, t0, t1, t2⟩ := exists_triangle O hR ns nb nc hsum
  obtain ⟨g1, g2, g3⟩ := centres hR ns nb nc t0 t1 t2 hsum
  have hrad : T.circumradius = R := by
    have := T.dist_circumcenter_eq_circumradius 0
    rw [t0, g1] at this
    rw [← this]; simp [ns, abs_of_pos hR]
  refine ⟨T, by rw [t0, hs], hrad, g1, ?_, ?_⟩
  · rw [g2]; linear_combination (R : ℂ) * s ^ 2 * e + (R : ℂ) * s ^ 2 * ω * e3
  · rw [g3]; linear_combination (-(R : ℂ) * s ^ 2) * e - (R : ℂ) * s ^ 2 * e3

/-- **p. 103, § 2: all equilateral triangles satisfy the problem alike.** When `H = O`, there is a
triangle with the centres `O`, `H`, `I` exactly when `I = O`; and every triangle with these
centres is equilateral. -/
@[euler "E325, 103"]
theorem exists_triangle_iff_of_eq {O I : ℂ} :
    (∃ T : Triangle ℝ ℂ, T.circumcenter = O ∧ T.orthocenter = O ∧ T.incenter = I) ↔ I = O := by
  constructor
  · rintro ⟨T, hO, hH, hI⟩
    rw [← hI, ← hO]
    exact (incenter_eq_circumcenter_iff T).2 (hH.trans hO.symm)
  · rintro rfl
    obtain ⟨T, -, -, h⟩ := exists_equilateral I one_pos (u := 1) (by simp)
    exact ⟨T, h⟩

/-- **Euler's problem, all cases**: there is a triangle with the circumcentre `O`, the
orthocentre `H` and the incentre `I` exactly when the first two conditions of § 31 hold, or when
the three points are one. -/
@[euler "E325, 120-121"]
theorem exists_triangle_iff_all {O H I : ℂ} :
    (∃ T : Triangle ℝ ℂ, T.circumcenter = O ∧ T.orthocenter = H ∧ T.incenter = I) ↔
      (2 * dist H I ^ 2 + dist I O ^ 2 < dist H O ^ 2 ∧
        dist H O ^ 2 < 2 * dist H I ^ 2 + 2 * dist I O ^ 2) ∨ (H = O ∧ I = O) := by
  rcases eq_or_ne H O with rfl | hne
  · rw [exists_triangle_iff_of_eq, dist_self]
    have : ¬ 2 * dist H I ^ 2 + dist I H ^ 2 < 0 ^ 2 := by
      rw [not_lt, zero_pow two_ne_zero]; positivity
    simp only [this, false_and, true_and, false_or]
  · rw [exists_triangle_iff hne]
    simp only [hne, false_and, or_false]

/-- **p. 103, § 2: when `H = O` the triangle is not determined**: there is another triangle, twice
as large, with the same three centres. -/
@[euler "E325, 103"]
theorem triangle_not_unique {T : Triangle ℝ ℂ} (h : T.orthocenter = T.circumcenter) :
    ∃ T' : Triangle ℝ ℂ, T'.circumcenter = T.circumcenter ∧ T'.orthocenter = T.orthocenter ∧
      T'.incenter = T.incenter ∧ Set.range T'.points ≠ Set.range T.points := by
  have hR := T.circumradius_pos
  obtain ⟨T', t0, -, g1, g2, g3⟩ :=
    exists_equilateral T.circumcenter (R := 2 * T.circumradius) (by positivity) (u := 1) (by simp)
  refine ⟨T', g1, by rw [g2, h], by rw [g3, (incenter_eq_circumcenter_iff T).2 h], fun he ↦ ?_⟩
  obtain ⟨i, hi⟩ : T'.points 0 ∈ Set.range T.points := he ▸ ⟨0, rfl⟩
  have := T.dist_circumcenter_eq_circumradius i
  rw [hi, t0] at this
  simp [abs_of_pos hR] at this
  linarith

/-- **Uniqueness, all cases**: the three centres determine the triangle exactly when `H ≠ O`. -/
@[euler "E325, 120-121"]
theorem triangle_unique_iff (T : Triangle ℝ ℂ) :
    (∀ T' : Triangle ℝ ℂ, T'.circumcenter = T.circumcenter → T'.orthocenter = T.orthocenter →
      T'.incenter = T.incenter → Set.range T'.points = Set.range T.points) ↔
      T.orthocenter ≠ T.circumcenter := by
  refine ⟨fun hu h ↦ ?_, fun hne T' ↦ triangle_unique hne⟩
  obtain ⟨T', g1, g2, g3, hne⟩ := triangle_not_unique h
  exact hne (hu T' g1 g2 g3)

end Euler.E325
