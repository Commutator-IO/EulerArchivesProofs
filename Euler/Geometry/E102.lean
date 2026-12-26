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
# Euler, E102: the genera of the lines of the fourth order (§§ 263, 264 and 267)

Leonhard Euler, *Introductio in analysin infinitorum*, tomus secundus, Lausanne 1748, chapter XI,
« De lineis quarti ordinis », pp. 139–149.

**What the pages state.** Euler sorts the curves of the fourth order by their infinite branches and
counts 146 genera. An asymptote is of the species `u = A/t`, `u = A/tt`, … when the distance `u`
from the curve to the line decreases so with the distance `t` along it.

* § 263: of two parallel asymptotes, both are of the species `u = A/t` (genus X) if the coefficient
  `g` of `x` is not zero, and both of the species `u = A/tt` (genus XI) if it is.
* § 264: genus XXIII has two asymptotes `u = A/tt` and two `u = A/t³`.
* § 267: a hyperbolic asymptote is of the species `u = A/t` unless `e³ + aade + a³g = 0`.

**What this file proves.** Three slips, so that the count of 146 is not exact.

* § 263: for the asymptote `y = c` the condition is not on `g` but on `dc − 2mc³ + g`
  (`first_order`, `second_order`). It may hold for one asymptote and not for the other. The curve
  `y⁴ + x²y² − x² + yx + x + 3 = 0`, which does not split (`quartic_irreducible`), has one asymptote
  `u = A/t` and a parallel one `u = A/tt` (`missing_genus`) and no other infinite branch
  (`no_other_branch`). This genus is not in Euler's list.
* § 264: genus XXIII does not exist (`genus_XXIII`).
* § 267: the sign of `g` is wrong, `e³ + aade − a³g` is meant (`section_267`).

**A slip.** P. 37: nine points do not always determine a line of the third order (`page_37`).

**Two more slips.** P. 130: the centre of a line of the third order (`page_130`). P. 286: the values
of `2^√2` and `10^√2` (`page_286`).


**A slip on p. 275.** For the equations of the fourth degree solved by a circle and a parabola the
coefficient of `x` is printed with `4fh(b + g)`. It is `8fh(b + g)` (`page_275`).


**Double points (§ 300, p. 164).** A line of the fourth order is said to have at most two double
points. The line `xxyy + xx + yy = 2xy(x + y + 1)` does not split (`three_irreducible`) and has
three, two of them at infinity (`page_164`).

**Limits.** An asymptote is taken as given with a branch of the curve, that is with functions
`x(i)`, `y(i)` on the curve that go to infinity along it. In § 264 the oblique asymptotes are
written `y = mx − s` and `y = nx − r`, with `a = r + s` and `b = −(rm + sn)`; since `m ≠ n` this is
no restriction on `a` and `b`. The right number of genera is not determined. Euler himself says in
§ 265 that he cannot affirm that all his genera are real, and leaves the correction to others.
-/

open Filter Topology Bornology Polynomial

namespace Euler.E102

variable {ι : Type*} {l : Filter ι}

/-! ### Limits along a branch -/

theorem inv_zero {X : ι → ℝ} (hX : Tendsto X l (cobounded ℝ)) :
    Tendsto (fun i ↦ (X i)⁻¹) l (𝓝 0) :=
  tendsto_inv₀_cobounded.comp hX

theorem ne_zero {X : ι → ℝ} (hX : Tendsto X l (cobounded ℝ)) : ∀ᶠ i in l, X i ≠ 0 :=
  hX.eventually (eventually_ne_cobounded 0)

/-- If `uv → P` and `v → q ≠ 0`, then `u → P/q`. -/
theorem quot {u v : ι → ℝ} {P q : ℝ} (h : Tendsto (fun i ↦ u i * v i) l (𝓝 P))
    (hv : Tendsto v l (𝓝 q)) (hq : q ≠ 0) : Tendsto u l (𝓝 (P / q)) := by
  refine (h.div hv hq).congr' ?_
  filter_upwards [hv.eventually_ne hq] with i hi
  exact mul_div_cancel_right₀ _ hi

/-- A polynomial expression in `Y → c` and `T → 0`. -/
theorem lim₂ {Y T : ι → ℝ} {c : ℝ} (hY : Tendsto Y l (𝓝 c)) (hT : Tendsto T l (𝓝 0))
    {F : ℝ → ℝ → ℝ} (hF : Continuous fun z : ℝ × ℝ ↦ F z.1 z.2) :
    Tendsto (fun i ↦ F (Y i) (T i)) l (𝓝 (F c 0)) :=
  (hF.tendsto (c, 0)).comp (hY.prodMk_nhds hT)

/-! ### § 263: two parallel asymptotes -/

/-- The left side of the equation of § 263 with `b = 0`; `n` is written for `nn` and `k` for the
coefficient `c` of `yy`. -/
def caseIII (m n a k d e f g h x y : ℝ) : ℝ :=
  y ^ 2 * (y ^ 2 - 2 * m * y * x + n * x ^ 2) + a * y * x ^ 2 + k * y ^ 2 + d * y * x + e * x ^ 2 +
    f * y + g * x + h

/-- **§ 263, p. 143**: on a branch with `y → c`, where `c` and `c'` are the two roots of
`nny² + ay + e`, the limit of `x(y − c)`. The asymptote is of the species `u = A/t` exactly when
`dc − 2mc³ + g` is not zero; Euler has `g`. -/
@[euler "E102, 143"]
theorem first_order {m n a k d e f g h c c' : ℝ} (hn : n ≠ 0) (hc : c ≠ c')
    (ha : a = -n * (c + c')) (he : e = n * c * c') {X Y : ι → ℝ} (hX : Tendsto X l (cobounded ℝ))
    (hY : Tendsto Y l (𝓝 c)) (hC : ∀ᶠ i in l, caseIII m n a k d e f g h (X i) (Y i) = 0) :
    Tendsto (fun i ↦ X i * (Y i - c)) l
      (𝓝 (-(d * c - 2 * m * c ^ 3 + g) / (n * (c - c')))) := by
  have hv : Tendsto (fun i ↦ n * (Y i - c')) l (𝓝 (n * (c - c'))) := (hY.sub_const _).const_mul _
  refine quot ?_ hv (mul_ne_zero hn (sub_ne_zero.2 hc))
  have := lim₂ hY (inv_zero hX)
    (F := fun y t ↦ -(d * y - 2 * m * y ^ 3 + g) - t * (y ^ 4 + k * y ^ 2 + f * y + h))
    (by fun_prop)
  simp only [zero_mul, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [ne_zero hX, hC] with i hi h1
  simp only [caseIII, ha, he] at h1
  field_simp
  linear_combination -h1

/-- **§ 263, p. 143**: when `dc − 2mc³ + g = 0`, the limit of `x²(y − c)`. -/
@[euler "E102, 143"]
theorem second_order {m n a k d e f g h c c' : ℝ} (hn : n ≠ 0) (hc : c ≠ c')
    (ha : a = -n * (c + c')) (he : e = n * c * c') (h0 : d * c - 2 * m * c ^ 3 + g = 0)
    {X Y : ι → ℝ} (hX : Tendsto X l (cobounded ℝ))
    (hY : Tendsto Y l (𝓝 c)) (hC : ∀ᶠ i in l, caseIII m n a k d e f g h (X i) (Y i) = 0) :
    Tendsto (fun i ↦ X i ^ 2 * (Y i - c)) l
      (𝓝 (-(c ^ 4 + k * c ^ 2 + f * c + h) / (n * (c - c')))) := by
  have hv : Tendsto (fun i ↦ n * (Y i - c')) l (𝓝 (n * (c - c'))) := (hY.sub_const _).const_mul _
  refine quot ?_ hv (mul_ne_zero hn (sub_ne_zero.2 hc))
  have h1 := first_order hn hc ha he hX hY hC
  rw [h0, neg_zero, zero_div] at h1
  have := lim₂ hY h1 (F := fun y t ↦ -(y ^ 4 + k * y ^ 2 + f * y + h) -
    t * (d - 2 * m * (y ^ 2 + y * c + c ^ 2))) (by fun_prop)
  simp only [zero_mul, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [hC] with i h2
  simp only [caseIII, ha, he] at h2
  linear_combination -h2 + X i * h0

/-- The curve `y⁴ + x²y² − x² + yx + x + 3 = 0`. -/
def quartic (x y : ℝ) : ℝ := caseIII 0 1 0 0 1 (-1) 0 1 3 x y

theorem quartic_eq (x y : ℝ) :
    quartic x y = y ^ 4 + x ^ 2 * y ^ 2 - x ^ 2 + y * x + x + 3 := by
  simp only [quartic, caseIII]; ring

theorem branch_upper {x : ℝ} (hx : 4 ≤ |x|) : ∃ y, 1 / 2 ≤ y ∧ y ≤ 2 ∧ quartic x y = 0 := by
  have hx' : 4 * |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
  have h1 := le_abs_self x
  have h2 := neg_abs_le x
  have hc : ContinuousOn (quartic x) (Set.Icc (1 / 2) 2) := by
    unfold quartic caseIII; fun_prop
  obtain ⟨y, hy, h⟩ := intermediate_value_Icc (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by
      rw [quartic_eq, quartic_eq]; constructor <;> nlinarith)
  exact ⟨y, hy.1, hy.2, h⟩

theorem branch_lower {x : ℝ} (hx : 4 ≤ |x|) : ∃ y, -2 ≤ y ∧ y ≤ -(1 / 2) ∧ quartic x y = 0 := by
  have hx' : 4 * |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
  have h1 := le_abs_self x
  have h2 := neg_abs_le x
  have hc : ContinuousOn (quartic x) (Set.Icc (-2) (-(1 / 2))) := by
    unfold quartic caseIII; fun_prop
  obtain ⟨y, hy, h⟩ := intermediate_value_Icc' (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by
      rw [quartic_eq, quartic_eq]; constructor <;> nlinarith)
  exact ⟨y, hy.1, hy.2, h⟩

/-- The ordinates of the curve are bounded. -/
theorem ordinate_le {x y : ℝ} (h : quartic x y = 0) : |y| ≤ 2 := by
  rw [quartic_eq] at h
  by_contra h'
  push Not at h'
  have h1 : 4 < y ^ 2 := by rw [← sq_abs]; nlinarith
  nlinarith [sq_nonneg (y + 2 * x), sq_nonneg (x + 1), sq_nonneg (y ^ 2),
    mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ y ^ 2 - 4)]

/-- On all infinite branches `y² → 1`. -/
theorem sq_tendsto {X Y : ι → ℝ} (hX : Tendsto X l (cobounded ℝ))
    (hC : ∀ᶠ i in l, quartic (X i) (Y i) = 0) : Tendsto (fun i ↦ Y i ^ 2) l (𝓝 1) := by
  have hz := inv_zero hX
  have h4 : Tendsto (fun i ↦ (X i)⁻¹ * (-(Y i ^ 4 * (X i)⁻¹) - Y i - 1 - 3 * (X i)⁻¹)) l (𝓝 0) := by
    refine hz.zero_mul_isBoundedUnder_le ⟨30, ?_⟩
    rw [eventually_map]
    filter_upwards [hC, hz.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with i h1 h2
    replace h1 := ordinate_le h1
    rw [dist_zero_right, Real.norm_eq_abs] at h2
    have h3 : |Y i ^ 4 * (X i)⁻¹| ≤ 16 * 1 := by
      rw [abs_mul, abs_pow]
      have : |Y i| ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h1 4
      exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by norm_num)
    rw [abs_le] at h1 h2 h3
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h5 := h4.const_add 1
  rw [add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [ne_zero hX, hC] with i hi h
  rw [quartic_eq] at h
  field_simp
  linear_combination -h

/-- **§ 263, p. 143**: a genus is missing. The curve `y⁴ + x²y² − x² + yx + x + 3 = 0` has two
parallel asymptotes, `y = 1` of the species `u = A/t` and `y = −1` of the species `u = A/tt`, on
both sides. -/
@[euler "E102, 143"]
theorem missing_genus :
    (∃ Y : ℝ → ℝ, (∀ x, 4 ≤ |x| → quartic x (Y x) = 0) ∧ Tendsto Y (cobounded ℝ) (𝓝 1) ∧
      Tendsto (fun x ↦ x * (Y x - 1)) (cobounded ℝ) (𝓝 (-1))) ∧
    (∃ Y : ℝ → ℝ, (∀ x, 4 ≤ |x| → quartic x (Y x) = 0) ∧ Tendsto Y (cobounded ℝ) (𝓝 (-1)) ∧
      Tendsto (fun x ↦ x ^ 2 * (Y x - -1)) (cobounded ℝ) (𝓝 2)) := by
  have h4 : ∀ᶠ x : ℝ in cobounded ℝ, 4 ≤ |x| :=
    (tendsto_norm_cobounded_atTop (E := ℝ)).eventually_ge_atTop 4
  constructor
  · have : ∀ x : ℝ, ∃ y, 4 ≤ |x| → 1 / 2 ≤ y ∧ y ≤ 2 ∧ quartic x y = 0 := fun x ↦ by
      by_cases hx : 4 ≤ |x|
      · exact (branch_upper hx).imp fun _ h _ ↦ h
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose Y hY using this
    have hC : ∀ᶠ x in cobounded ℝ, quartic x (Y x) = 0 := h4.mono fun x hx ↦ (hY x hx).2.2
    have h1 : Tendsto Y (cobounded ℝ) (𝓝 1) := by
      have := (sq_tendsto tendsto_id hC).sqrt
      rw [Real.sqrt_one] at this
      exact this.congr' (h4.mono fun x hx ↦ Real.sqrt_sq (by linarith [(hY x hx).1]))
    refine ⟨Y, fun x hx ↦ (hY x hx).2.2, h1, ?_⟩
    have := first_order (c := 1) (c' := -1) one_ne_zero (by norm_num) (by norm_num) (by norm_num)
      tendsto_id h1 hC
    norm_num at this ⊢
    exact this
  · have : ∀ x : ℝ, ∃ y, 4 ≤ |x| → -2 ≤ y ∧ y ≤ -(1 / 2) ∧ quartic x y = 0 := fun x ↦ by
      by_cases hx : 4 ≤ |x|
      · exact (branch_lower hx).imp fun _ h _ ↦ h
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose Y hY using this
    have hC : ∀ᶠ x in cobounded ℝ, quartic x (Y x) = 0 := h4.mono fun x hx ↦ (hY x hx).2.2
    have h1 : Tendsto Y (cobounded ℝ) (𝓝 (-1)) := by
      have := (sq_tendsto tendsto_id hC).sqrt.neg
      rw [Real.sqrt_one] at this
      refine this.congr' (h4.mono fun x hx ↦ ?_)
      rw [Real.sqrt_sq_eq_abs, abs_of_neg (by linarith [(hY x hx).2.1]), neg_neg]
    refine ⟨Y, fun x hx ↦ (hY x hx).2.2, h1, ?_⟩
    have := second_order (c := -1) (c' := 1) one_ne_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) tendsto_id h1 hC
    norm_num at this ⊢
    exact this

/-- Every infinite branch of that curve goes along one of the two asymptotes. -/
@[euler "E102, 143"]
theorem no_other_branch {X Y : ι → ℝ} (hC : ∀ i, quartic (X i) (Y i) = 0) :
    (∀ i, |Y i| ≤ 2) ∧ (Tendsto X l (cobounded ℝ) → Tendsto (fun i ↦ Y i ^ 2) l (𝓝 1)) :=
  ⟨fun i ↦ ordinate_le (hC i), fun hX ↦ sq_tendsto hX (.of_forall hC)⟩

/-- As a polynomial in `x` with coefficients in `ℝ[y]`, the curve does not split: it is a line of
the fourth order and not two of lower orders. -/
@[euler "E102, 143"]
theorem quartic_irreducible : Irreducible
    (C (X ^ 2 - 1 : ℝ[X]) * X ^ 2 + C (X + 1 : ℝ[X]) * X + C (X ^ 4 + 3 : ℝ[X])) := by
  have ha : (X ^ 2 - 1 : ℝ[X]) ≠ 0 := fun h ↦ by simpa using congrArg (eval 0) h
  have hdeg := natDegree_quadratic (b := (X + 1 : ℝ[X])) (c := (X ^ 4 + 3 : ℝ[X])) ha
  have h0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; norm_num)
  have unit : ∀ r : ℝ[X], r ∣ X + 1 → r ∣ X ^ 4 + 3 → IsUnit r := fun r h1 h2 ↦ by
    have h3 : r ∣ C 4 := by
      have : (C 4 : ℝ[X]) = X ^ 4 + 3 - (X + 1) * (X ^ 3 - X ^ 2 + X - 1) := by
        rw [show (C 4 : ℝ[X]) = 4 from rfl]; ring
      rw [this]
      exact dvd_sub h2 (h1.mul_right _)
    exact isUnit_of_dvd_unit h3 (isUnit_C.2 (by norm_num))
  have const : ∀ q r : ℝ[X][X], C (X ^ 2 - 1 : ℝ[X]) * X ^ 2 + C (X + 1 : ℝ[X]) * X +
      C (X ^ 4 + 3 : ℝ[X]) = q * r → q.natDegree = 0 → IsUnit q := fun q r h hq ↦ by
    rw [eq_C_of_natDegree_eq_zero hq] at h ⊢
    refine isUnit_C.2 (unit _ ⟨r.coeff 1, ?_⟩ ⟨r.coeff 0, ?_⟩)
    · have := congrArg (fun p : ℝ[X][X] ↦ p.coeff 1) h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at this
      simpa using this
    · have := congrArg (fun p : ℝ[X][X] ↦ p.coeff 0) h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at this
      simpa using this
  refine ⟨fun h ↦ ?_, fun q r h ↦ ?_⟩
  · have := natDegree_eq_zero_of_isUnit h
    omega
  by_cases hq : q.natDegree = 0
  · exact .inl (const q r h hq)
  by_cases hr : r.natDegree = 0
  · exact .inr (const r q (by rw [h, mul_comm]) hr)
  exfalso
  rw [h] at hdeg h0
  rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hdeg
  obtain ⟨u, v, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (show q.natDegree ≤ 1 by omega)
  obtain ⟨s, t, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (show r.natDegree ≤ 1 by omega)
  have e : ∀ x : ℝ, 24 * x ^ 2 + 6 * x + 628 =
      (u.eval 5 * x + v.eval 5) * (s.eval 5 * x + t.eval 5) := fun x ↦ by
    have := congrArg (fun p ↦ eval 5 (eval (C x) p)) h
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one,
      eval_ofNat] at this
    linarith
  have e0 := e 0
  have e1 := e 1
  have e2 := e (-1)
  nlinarith [sq_nonneg (u.eval 5 * t.eval 5 - v.eval 5 * s.eval 5)]

/-! ### § 264: four asymptotes -/

/-- The left side of the equation of § 264; `k` is written for the coefficient `c` of `yy`. -/
def caseIV (m n a b k d e f g h x y : ℝ) : ℝ :=
  y * x * (y - m * x) * (y - n * x) + a * y ^ 2 * x + b * y * x ^ 2 + k * y ^ 2 + d * y * x +
    e * x ^ 2 + f * y + g * x + h

section caseIV

variable {m n r s b k d e f g h : ℝ} {X Y : ι → ℝ}

theorem caseIV_symm (m n a b k d e f g h x y : ℝ) :
    caseIV m n a b k d e f g h x y = caseIV n m a b k d e f g h x y := by
  simp only [caseIV]; ring

/-- The asymptote `y = 0`. -/
theorem axis_x {a : ℝ} (hm : m ≠ 0) (hn : n ≠ 0) (hX : Tendsto X l (cobounded ℝ))
    (hY : Tendsto Y l (𝓝 0)) (hC : ∀ᶠ i in l, caseIV m n a b k d e f g h (X i) (Y i) = 0) :
    Tendsto (fun i ↦ X i * Y i) l (𝓝 (-e / (m * n))) ∧
      (e = 0 → Tendsto (fun i ↦ X i ^ 2 * Y i) l (𝓝 (-g / (m * n)))) := by
  have hT := inv_zero hX
  have hv := lim₂ hY hT (F := fun y t ↦ (y * t - m) * (y * t - n)) (by fun_prop)
  simp only [mul_zero, zero_sub, neg_mul_neg] at hv
  have h1 : Tendsto (fun i ↦ X i * Y i) l (𝓝 (-e / (m * n))) := by
    refine quot ?_ hv (mul_ne_zero hm hn)
    have := lim₂ hY hT (F := fun y t ↦ -e - (a * y ^ 2 * t + b * y + k * y ^ 2 * t ^ 2 + d * y * t +
      f * y * t ^ 2 + g * t + h * t ^ 2)) (by fun_prop)
    norm_num at this
    refine this.congr' ?_
    filter_upwards [ne_zero hX, hC] with i hi h1
    simp only [caseIV] at h1
    field_simp
    linear_combination -h1
  refine ⟨h1, ?_⟩
  rintro rfl
  rw [neg_zero, zero_div] at h1
  refine quot ?_ hv (mul_ne_zero hm hn)
  have h2 := lim₂ hY hT (F := fun y t ↦ -g - (a * y ^ 2 + k * y ^ 2 * t + d * y +
      f * y * t + h * t)) (by fun_prop)
  have := h2.sub (h1.const_mul b)
  norm_num at this
  refine this.congr' ?_
  filter_upwards [ne_zero hX, hC] with i hi h1
  simp only [caseIV] at h1
  field_simp
  linear_combination -h1

/-- The asymptote `x = 0`. -/
theorem axis_y {a : ℝ} (hY : Tendsto Y l (cobounded ℝ))
    (hX : Tendsto X l (𝓝 0)) (hC : ∀ᶠ i in l, caseIV m n a b k d e f g h (X i) (Y i) = 0) :
    Tendsto (fun i ↦ Y i * X i) l (𝓝 (-k)) ∧
      (k = 0 → Tendsto (fun i ↦ Y i ^ 2 * X i) l (𝓝 (-f))) := by
  have hT := inv_zero hY
  have hv := lim₂ hX hT (F := fun x t ↦ (1 - m * x * t) * (1 - n * x * t)) (by fun_prop)
  simp only [mul_zero, sub_zero, mul_one] at hv
  have h1 : Tendsto (fun i ↦ Y i * X i) l (𝓝 (-k)) := by
    rw [← div_one (-k)]
    refine quot ?_ hv one_ne_zero
    have := lim₂ hX hT (F := fun x t ↦ -k - (a * x + b * x ^ 2 * t + e * x ^ 2 * t ^ 2 + d * x * t +
      f * t + g * x * t ^ 2 + h * t ^ 2)) (by fun_prop)
    norm_num at this
    refine this.congr' ?_
    filter_upwards [ne_zero hY, hC] with i hi h1
    simp only [caseIV] at h1
    field_simp
    linear_combination -h1
  refine ⟨h1, ?_⟩
  rintro rfl
  rw [neg_zero] at h1
  rw [← div_one (-f)]
  refine quot ?_ hv one_ne_zero
  have h2 := lim₂ hX hT (F := fun x t ↦ -f - (b * x ^ 2 + e * x ^ 2 * t + d * x +
      g * x * t + h * t)) (by fun_prop)
  have := h2.sub (h1.const_mul a)
  norm_num at this
  refine this.congr' ?_
  filter_upwards [ne_zero hY, hC] with i hi h1
  simp only [caseIV] at h1
  field_simp
  linear_combination -h1

/-- The asymptote `y = mx − s`, where `a = r + s` and `b = −(rm + sn)`. -/
theorem oblique (hm : m ≠ 0) (hmn : m ≠ n) (hX : Tendsto X l (cobounded ℝ))
    (hL : Tendsto (fun i ↦ Y i - m * X i + s) l (𝓝 0))
    (hC : ∀ᶠ i in l, caseIV m n (r + s) (-(r * m + s * n)) k d e f g h (X i) (Y i) = 0) :
    Tendsto (fun i ↦ X i * (Y i - m * X i + s)) l
        (𝓝 (-(k * m ^ 2 + (d - r * s) * m + e) / (m * (m - n)))) ∧
      (k = 0 → d - r * s = 0 → e = 0 → Tendsto (fun i ↦ X i ^ 2 * (Y i - m * X i + s)) l
        (𝓝 (-(f * m + g) / (m * (m - n))))) := by
  have hT := inv_zero hX
  have hv := lim₂ hL hT (F := fun u t ↦ (m + (u - s) * t) * (m + (u - s) * t - n + r * t))
    (by fun_prop)
  simp only [mul_zero, add_zero] at hv
  have hq := mul_ne_zero hm (sub_ne_zero.2 hmn)
  constructor
  · refine quot ?_ hv hq
    have := lim₂ hL hT (F := fun u t ↦ -(k * (m + (u - s) * t) ^ 2 +
      (d - r * s) * (m + (u - s) * t) + e) - (f * (m + (u - s) * t) * t + g * t + h * t ^ 2))
      (by fun_prop)
    simp only [mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    refine this.congr' ?_
    filter_upwards [ne_zero hX, hC] with i hi h1
    simp only [caseIV] at h1
    field_simp
    linear_combination -h1
  · intro hk hd he
    refine quot ?_ hv hq
    have := lim₂ hL hT (F := fun u t ↦ -(f * (m + (u - s) * t) + g) - h * t) (by fun_prop)
    simp only [mul_zero, add_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [ne_zero hX, hC] with i hi h1
    simp only [caseIV, hk, he, sub_eq_zero.1 hd] at h1
    field_simp
    linear_combination -h1

/-- **§ 264, p. 145**: genus XXIII does not exist. Let a curve of § 264 have a branch along each of
its four asymptotes, and none of the four of the species `u = A/t`. Then the limits of `ttu` along
the four exist, and if two of them are zero, all four are: with two asymptotes of the species
`u = A/t³` the other two cannot be of the species `u = A/tt`. -/
@[euler "E102, 145"]
theorem genus_XXIII (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n) [l.NeBot] {X Y : Fin 4 → ι → ℝ}
    (hC : ∀ j, ∀ i, caseIV m n (r + s) (-(r * m + s * n)) k d e f g h (X j i) (Y j i) = 0)
    (h0 : Tendsto (X 0) l (cobounded ℝ)) (h0' : Tendsto (Y 0) l (𝓝 0))
    (h1 : Tendsto (Y 1) l (cobounded ℝ)) (h1' : Tendsto (X 1) l (𝓝 0))
    (h2 : Tendsto (X 2) l (cobounded ℝ))
    (h2' : Tendsto (fun i ↦ Y 2 i - m * X 2 i + s) l (𝓝 0))
    (h3 : Tendsto (X 3) l (cobounded ℝ))
    (h3' : Tendsto (fun i ↦ Y 3 i - n * X 3 i + r) l (𝓝 0))
    (s0 : Tendsto (fun i ↦ X 0 i * Y 0 i) l (𝓝 0))
    (s1 : Tendsto (fun i ↦ Y 1 i * X 1 i) l (𝓝 0))
    (s2 : Tendsto (fun i ↦ X 2 i * (Y 2 i - m * X 2 i + s)) l (𝓝 0)) :
    ∃ A : Fin 4 → ℝ,
      Tendsto (fun i ↦ X 0 i ^ 2 * Y 0 i) l (𝓝 (A 0)) ∧
      Tendsto (fun i ↦ Y 1 i ^ 2 * X 1 i) l (𝓝 (A 1)) ∧
      Tendsto (fun i ↦ X 2 i ^ 2 * (Y 2 i - m * X 2 i + s)) l (𝓝 (A 2)) ∧
      Tendsto (fun i ↦ X 3 i ^ 2 * (Y 3 i - n * X 3 i + r)) l (𝓝 (A 3)) ∧
      ∀ i j, i ≠ j → A i = 0 → A j = 0 → ∀ k, A k = 0 := by
  have a0 := axis_x hm hn h0 h0' (.of_forall (hC 0))
  have a1 := axis_y h1 h1' (.of_forall (hC 1))
  have a2 := oblique hm hmn h2 h2' (.of_forall (hC 2))
  have a3 := oblique (r := s) (s := r) (k := k) (d := d) (e := e) (f := f) (g := g) (h := h)
    hn hmn.symm h3 h3' (.of_forall fun i ↦ by
      rw [caseIV_symm, ← hC 3 i]; congr 1 <;> ring)
  have he : e = 0 := by
    have := tendsto_nhds_unique s0 a0.1
    rw [eq_comm, div_eq_zero_iff, neg_eq_zero] at this
    exact this.resolve_right (mul_ne_zero hm hn)
  have hk : k = 0 := neg_eq_zero.1 (tendsto_nhds_unique s1 a1.1).symm
  have hq := mul_ne_zero hm (sub_ne_zero.2 hmn)
  have hq' := mul_ne_zero hn (sub_ne_zero.2 hmn.symm)
  have hd : d - r * s = 0 := by
    have := tendsto_nhds_unique s2 a2.1
    rw [eq_comm, div_eq_zero_iff, neg_eq_zero, hk, he] at this
    have := this.resolve_right hq
    exact (mul_eq_zero.1 (by linarith : (d - r * s) * m = 0)).resolve_right hm
  refine ⟨![-g / (m * n), -f, -(f * m + g) / (m * (m - n)), -(f * n + g) / (n * (n - m))],
    a0.2 he, a1.2 hk, a2.2 hk hd he, a3.2 hk (by rw [mul_comm]; exact hd) he, ?_⟩
  have key : f = 0 → g = 0 → ∀ k, (![-g / (m * n), -f, -(f * m + g) / (m * (m - n)),
      -(f * n + g) / (n * (n - m))] : Fin 4 → ℝ) k = 0 := by
    rintro rfl rfl k
    fin_cases k <;> simp
  have e0 : -g / (m * n) = 0 → g = 0 := fun h ↦ by simpa [hm, hn] using h
  have e2 : -(f * m + g) / (m * (m - n)) = 0 → f * m + g = 0 := fun h ↦
    neg_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hq)
  have e3 : -(f * n + g) / (n * (n - m)) = 0 → f * n + g = 0 := fun h ↦
    neg_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hq')
  have p01 : g = 0 → f = 0 → ∀ k, (![-g / (m * n), -f, -(f * m + g) / (m * (m - n)),
      -(f * n + g) / (n * (n - m))] : Fin 4 → ℝ) k = 0 := fun a b ↦ key b a
  have p02 : ∀ q : ℝ, q ≠ 0 → g = 0 → f * q + g = 0 → f = 0 := fun q hq a b ↦ by
    rw [a, add_zero] at b
    exact (mul_eq_zero.1 b).resolve_right hq
  have p12 : ∀ q : ℝ, f = 0 → f * q + g = 0 → g = 0 := fun q a b ↦ by simpa [a] using b
  have p23 : f * m + g = 0 → f * n + g = 0 → f = 0 := fun a b ↦
    (mul_eq_zero.1 (by linarith : f * (m - n) = 0)).resolve_right (sub_ne_zero.2 hmn)
  intro i j hij hi hj
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false,
      Matrix.cons_val, neg_eq_zero] at hij hi hj
  · exact p01 (e0 hi) hj
  · exact p01 (e0 hi) (p02 m hm (e0 hi) (e2 hj))
  · exact p01 (e0 hi) (p02 n hn (e0 hi) (e3 hj))
  · exact p01 (e0 hj) hi
  · exact p01 (p12 m hi (e2 hj)) hi
  · exact p01 (p12 n hi (e3 hj)) hi
  · exact p01 (e0 hj) (p02 m hm (e0 hj) (e2 hi))
  · exact p01 (p12 m hj (e2 hi)) hj
  · exact p01 (p12 m (p23 (e2 hi) (e3 hj)) (e2 hi)) (p23 (e2 hi) (e3 hj))
  · exact p01 (e0 hj) (p02 n hn (e0 hj) (e3 hi))
  · exact p01 (p12 n hj (e3 hi)) hj
  · exact p01 (p12 m (p23 (e2 hj) (e3 hi)) (e2 hj)) (p23 (e2 hj) (e3 hi))

end caseIV

/-! ### § 267: three equal factors -/

/-- **§ 267, p. 147**: for `y³x + ayxx + cyy + dyx + exx + fy + gx + h = 0` the asymptote
`ay + e = 0` is of the species `u = A/t` unless `e³ + aade − a³g = 0`; the page has `+ a³g`. -/
@[euler "E102, 147"]
theorem section_267 {a k d e f g h : ℝ} (ha : a ≠ 0) {X Y : ι → ℝ}
    (hX : Tendsto X l (cobounded ℝ)) (hY : Tendsto Y l (𝓝 (-e / a)))
    (hC : ∀ i, Y i ^ 3 * X i + a * Y i * X i ^ 2 + k * Y i ^ 2 + d * Y i * X i + e * X i ^ 2 +
      f * Y i + g * X i + h = 0) :
    Tendsto (fun i ↦ X i * (a * Y i + e)) l (𝓝 ((e ^ 3 + a ^ 2 * d * e - a ^ 3 * g) / a ^ 3)) := by
  have := lim₂ hY (inv_zero hX)
    (F := fun y t ↦ -(y ^ 3 + d * y + g) - t * (k * y ^ 2 + f * y + h)) (by fun_prop)
  rw [show -((-e / a) ^ 3 + d * (-e / a) + g) - 0 * (k * (-e / a) ^ 2 + f * (-e / a) + h) =
    (e ^ 3 + a ^ 2 * d * e - a ^ 3 * g) / a ^ 3 by field_simp; ring] at this
  refine this.congr' ?_
  filter_upwards [ne_zero hX] with i hi
  have h1 := hC i
  field_simp
  linear_combination -h1

/-- **p. 37, § 80**: through nine points there is said to pass one line of the third order only.
Through the nine points `(i, k)`, `i, k = 0, 1, 2`, pass all the lines
`ax(x − 1)(x − 2) + by(y − 1)(y − 2) = 0`; the first two of them, `b = 0` and `a = 0`, are
different, since only one of them passes through `(0, 3)`. -/
@[euler "E102, 37"]
theorem page_37 : (∀ a b : ℝ, ∀ x ∈ ({0, 1, 2} : Set ℝ), ∀ y ∈ ({0, 1, 2} : Set ℝ),
      a * (x * (x - 1) * (x - 2)) + b * (y * (y - 1) * (y - 2)) = 0) ∧
    (0 * (0 - 1) * (0 - 2) : ℝ) = 0 ∧ (3 * (3 - 1) * (3 - 2) : ℝ) ≠ 0 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rintro a b x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> norm_num

set_option exponentiation.threshold 2000 in
/-- **p. 286, § 510**: the page has `2.665186` for `2^√2` and `25.955870` for `10^√2`. -/
@[euler "E102, 286"]
theorem page_286 : (2.66514 < (2 : ℝ) ^ √2 ∧ (2 : ℝ) ^ √2 < 2.66515) ∧
    (25.9545 < (10 : ℝ) ^ √2 ∧ (10 : ℝ) ^ √2 < 25.9548) := by
  have h1 : (1393 / 985 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < (577 / 408 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have lo : ∀ a b : ℝ, 1 < a → 0 < b → b ^ 985 < a ^ 1393 → b < a ^ √2 := by
    intro a b ha hb h
    refine lt_trans ?_ (Real.rpow_lt_rpow_of_exponent_lt ha h1)
    refine lt_of_pow_lt_pow_left₀ 985 (by positivity) ?_
    rw [← Real.rpow_natCast (a ^ _), ← Real.rpow_mul (by linarith),
      show (1393 / 985 * (985 : ℕ) : ℝ) = (1393 : ℕ) by norm_num, Real.rpow_natCast]
    exact h
  have up : ∀ a b : ℝ, 1 < a → 0 < b → a ^ 577 < b ^ 408 → a ^ √2 < b := by
    intro a b ha hb h
    refine lt_trans (Real.rpow_lt_rpow_of_exponent_lt ha h2) ?_
    refine lt_of_pow_lt_pow_left₀ 408 hb.le ?_
    rw [← Real.rpow_natCast (a ^ _), ← Real.rpow_mul (by linarith),
      show (577 / 408 * (408 : ℕ) : ℝ) = (577 : ℕ) by norm_num, Real.rpow_natCast]
    exact h
  refine ⟨⟨lo _ _ ?_ ?_ ?_, up _ _ ?_ ?_ ?_⟩, lo _ _ ?_ ?_ ?_, up _ _ ?_ ?_ ?_⟩ <;> norm_num

/-- **p. 130, § 244**: the curve `y³ + βy²x + γyx² + … + εyy + ζxy + …`. With the origin at the
centre `(p, q)` the terms `yy` and `xy` have to vanish, which gives `p` and `q`. The page has three
times this `q`. -/
@[euler "E102, 130"]
theorem page_130 {β γ ε ζ p q : ℝ} (h : 2 * β ^ 2 - 6 * γ ≠ 0) :
    (3 * q + β * p + ε = 0 ∧ 2 * β * q + 2 * γ * p + ζ = 0) ↔
      p = (3 * ζ - 2 * β * ε) / (2 * β ^ 2 - 6 * γ) ∧
      q = (-β * ζ + 2 * γ * ε) / (2 * β ^ 2 - 6 * γ) := by
  rw [eq_div_iff h, eq_div_iff h]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination 2 * β * h1 - 3 * h2, by linear_combination β * h2 - 2 * γ * h1⟩
  · rintro ⟨h1, h2⟩
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_left h
      linear_combination 3 * h2 + β * h1
    · refine (mul_eq_zero.1 ?_).resolve_left h
      linear_combination 2 * β * h2 + 2 * γ * h1

/-- **§ 493, p. 275**: a circle and a parabola; the ordinates being eliminated, the coefficient of
`x` has `8fh(b + g)`. -/
@[euler "E102, 275"]
theorem page_275 {a b c f g h x : ℝ} (hh : h ≠ 0) :
    (x - f) ^ 4 / (4 * h ^ 2) - (b + g) * (x - f) ^ 2 / h + (b + g) ^ 2 + (x - a) ^ 2 = c ^ 2 ↔
    x ^ 4 - 4 * f * x ^ 3 + (6 * f ^ 2 - 4 * h * (b + g) + 4 * h ^ 2) * x ^ 2 +
      (-4 * f ^ 3 + 8 * f * h * (b + g) - 8 * a * h ^ 2) * x + (f ^ 4 -
      4 * f ^ 2 * h * (b + g) + 4 * h ^ 2 * (b + g) ^ 2 + 4 * a ^ 2 * h ^ 2 - 4 * c ^ 2 * h ^ 2) =
      0 := by
  rw [← sub_eq_zero]
  have e : (x - f) ^ 4 / (4 * h ^ 2) - (b + g) * (x - f) ^ 2 / h + (b + g) ^ 2 + (x - a) ^ 2 -
      c ^ 2 = (x ^ 4 - 4 * f * x ^ 3 + (6 * f ^ 2 - 4 * h * (b + g) + 4 * h ^ 2) * x ^ 2 +
      (-4 * f ^ 3 + 8 * f * h * (b + g) - 8 * a * h ^ 2) * x + (f ^ 4 -
      4 * f ^ 2 * h * (b + g) + 4 * h ^ 2 * (b + g) ^ 2 + 4 * a ^ 2 * h ^ 2 -
      4 * c ^ 2 * h ^ 2)) / (4 * h ^ 2) := by
    field_simp
    ring
  rw [e, div_eq_zero_iff]
  simp [hh]

/-- A line of the fourth order, with the third coordinate `z` that is `1` for points not at
infinity. -/ def three (x y z : ℝ) : ℝ :=
  x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 - 2 * x * y * z * (x + y + z)

/-- **§ 300, p. 164**: the line has a double point at the beginning of the coordinates and one at
infinity on each axis: near to each of them its equation begins with the squares. -/
@[euler "E102, 164"]
theorem page_164 (u v t : ℝ) :
    three (t * u) (t * v) 1 =
      t ^ 2 * ((u - v) ^ 2 - 2 * t * u * v * (u + v) + t ^ 2 * u ^ 2 * v ^ 2) ∧
    three 1 (t * u) (t * v) =
      t ^ 2 * ((u - v) ^ 2 - 2 * t * u * v * (u + v) + t ^ 2 * u ^ 2 * v ^ 2) ∧
    three (t * u) 1 (t * v) =
      t ^ 2 * ((u - v) ^ 2 - 2 * t * u * v * (u + v) + t ^ 2 * u ^ 2 * v ^ 2) := by
  unfold three
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **§ 300, p. 164**: the line does not split. It is written as a polynomial in `y` with
coefficients in `ℝ[x]`, for `z = 1`. -/
@[euler "E102, 164"]
theorem three_irreducible : (∀ x y : ℝ, three x y 1 =
      eval x (eval (C y) (C ((X - 1) ^ 2 : ℝ[X]) * X ^ 2 + C (-(2 * X * (X + 1)) : ℝ[X]) * X +
        C (X ^ 2 : ℝ[X])))) ∧
    Irreducible (C ((X - 1) ^ 2 : ℝ[X]) * X ^ 2 + C (-(2 * X * (X + 1)) : ℝ[X]) * X +
      C (X ^ 2 : ℝ[X])) := by
  refine ⟨fun x y ↦ ?_, ?_⟩
  · simp only [three, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one, eval_neg,
      eval_ofNat]
    ring
  have ha : ((X - 1) ^ 2 : ℝ[X]) ≠ 0 := fun h ↦ by simpa using congrArg (eval 0) h
  have hdeg := natDegree_quadratic (b := (-(2 * X * (X + 1)) : ℝ[X])) (c := (X ^ 2 : ℝ[X])) ha
  have h0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; norm_num)
  have unit : ∀ r : ℝ[X], r ∣ (X - 1) ^ 2 → r ∣ X ^ 2 → IsUnit r := fun r h1 h2 ↦ by
    refine isUnit_of_dvd_one ?_
    have : (1 : ℝ[X]) = (X - 1) ^ 2 * (2 * X + 1) + X ^ 2 * (3 - 2 * X) := by ring
    rw [this]
    exact dvd_add (h1.mul_right _) (h2.mul_right _)
  have const : ∀ q r : ℝ[X][X], C ((X - 1) ^ 2 : ℝ[X]) * X ^ 2 + C (-(2 * X * (X + 1)) : ℝ[X]) * X +
      C (X ^ 2 : ℝ[X]) = q * r → q.natDegree = 0 → IsUnit q := fun q r h hq ↦ by
    rw [eq_C_of_natDegree_eq_zero hq] at h ⊢
    refine isUnit_C.2 (unit _ ⟨r.coeff 2, ?_⟩ ⟨r.coeff 0, ?_⟩)
    · have := congrArg (fun p : ℝ[X][X] ↦ p.coeff 2) h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at this
      simpa using this
    · have := congrArg (fun p : ℝ[X][X] ↦ p.coeff 0) h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at this
      simpa using this
  refine ⟨fun h ↦ ?_, fun q r h ↦ ?_⟩
  · have := natDegree_eq_zero_of_isUnit h
    omega
  by_cases hq : q.natDegree = 0
  · exact .inl (const q r h hq)
  by_cases hr : r.natDegree = 0
  · exact .inr (const r q (by rw [h, mul_comm]) hr)
  exfalso
  rw [h] at hdeg h0
  rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hdeg
  obtain ⟨u, v, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (show q.natDegree ≤ 1 by omega)
  obtain ⟨s, t, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (show r.natDegree ≤ 1 by omega)
  have e : ∀ y : ℝ, 4 * y ^ 2 + 1 =
      (u.eval (-1) * y + v.eval (-1)) * (s.eval (-1) * y + t.eval (-1)) := fun y ↦ by
    have := congrArg (fun p ↦ eval (-1) (eval (C y) p)) h
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one, eval_neg,
      eval_ofNat] at this
    linarith
  have e0 := e 0
  have e1 := e 1
  have e2 := e (-1)
  nlinarith [sq_nonneg (u.eval (-1) * t.eval (-1) - v.eval (-1) * s.eval (-1))]

end Euler.E102
