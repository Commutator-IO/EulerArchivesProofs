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
# Euler, E212: slips of the Institutiones calculi differentialis (pp. 254, 302, 446, 611–656, 871)

Leonhard Euler, « Institutiones calculi differentialis cum eius usu in analysi finitorum ac doctrina
serierum », Petersburg, 1755.

**What the pages state and what this file proves.**

* P. 254: from `y = eᵐˣ sin nx` Euler draws `(mm + nn)yy dx² − 2my dx dy = dy² − y ddy`. The
  function does not satisfy it (`page_254_false`); the right equation is
  `ddy = 2m dx dy − (mm + nn)y dx²` (`page_254`).
* P. 302: when `x = yeⁿʸ` is solved for `y`, the sixth coefficient is `−(54/5)n⁵`, not
  `−(29/30)n⁵` (`page_302`).
* P. 446: the sum of a thousand terms of `1 + 1/2 + 1/3 + …` is `7.4854708…`, not `7.4849708…`
  (`page_446`).
* P. 611: `√(aa + 2xx) − x` is said to have the maximum `3a/√2`. It falls as `x` grows up to `0`,
  and is `5a` for `x = −2a` (`page_611`).
* P. 614: no number is said to have to its common logarithm a smaller ratio than `305 : 47`. The
  number `3` has (`page_614_false`); the limit is `1/e` times the logarithm of `e`, as the page also
  says (`page_614`).
* P. 646: the second derivatives in `x` and in `y` being both positive, there is said to be a
  minimum. This fails for `xx + 4xy + yy` (`page_646`).
* P. 651: `x³ + ayy − bxy + cx` is said to have a minimum when `a > 0` and `c = b⁴/48aa`. It has
  none for `a = 1`, `b = 6`, `c = 27` (`page_651`).
* P. 656: `x⁴ + y⁴ − xx + xy − yy` is said to have the minimum `−1/8` for `x = y = 1/2`
  (`page_656`). It has none there.
* P. 871: the rule for the last simple fraction of `xᵐ/(fⁿ − gⁿxⁿ)`, `n` even, gives the wrong
  sign, as `1/(1 − xx)` shows (`page_871`).

**One more.** P. 288: the series made of the differences may converge worse (`page_288`).


**A value of `0/0` (part I, § 253, p. 213).** For `x³d³x/(dx·ddx)`, when `d.xⁿ` is constant, Euler
finds `−(2n − 1)xx` (`page_213`), and hence `−xx` when `dx` is constant. When `dx` becomes constant
in other ways the formula tends to `+xx` or to `0` (`page_213_false`).

**Limits.** The general theory of the pages is not treated here; for the transformation of series by
differences see `Euler.Analysis.E212Transformation`.
-/

open Real Filter Topology

namespace Euler.E212

/-- **p. 254**, corrected: the first and the second derivative of `eᵐˣ sin nx`, and the equation
between them. -/
@[euler "E212, 254"]
theorem page_254 (m n x : ℝ) :
    HasDerivAt (fun s ↦ exp (m * s) * sin (n * s))
      (exp (m * x) * (m * sin (n * x) + n * cos (n * x))) x ∧
    HasDerivAt (fun s ↦ exp (m * s) * (m * sin (n * s) + n * cos (n * s)))
      (2 * m * (exp (m * x) * (m * sin (n * x) + n * cos (n * x))) -
        (m ^ 2 + n ^ 2) * (exp (m * x) * sin (n * x))) x := by
  have hm : HasDerivAt (fun s ↦ m * s) m x := by simpa using (hasDerivAt_id x).const_mul m
  have hn : HasDerivAt (fun s ↦ n * s) n x := by simpa using (hasDerivAt_id x).const_mul n
  constructor
  · refine (hm.exp.mul hn.sin).congr_deriv ?_
    ring
  · refine (hm.exp.mul ((hn.sin.const_mul m).add (hn.cos.const_mul n))).congr_deriv ?_
    simp only [Pi.add_apply]
    ring

/-- **p. 254**: with `m = n = 1` and `x = 0` the values are `y = 0`, `dy = dx`, `ddy = 2dx²`, and
the equation of the page would give `0 = 1`. -/
@[euler "E212, 254"]
theorem page_254_false :
    let y : ℝ := exp (1 * 0) * sin (1 * 0)
    let y₁ : ℝ := exp (1 * 0) * (1 * sin (1 * 0) + 1 * cos (1 * 0))
    let y₂ : ℝ := 2 * 1 * y₁ - (1 ^ 2 + 1 ^ 2) * y
    (1 ^ 2 + 1 ^ 2) * y ^ 2 - 2 * 1 * y * y₁ = 0 ∧ y₁ ^ 2 - y * y₂ = 1 := by
  norm_num

/-- **p. 302**: the coefficients of `y², y³, …, y⁶` in the scheme are `0`, which gives
`b, c, d, e, f`. -/
@[euler "E212, 302"]
theorem page_302 {n a b c d e f : ℚ} (h₂ : n * a + b = 0)
    (h₃ : 1 / 2 * n ^ 2 * a + 2 * n * b + c = 0)
    (h₄ : 1 / 6 * n ^ 3 * a + 4 / 2 * n ^ 2 * b + 3 * n * c + d = 0)
    (h₅ : 1 / 24 * n ^ 4 * a + 8 / 6 * n ^ 3 * b + 9 / 2 * n ^ 2 * c + 4 * n * d + e = 0)
    (h₆ : 1 / 120 * n ^ 5 * a + 16 / 24 * n ^ 4 * b + 27 / 6 * n ^ 3 * c + 16 / 2 * n ^ 2 * d +
      5 * n * e + f = 0) :
    b = -n * a ∧ c = 3 / 2 * n ^ 2 * a ∧ d = -(8 / 3) * n ^ 3 * a ∧ e = 125 / 24 * n ^ 4 * a ∧
      f = -(54 / 5) * n ^ 5 * a := by
  obtain rfl : b = -n * a := by linarith
  obtain rfl : c = 3 / 2 * n ^ 2 * a := by linarith
  obtain rfl : d = -(8 / 3) * n ^ 3 * a := by linarith
  obtain rfl : e = 125 / 24 * n ^ 4 * a := by linarith
  exact ⟨rfl, rfl, rfl, rfl, by linarith⟩

/-- **p. 446**: the sum of a thousand terms; the page has `7.4849708605503`. -/
@[euler "E212, 446"]
theorem page_446 : (7.48547086 : ℚ) < harmonic 1000 ∧ harmonic 1000 < 7.48547087 := by
  decide +kernel

/-- **p. 611**: the formula has no maximum for `x` negative, and passes `3a/√2`. -/
@[euler "E212, 611"]
theorem page_611 {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun x ↦ √(a ^ 2 + 2 * x ^ 2) - x) (Set.Iic 0) ∧
    √(a ^ 2 + 2 * (-2 * a) ^ 2) - -2 * a = 5 * a ∧ 3 * a / √2 < 5 * a := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Iic] at hx hy
    have : √(a ^ 2 + 2 * y ^ 2) ≤ √(a ^ 2 + 2 * x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    simp only
    linarith
  · rw [show a ^ 2 + 2 * (-2 * a) ^ 2 = (3 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  · have h : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    calc 3 * a / √2 ≤ 3 * a := div_le_self (by positivity) h
      _ < 5 * a := by linarith

set_option exponentiation.threshold 400 in
/-- **p. 614**: the common logarithm of `3` is more than `47/305` of `3`. -/
@[euler "E212, 614"]
theorem page_614_false : (47 / 305 : ℝ) < logb 10 3 / 3 := by
  rw [lt_div_iff₀ (by norm_num), Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  refine lt_of_pow_lt_pow_left₀ 305 (by norm_num) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (47 / 305 * 3 * (305 : ℕ) : ℝ) = (141 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- **p. 614**: the greatest ratio of `log x` to `x` is at `x = e`. -/
@[euler "E212, 614"]
theorem page_614 {x : ℝ} (hx : 0 < x) : logb 10 x / x ≤ logb 10 (exp 1) / exp 1 := by
  have h10 : (0 : ℝ) < log 10 := Real.log_pos (by norm_num)
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  have h2 : log x ≤ x / exp 1 := by linarith
  unfold Real.logb
  rw [Real.log_exp, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [le_div_iff₀ (Real.exp_pos 1)] at h2
  nlinarith

/-- If `V` is less than `V p` at the points of a line that goes to `p`, near `p`, then there is no
minimum at `p`. -/
theorem not_isLocalMin {V : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ)
    (h0 : γ 0 = p) (hlt : ∀ t, 0 < t → t < 1 / 10 → V (γ t) < V p) : ¬ IsLocalMin V p := by
  intro h
  have h1 : ∀ᶠ t in 𝓝 0, V p ≤ V (γ t) := (hγ.tendsto' 0 p h0).eventually h
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), V p ≤ V (γ t) := h1.filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (1 / 10) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht, ht'⟩ := (h2.and h3).exists
  exact absurd ht (not_le.2 (hlt t ht'.1 ht'.2))

/-- **p. 646, § 290**: `P = 2x + 4y` and `Q = 4x + 2y` vanish for `x = y = 0`, `dP/dx = dQ/dy = 2`,
and there is no minimum. -/
@[euler "E212, 646"]
theorem page_646 : ¬ IsLocalMin (fun p : ℝ × ℝ ↦ p.1 ^ 2 + 4 * p.1 * p.2 + p.2 ^ 2) (0, 0) := by
  refine not_isLocalMin (γ := fun t ↦ (t, -t)) (by fun_prop) (by simp) ?_
  intro t ht _
  simp only
  nlinarith

/-- **p. 651**: `a = 1`, `b = 6`, `c = b⁴/48aa = 27`. The point is `x = bb/12a = 3`,
`y = b³/24aa = 9`, and there is no minimum. -/
@[euler "E212, 651"]
theorem page_651 : (6 ^ 4 / (48 * 1 ^ 2) : ℝ) = 27 ∧ ¬ IsLocalMin
    (fun p : ℝ × ℝ ↦ p.1 ^ 3 + 1 * p.2 ^ 2 - 6 * p.1 * p.2 + 27 * p.1) (3, 9) := by
  refine ⟨by norm_num, not_isLocalMin (γ := fun t ↦ (3 - t, 9 - 3 * t)) (by fun_prop) (by simp) ?_⟩
  intro t ht _
  simp only
  have := pow_pos ht 3
  nlinarith

/-- **p. 656**: no minimum at `x = y = 1/2`, where the value is `−1/8`. -/
@[euler "E212, 656"]
theorem page_656 : ((1 / 2) ^ 4 + (1 / 2) ^ 4 - (1 / 2) ^ 2 + 1 / 2 * (1 / 2) - (1 / 2) ^ 2 : ℝ) =
      -(1 / 8) ∧ ¬ IsLocalMin
    (fun p : ℝ × ℝ ↦ p.1 ^ 4 + p.2 ^ 4 - p.1 ^ 2 + p.1 * p.2 - p.2 ^ 2) (1 / 2, 1 / 2) := by
  refine ⟨by norm_num, not_isLocalMin
    (γ := fun t ↦ (1 / 2 + t - 3 * t ^ 2, 1 / 2 - t - 3 * t ^ 2)) (by fun_prop) (by simp) ?_⟩
  intro t ht ht'
  have h4 : t ^ 4 < 1 / 100 := by
    calc t ^ 4 ≤ (1 / 10) ^ 4 := pow_le_pow_left₀ ht.le ht'.le 4
      _ < 1 / 100 := by norm_num
  have h := mul_pos (pow_pos ht 4) (show 0 < 8 - 81 * t ^ 4 by linarith)
  simp only
  linear_combination 2 * h

/-- **p. 871**: `n = 2`, `m = 0`, `f = g = 1`. The last fraction has the sign `+`, and with the sign
`−` of the page the sum is `x/(1 − xx)`. -/
@[euler "E212, 871"]
theorem page_871 {x : ℝ} (h₁ : 1 - x ≠ 0) (h₂ : 1 + x ≠ 0) :
    1 / (1 - x ^ 2) = 1 / (2 * (1 - x)) + 1 / (2 * (1 + x)) ∧
    x / (1 - x ^ 2) = 1 / (2 * (1 - x)) - 1 / (2 * (1 + x)) := by
  have h : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    exact mul_ne_zero h₁ h₂
  constructor <;> field_simp <;> ring

/-- The differences of the series `1, 1/10, 1/100, …`. -/
def diff : ℕ → ℕ → ℚ
  | 0, n => (1 / 10) ^ n
  | k + 1, n => diff k (n + 1) - diff k n

/-- **p. 288, §§ 7–8**: the new series is said always to converge better. For `1 − 1/10 + 1/100 − …`
both have the sum `10/11`; after `N` terms the first misses it by `(1/10)ᴺ` of it, the second, made
of the differences, by `(9/20)ᴺ`. -/
@[euler "E212, 288"]
theorem page_288 (N : ℕ) :
    10 / 11 - ∑ k ∈ Finset.range N, (-1) ^ k * (1 / 10 : ℚ) ^ k = 10 / 11 * (-(1 / 10)) ^ N ∧
    10 / 11 - ∑ k ∈ Finset.range N, (-1) ^ k * diff k 0 / 2 ^ (k + 1) = 10 / 11 * (9 / 20) ^ N := by
  have hd : ∀ k n, diff k n = (-(9 / 10)) ^ k * (1 / 10) ^ n := by
    intro k
    induction k with
    | zero => simp [diff]
    | succ k ih => intro n; simp only [diff, ih]; ring
  have ht : ∀ k : ℕ, (-1) ^ k * diff k 0 / 2 ^ (k + 1) = 1 / 2 * (9 / 20 : ℚ) ^ k := by
    intro k
    rw [hd, pow_zero, mul_one, ← mul_pow, pow_succ, ← div_div, ← div_pow]
    norm_num
    ring
  simp only [ht, ← mul_pow]
  constructor
  · induction N with
    | zero => norm_num
    | succ N ih => rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ]; norm_num; ring
  · induction N with
    | zero => norm_num
    | succ N ih => rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ]; ring

/-- **§ 254, p. 213**: when `h(x)·dx` is constant and is put for the element, `dx`, `ddx` and `d³x`
are `1/h`, `−h'/h³` and `(3h'h' − hh'')/h⁵`. -/
@[euler "E212, 213"]
theorem elements {x h h₁ h₂ : ℝ → ℝ} {s : ℝ} (h0 : ∀ y, h y ≠ 0)
    (d₁ : ∀ y, HasDerivAt h (h₁ y) y) (d₂ : ∀ y, HasDerivAt h₁ (h₂ y) y)
    (hx : ∀ s, HasDerivAt x (1 / h (x s)) s) :
    HasDerivAt (fun s ↦ 1 / h (x s)) (-h₁ (x s) / h (x s) ^ 3) s ∧
    HasDerivAt (fun s ↦ -h₁ (x s) / h (x s) ^ 3)
      ((3 * h₁ (x s) ^ 2 - h (x s) * h₂ (x s)) / h (x s) ^ 5) s := by
  have a := (d₁ (x s)).comp s (hx s)
  have b := (d₂ (x s)).comp s (hx s)
  have hs := h0 (x s)
  constructor
  · refine ((hasDerivAt_const s (1 : ℝ)).fun_div a hs).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  · refine (b.fun_neg.fun_div (a.fun_pow 3) (pow_ne_zero 3 hs)).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring

/-- The formula `x³d³x/(dx·ddx)`. -/
noncomputable def formula (x h h₁ h₂ : ℝ) : ℝ :=
  x ^ 3 * ((3 * h₁ ^ 2 - h * h₂) / h ^ 5) / (1 / h * (-h₁ / h ^ 3))

/-- **§ 253, p. 213**: with `d.xⁿ` constant the value is `−(2n − 1)xx`, as on the page. It becomes
`−xx` when `n` tends to `1`, that is when `dx` becomes constant. -/
@[euler "E212, 213"]
theorem page_213 {x n : ℝ} (hx : 0 < x) (hn : n ≠ 0) (h1 : n - 1 ≠ 0) :
    formula x (n * x ^ (n - 1)) (n * ((n - 1) * x ^ (n - 1 - 1)))
      (n * ((n - 1) * ((n - 1 - 1) * x ^ (n - 1 - 1 - 1)))) = -(2 * n - 1) * x ^ 2 := by
  have p := rpow_pos_of_pos hx (n - 1)
  unfold formula
  rw [rpow_sub_one hx.ne' (n - 1 - 1), rpow_sub_one hx.ne' (n - 1)]
  generalize x ^ (n - 1) = w at *
  have hw := p.ne'
  field_simp
  ring

/-- **§ 253, p. 213**: with `d.(x + αx³)` constant, `dx` becomes constant when `α` vanishes, and the
formula tends to `+xx`; with `d.(x + αxx)` constant it tends to `0`. -/
@[euler "E212, 213"]
theorem page_213_false {x : ℝ} (hx : 0 < x) :
    Tendsto (fun α ↦ formula x (1 + 3 * α * x ^ 2) (6 * α * x) (6 * α)) (𝓝[>] 0) (𝓝 (x ^ 2)) ∧
    Tendsto (fun α ↦ formula x (1 + 2 * α * x) (2 * α) 0) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · have h : Tendsto (fun α : ℝ ↦ x ^ 2 - 18 * α * x ^ 4 / (1 + 3 * α * x ^ 2)) (𝓝[>] 0)
        (𝓝 (x ^ 2)) := by
      have c : ContinuousAt (fun α : ℝ ↦ x ^ 2 - 18 * α * x ^ 4 / (1 + 3 * α * x ^ 2)) 0 := by
        fun_prop (disch := norm_num)
      have := c.tendsto
      simp only [mul_zero, zero_mul, zero_div, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα0 : 0 < α := hα
    have h0 : 1 + 3 * α * x ^ 2 ≠ 0 := by positivity
    unfold formula
    field_simp
    ring
  · have h : Tendsto (fun α : ℝ ↦ -(6 * α * x ^ 3) / (1 + 2 * α * x)) (𝓝[>] 0) (𝓝 0) := by
      have c : ContinuousAt (fun α : ℝ ↦ -(6 * α * x ^ 3) / (1 + 2 * α * x)) 0 := by
        fun_prop (disch := norm_num)
      have := c.tendsto
      simp only [mul_zero, zero_mul, neg_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα0 : 0 < α := hα
    have h0 : 1 + 2 * α * x ≠ 0 := by positivity
    unfold formula
    field_simp
    ring

end Euler.E212
