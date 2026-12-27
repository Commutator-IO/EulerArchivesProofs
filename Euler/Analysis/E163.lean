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
# Euler, E163: the real factors of `α + βxⁿ + γx²ⁿ` (p. 133)

Leonhard Euler, « Methodus facilior atque expeditior integrandi formulas differentiales rationales
», Commentarii academiae scientiarum Petropolitanae 14 (1751), pp. 99–150.

**What the page states.** When `ββ < 4αγ` and `cos ω = β/2√(αγ)`, every factor is
`ⁿ√α² − 2x ⁿ√(αγ) cos (((2k − 1)π ± ω)/n) + xx ⁿ√γ²`, with `n` factors in all.

**What this file proves.** For `n = 1` there is one factor. With `α = 2`, `β = 0`, `γ = 1` it is
`4 + xx` by the rule, and not `2 + xx` (`printed_fails`). The roots needed are those of `α`, `√(αγ)`
and `γ`, which give the right factor for `n = 1` (`corrected`).


**Two more slips.** In the example of pp. 115–116 the second derivative of `M/S` at `x = 1/2` is
taken as `−3200`; it is `−4352`, and the logarithm of `2x − 1` in the integral has the coefficient
`272` and not `200` (`page_116`, `parts`). In § 44 (p. 143) an exponent is printed `(m + 2)/n` for
`(m + 1)/n` (`page_143`).

**In general.** With the roots `a` of `α` and `b` of `γ` of the degree `2n` the product of the `n`
factors `aa − 2abx cos (((2k + 1)π + ω)/n) + bbxx` is `α + βxⁿ + γx²ⁿ`, for every `n`
(`corrected_general`). The angles with `−ω` are those with `k` negative, which come back.
-/

namespace Euler.E163

/-- **p. 133**: `n = 1`, `α = 2`, `β = 0`, `γ = 1`, `ω = π/2`. -/
@[euler "E163, 133"]
theorem printed_fails : Real.cos (Real.pi / 2) = 0 / (2 * √(2 * 1)) ∧
    ¬ ∀ x : ℝ, 2 ^ 2 - 2 * x * (2 * 1) * Real.cos (Real.pi - Real.pi / 2) + x ^ 2 * 1 ^ 2 =
      2 + 0 * x + 1 * x ^ 2 := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have := h 0
  norm_num at this

/-- **p. 133**, corrected, for `n = 1`. -/
@[euler "E163, 133"]
theorem corrected {α β γ ω : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hω : Real.cos ω = β / (2 * √(α * γ))) (x : ℝ) :
    α - 2 * x * √(α * γ) * Real.cos (Real.pi - ω) + x ^ 2 * γ = α + β * x + γ * x ^ 2 := by
  have h : √(α * γ) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hα hγ)).ne'
  rw [Real.cos_pi_sub, hω]
  field_simp
  ring

/-- **p. 116**: the expansion of `M/S` about `x = 1/2`, with `u = 2x − 1`. What is left of
`1 − x = S·(−32 − 96u − 544uu)` is divisible by `u³`. -/
@[euler "E163, 116"]
theorem page_116 (x : ℝ) : 1 - x =
    x ^ 4 * (3 * x - 2) ^ 2 * (4 * x - 3) *
      (-32 - 96 * (2 * x - 1) - 544 * (2 * x - 1) ^ 2) +
    (2 * x - 1) ^ 3 *
      (9792 * x ^ 6 - 14640 * x ^ 5 + 5600 * x ^ 4 - 56 * x ^ 3 - 18 * x ^ 2 - 5 * x - 1) := by
  ring

/-- **p. 116**: the fraction in its parts. The coefficient of `1/(2x − 1)` is `−544`. -/
@[euler "E163, 116"]
theorem parts {x : ℝ} (h0 : x ≠ 0) (h1 : 2 * x - 1 ≠ 0) (h2 : 3 * x - 2 ≠ 0)
    (h3 : 4 * x - 3 ≠ 0) :
    (1 - x) / (x ^ 4 * (2 * x - 1) ^ 3 * (3 * x - 2) ^ 2 * (4 * x - 3)) =
      1 / (12 * x ^ 4) + 7 / (9 * x ^ 3) + 1879 / (432 * x ^ 2) + 24499 / (1296 * x) -
      32 / (2 * x - 1) ^ 3 - 96 / (2 * x - 1) ^ 2 - 544 / (2 * x - 1) -
      2187 / (16 * (3 * x - 2) ^ 2) + 10935 / (16 * (3 * x - 2)) + 8192 / (81 * (4 * x - 3)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * x - 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 3 * x - 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 4 * x - 3 := ⟨_, rfl⟩
  rw [← hu] at h1 ⊢
  rw [← hv] at h2 ⊢
  rw [← hw] at h3 ⊢
  field_simp
  rw [hu, hv, hw]
  ring

open Real in
/-- **§ 44, p. 143**: with `f = (α/β)^(1/n)` the value of `f^(m+1)/(nα)` has the exponent
`(m + 1)/n`, not `(m + 2)/n`. -/
@[euler "E163, 143"]
theorem page_143 {α β m n : ℝ} (ha : 0 < α) (hb : 0 < β) :
    ((α / β) ^ (1 / n)) ^ (m + 1) / (n * α) =
      α ^ ((m + 1) / n - 1) * β ^ (-((m + 1) / n)) / n := by
  rw [← rpow_mul (by positivity), one_div_mul_eq_div, div_rpow ha.le hb.le, rpow_sub_one ha.ne',
    rpow_neg hb.le]
  field_simp

/-- The product of the factors, for the angle `ω`. -/
theorem product_factors {n : ℕ} (hn : 0 < n) (X Y ω : ℝ) :
    ∏ k ∈ Finset.range n,
      (X ^ 2 - 2 * X * Y * Real.cos (((2 * k + 1) * Real.pi + ω) / n) + Y ^ 2) =
      X ^ (2 * n) + 2 * X ^ n * Y ^ n * Real.cos ω + Y ^ (2 * n) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let z : ℂ := Complex.exp ((Real.pi + ω) / n * Complex.I)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hz : z ^ n = -Complex.exp (ω * Complex.I) := by
    rw [← Complex.exp_natCast_mul, show (n : ℂ) * ((Real.pi + ω) / n * Complex.I) =
      Real.pi * Complex.I + ω * Complex.I by field_simp, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have h1 : ∏ k ∈ Finset.range n, ((X : ℂ) - ζ ^ k * (z * Y)) =
      X ^ n + Complex.exp (ω * Complex.I) * Y ^ n := by
    have h := congrArg (Polynomial.eval (X : ℂ))
      (X_pow_sub_C_eq_prod hζ hn (α := z * Y) (a := (z * Y) ^ n) rfl)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at h
    rw [← h, mul_pow, hz]
    ring
  have h2 := congrArg (starRingEnd ℂ) h1
  have hc : (starRingEnd ℂ) (Complex.exp (ω * Complex.I)) = Complex.exp (-(ω * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp
  simp only [map_prod, map_sub, map_mul, map_pow, map_add, Complex.conj_ofReal, hc] at h2
  have h3 : ∀ k ∈ Finset.range n, ((X ^ 2 - 2 * X * Y *
      Real.cos (((2 * k + 1) * Real.pi + ω) / n) + Y ^ 2 : ℝ) : ℂ) =
      (X - ζ ^ k * (z * Y)) *
        (X - (starRingEnd ℂ) ζ ^ k * ((starRingEnd ℂ) z * Y)) := by
    intro k _
    let t : ℂ := ((((2 * k + 1) * Real.pi + ω) / n : ℝ) : ℂ)
    have e1 : ζ ^ k * z = Complex.exp (t * Complex.I) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      simp only [t]
      push_cast
      field_simp
      ring
    have e2 : (starRingEnd ℂ) ζ ^ k * (starRingEnd ℂ) z = Complex.exp (-t * Complex.I) := by
      rw [← map_pow, ← map_mul, e1, ← Complex.exp_conj]
      simp only [t]
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      ring
    have e3 : Complex.exp (t * Complex.I) * Complex.exp (-t * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    have e4 : ((Real.cos (((2 * k + 1) * Real.pi + ω) / n) : ℝ) : ℂ) =
        (Complex.exp (t * Complex.I) + Complex.exp (-t * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
    rw [← mul_assoc, ← mul_assoc, e1, e2, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, e4]
    push_cast
    linear_combination (-(Y : ℂ) ^ 2) * e3
  have e5 : Complex.exp (ω * Complex.I) * Complex.exp (-(ω * Complex.I)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have h4 : ((∏ k ∈ Finset.range n, (X ^ 2 - 2 * X * Y *
      Real.cos (((2 * k + 1) * Real.pi + ω) / n) + Y ^ 2) : ℝ) : ℂ) =
      ((X ^ (2 * n) + 2 * X ^ n * Y ^ n * Real.cos ω + Y ^ (2 * n) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod, Finset.prod_congr rfl h3, Finset.prod_mul_distrib, h1, h2]
    push_cast
    rw [Complex.cos, pow_mul', pow_mul', neg_mul]
    linear_combination ((Y : ℂ) ^ n) ^ 2 * e5
  exact_mod_cast h4

/-- **p. 133**, corrected, for every `n`: `a` and `b` are the roots of `α` and `γ` of the degree
`2n`. -/
@[euler "E163, 133"]
theorem corrected_general {n : ℕ} (hn : 0 < n) {a b β ω : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hω : Real.cos ω = β / (2 * √(a ^ (2 * n) * b ^ (2 * n)))) (x : ℝ) :
    ∏ k ∈ Finset.range n,
      (a ^ 2 - 2 * x * (a * b) * Real.cos (((2 * k + 1) * Real.pi + ω) / n) + x ^ 2 * b ^ 2) =
      a ^ (2 * n) + β * x ^ n + b ^ (2 * n) * x ^ (2 * n) := by
  have h := product_factors hn a (x * b) ω
  have hs : √(a ^ (2 * n) * b ^ (2 * n)) = a ^ n * b ^ n := by
    rw [← mul_pow, pow_mul', Real.sqrt_sq (by positivity), mul_pow]
  rw [hs, eq_div_iff (by positivity)] at hω
  calc _ = _ := Finset.prod_congr rfl fun k _ ↦ by ring
    _ = _ := h
    _ = _ := by
      rw [mul_pow, mul_pow]
      linear_combination x ^ n * hω

end Euler.E163
