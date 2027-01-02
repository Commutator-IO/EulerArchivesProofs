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
# Euler, E366: the equation `X = y + y′ + y″ + ⋯` without end (§§ 1197–1199, pp. 458–460)

Leonhard Euler, « Institutionum calculi integralis volumen secundum », St. Petersburg 1769.

**What the pages state.** The equation `0 = y + y′ + ⋯ + y⁽ⁿ⁾` has the solutions
`A e^(x cos θ) cos (x sin θ + ζ)` for certain angles `θ`. For `n` infinite every angle would do, so
that `X = y + y′ + y″ + ⋯` in infinitum would have the complete integral
`y = X − X′ + A e^(x cos θ) cos (x sin θ + ζ)`, with `θ` and `ζ` arbitrary.

**What this file proves.** The `n`-th derivative of the added term (`iteratedDeriv_term`). For
`A ≠ 0` and `sin θ ≠ 0` these derivatives do not tend to `0`, at any `x` (`not_tendsto`), so the
series has no sum and the added term solves nothing (`not_summable`). Euler's own subtraction,
where it is allowed, leaves `y = X − X′` alone (`unique`).

**A slip.** P. 50: a sign lost, so that the inverse of the right value is found (`page_50`).


**A sign on p. 353.** In the refined step for an equation of the second order the last term must be
added (`second_coefficient`). As it is printed the step is worse than the one it is to improve
(`page_353`, one example).


**A triple factor (§ 1184, p. 446).** The rule leaves out a part of the integral. For
`P = (1 + zz)³`, `X = 1`, where `y = 1`, it gives `y = 1/4` (`page_446`).

When `sin θ = 0` the term is a multiple of `e^x` or `e^(−x)`; its derivatives keep their size,
and the series has no sum either, unless the term is `0` (`not_tendsto_of_sin_eq_zero`,
`not_summable'`).

**Limits.** Nothing is said of sums taken in a wider sense.
-/

namespace Euler.E366

open Real Filter Topology

/-- The term Euler adds, `A e^(x cos θ) cos (x sin θ + ζ)`. -/
noncomputable def term (A θ ζ x : ℝ) : ℝ := A * exp (x * cos θ) * cos (x * sin θ + ζ)

theorem hasDerivAt_term (A θ ζ x : ℝ) : HasDerivAt (term A θ ζ) (term A θ (ζ + θ) x) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ A * exp (x * cos θ)) (A * (exp (x * cos θ) * cos θ)) x := by
    simpa using (((hasDerivAt_id x).mul_const (cos θ)).exp).const_mul A
  have h2 : HasDerivAt (fun x : ℝ ↦ cos (x * sin θ + ζ)) (-sin (x * sin θ + ζ) * sin θ) x := by
    simpa using (((hasDerivAt_id x).mul_const (sin θ)).add_const ζ).cos
  refine (h1.mul h2).congr_deriv ?_
  rw [term, ← add_assoc, cos_add _ θ]
  ring

/-- **p. 458, § 1197**: each differentiation adds `θ` to the angle `ζ`. -/
@[euler "E366, 458"]
theorem iteratedDeriv_term (A θ ζ : ℝ) (n : ℕ) :
    iteratedDeriv n (term A θ ζ) = term A θ (ζ + n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [(hasDerivAt_term A θ _ x).deriv]
    push_cast
    ring_nf

/-- The derivatives of the added term do not tend to `0`, at any point. -/
theorem not_tendsto {A θ : ℝ} (hA : A ≠ 0) (hθ : sin θ ≠ 0) (ζ x : ℝ) :
    ¬ Tendsto (fun n ↦ iteratedDeriv n (term A θ ζ) x) atTop (𝓝 0) := by
  intro h
  have hc : A * exp (x * cos θ) ≠ 0 := mul_ne_zero hA (exp_ne_zero _)
  have h1 : Tendsto (fun n : ℕ ↦ cos (x * sin θ + ζ + n * θ)) atTop (𝓝 0) := by
    have := h.const_mul (A * exp (x * cos θ))⁻¹
    rw [mul_zero] at this
    refine this.congr fun n ↦ ?_
    rw [iteratedDeriv_term, term, ← add_assoc]
    field_simp
  have h2 : Tendsto (fun n : ℕ ↦ sin (x * sin θ + ζ + n * θ)) atTop (𝓝 0) := by
    have := ((h1.mul_const (cos θ)).sub (h1.comp (tendsto_add_atTop_nat 1))).mul_const (sin θ)⁻¹
    rw [zero_mul, sub_zero, zero_mul] at this
    refine this.congr fun n ↦ ?_
    have e : x * sin θ + ζ + ((n + 1 : ℕ) : ℝ) * θ = x * sin θ + ζ + n * θ + θ := by
      push_cast; ring
    simp only [Function.comp, e, cos_add _ θ]
    field_simp
    ring
  have h3 := (h1.pow 2).add (h2.pow 2)
  simp only [cos_sq_add_sin_sq] at h3
  have := tendsto_nhds_unique h3 tendsto_const_nhds
  norm_num at this

/-- **p. 460, § 1199**: the added term does not satisfy `0 = y + y′ + y″ + ⋯`; the series has no
sum, at any `x`. -/
@[euler "E366, 460"]
theorem not_summable {A θ : ℝ} (hA : A ≠ 0) (hθ : sin θ ≠ 0) (ζ x s : ℝ) :
    ¬ Tendsto (fun n ↦ ∑ k ∈ Finset.range n, iteratedDeriv k (term A θ ζ) x) atTop (𝓝 s) := by
  intro h
  refine not_tendsto hA hθ ζ x ?_
  have := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at this
  exact this.congr fun n ↦ by simp [Finset.sum_range_succ]

/-- When `sin θ = 0` the term is a multiple of `e^x` or of `e^(−x)`, and its derivatives keep
their size: they do not tend to `0` either, unless the term is `0`. -/
theorem not_tendsto_of_sin_eq_zero {A θ ζ : ℝ} (hA : A ≠ 0) (hθ : sin θ = 0) (hζ : cos ζ ≠ 0)
    (x : ℝ) : ¬ Tendsto (fun n ↦ iteratedDeriv n (term A θ ζ) x) atTop (𝓝 0) := by
  have hc : |cos θ| = 1 := by
    have := sin_sq_add_cos_sq θ
    rw [hθ] at this
    have h1 : cos θ ^ 2 = 1 ^ 2 := by linarith
    rw [← abs_one]; exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h1
  have key (n : ℕ) : |cos (x * sin θ + ζ + n * θ)| = |cos ζ| := by
    induction n with
    | zero => simp [hθ]
    | succ n ih =>
      rw [Nat.cast_succ, show x * sin θ + ζ + (n + 1) * θ = x * sin θ + ζ + n * θ + θ by ring,
        cos_add, ← ih, hθ, mul_zero, mul_zero, sub_zero, abs_mul, hc, mul_one]
  intro h
  have h1 := h.abs
  rw [abs_zero] at h1
  have h2 : (fun n ↦ |iteratedDeriv n (term A θ ζ) x|) =
      fun _ ↦ |A * exp (x * cos θ)| * |cos ζ| := by
    ext n
    rw [iteratedDeriv_term, term, ← add_assoc, abs_mul, key]
  rw [h2] at h1
  have := tendsto_nhds_unique tendsto_const_nhds h1
  have hne : |A * exp (x * cos θ)| * |cos ζ| ≠ 0 := by
    have := exp_ne_zero (x * cos θ)
    positivity
  exact hne this

/-- In the other case, `sin θ = 0` and `cos ζ = 0`, the added term is `0`. -/
theorem term_eq_zero {A θ ζ : ℝ} (hθ : sin θ = 0) (hζ : cos ζ = 0) : term A θ ζ = 0 := by
  ext x
  simp [term, hθ, hζ]

/-- **p. 460, § 1199**, for every angle: unless the added term is `0`, the series of its
derivatives has no sum, at any `x`. -/
@[euler "E366, 460"]
theorem not_summable' {A θ ζ : ℝ} (hA : A ≠ 0) (h : term A θ ζ ≠ 0) (x s : ℝ) :
    ¬ Tendsto (fun n ↦ ∑ k ∈ Finset.range n, iteratedDeriv k (term A θ ζ) x) atTop (𝓝 s) := by
  intro hs
  have ht : Tendsto (fun n ↦ iteratedDeriv n (term A θ ζ) x) atTop (𝓝 0) := by
    have := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    rw [sub_self] at this
    exact this.congr fun n ↦ by simp [Finset.sum_range_succ]
  by_cases hθ : sin θ = 0
  · by_cases hζ : cos ζ = 0
    · exact h (term_eq_zero hθ hζ)
    · exact not_tendsto_of_sin_eq_zero hA hθ hζ x ht
  · exact not_tendsto hA hθ ζ x ht

/-- **pp. 459–460, § 1198**: Euler's subtraction. If `X = y + y′ + y″ + ⋯` and the series of the
derivatives, `y′ + y″ + ⋯`, has the sum `X′`, then `y = X − X′`: nothing can be added. -/
@[euler "E366, 460"]
theorem unique {y X : ℝ → ℝ} {x : ℝ}
    (h : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, iteratedDeriv k y x) atTop (𝓝 (X x)))
    (h' : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, iteratedDeriv (k + 1) y x) atTop
      (𝓝 (deriv X x))) : y x = X x - deriv X x := by
  have := (h.comp (tendsto_add_atTop_nat 1)).sub h'
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_) this
  simp [Finset.sum_range_succ']

/-- **p. 50**: `du/dy` for the curves whose radius of curvature is the distance, `n = 1`. The
equation `dy/y = −u du/(uu + 1)(√(uu + 1) − 1)` has the solution `y = C√(uu + 1)/(√(uu + 1) − 1)`.
The value of the page is the inverse, which satisfies it with the sign `+`. -/
@[euler "E366, 50"]
theorem page_50 {u : ℝ} (hu : u ≠ 0) (C : ℝ) :
    let k := u / ((u ^ 2 + 1) * (√(u ^ 2 + 1) - 1))
    HasDerivAt (fun s ↦ C * (√(s ^ 2 + 1) / (√(s ^ 2 + 1) - 1)))
      (-(C * (√(u ^ 2 + 1) / (√(u ^ 2 + 1) - 1)) * k)) u ∧
    HasDerivAt (fun s ↦ C * ((√(s ^ 2 + 1) - 1) / √(s ^ 2 + 1)))
      (C * ((√(u ^ 2 + 1) - 1) / √(u ^ 2 + 1)) * k) u := by
  have hp : 0 < u ^ 2 + 1 := by positivity
  have hr : HasDerivAt (fun s : ℝ ↦ √(s ^ 2 + 1)) (u / √(u ^ 2 + 1)) u := by
    refine (((hasDerivAt_pow 2 u).add_const 1).sqrt hp.ne').congr_deriv ?_
    norm_num
    field_simp
  have h1 : 1 < √(u ^ 2 + 1) := by
    refine lt_sqrt_of_sq_lt ?_
    have : 0 < u ^ 2 := by positivity
    linarith
  have hs : √(u ^ 2 + 1) ^ 2 = u ^ 2 + 1 := sq_sqrt hp.le
  have hne : √(u ^ 2 + 1) - 1 ≠ 0 := by linarith
  have h0 : √(u ^ 2 + 1) ≠ 0 := by linarith
  intro k
  have hk : k = u / (√(u ^ 2 + 1) ^ 2 * (√(u ^ 2 + 1) - 1)) := by rw [hs]
  constructor
  · refine ((hr.div (hr.sub_const 1) hne).const_mul C).congr_deriv ?_
    rw [hk]
    generalize √(u ^ 2 + 1) = r at hne h0 ⊢
    field_simp
    ring
  · refine (((hr.sub_const 1).div hr h0).const_mul C).congr_deriv ?_
    rw [hk]
    generalize √(u ^ 2 + 1) = r at hne h0 ⊢
    field_simp
    ring

/-- **p. 353**: `dV/dx = P + Qp + RV` along the curve, `V` being a function of `x`, `y` and `p`.
This is the coefficient of `(x − a)²/2` in `p`. -/
@[euler "E366, 353"]
theorem second_coefficient {V : ℝ × ℝ × ℝ → ℝ} {L : ℝ × ℝ × ℝ →L[ℝ] ℝ} {y p : ℝ → ℝ} {a : ℝ}
    (hV : HasFDerivAt V L (a, y a, p a)) (hy : HasDerivAt y (p a) a)
    (hp : HasDerivAt p (V (a, y a, p a)) a) :
    HasDerivAt (fun x ↦ V (x, y x, p x))
      (L (1, 0, 0) + L (0, 1, 0) * p a + L (0, 0, 1) * V (a, y a, p a)) a := by
  have h := hV.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hy.prodMk hp))
  refine h.congr_deriv ?_
  have e : ((1 : ℝ), p a, V (a, y a, p a)) = (1 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
      p a • ((0, 1, 0) : ℝ × ℝ × ℝ) + V (a, y a, p a) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  rw [e]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- **p. 353**: for `ddy = dy dx`, with `p = 1` at `x = 0`, the true value is `p = eˣ`. The step
with the sign `+` is better than the simple one `1 + x`, and that with the printed `−` is worse. -/
@[euler "E366, 353"]
theorem page_353 {x : ℝ} (hx : 0 < x) :
    |exp x - (1 + x + 1 / 2 * x ^ 2)| < |exp x - (1 + x)| ∧
    |exp x - (1 + x)| < |exp x - (1 + x - 1 / 2 * x ^ 2)| := by
  have h := quadratic_le_exp_of_nonneg hx.le
  have h2 : 0 < x ^ 2 := by positivity
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  constructor <;> linarith

/-- § 1184, p. 446: Euler's rule for a triple factor, for `P = (1 + zz)³` and `X = 1`. Then `f = 1`,
`cos θ = 0`, `sin θ = 1`, `φ = x`. The coefficients of `P` are `D = 0`, `E = 3`, `F = 0`, `G = 1`.
For the two threefold integrals of `cos x` and `sin x` stand `u` and `v`. -/
noncomputable def triple (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  let P : ℝ := 0 - 4 * 3 * cos (π / 2) + 10 * 0 * cos (2 * (π / 2)) - 20 * 1 * cos (3 * (π / 2))
  let Q : ℝ := -4 * 3 * sin (π / 2) + 10 * 0 * sin (2 * (π / 2)) - 20 * 1 * sin (3 * (π / 2))
  2 / (P * P + Q * Q) * ((P * cos x - Q * sin x) * u x + (P * sin x + Q * cos x) * v x)

/-- **§ 1184, p. 446**: `−sin x` and `cos x` are threefold integrals of `cos x` and `sin x`, and the
rule makes `y = 1/4` of them. But of the constants only `1` satisfies `y + 3y″ + 3y⁗ + y⁽⁶⁾ = 1`. -/
@[euler "E366, 446"]
theorem page_446 : deriv (deriv (deriv fun x ↦ -sin x)) = cos ∧
    deriv (deriv (deriv cos)) = sin ∧
    (∀ x, triple (fun x ↦ -sin x) cos x = 1 / 4) ∧
    ∀ c x : ℝ, iteratedDeriv 0 (fun _ ↦ c) x + 3 * iteratedDeriv 2 (fun _ ↦ c) x +
      3 * iteratedDeriv 4 (fun _ ↦ c) x + iteratedDeriv 6 (fun _ ↦ c) x = 1 ↔ c = 1 := by
  have dn : ∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → deriv f = f' := fun f f' h ↦
    funext fun x ↦ (h x).deriv
  have d1 : deriv (fun x ↦ -sin x) = fun x ↦ -cos x := dn _ _ fun x ↦ (hasDerivAt_sin x).fun_neg
  have d2 : deriv (fun x ↦ -cos x) = sin := dn _ _ fun x ↦ by
    simpa using (hasDerivAt_cos x).fun_neg
  have d3 : deriv cos = fun x ↦ -sin x := dn _ _ hasDerivAt_cos
  refine ⟨by rw [d1, d2]; exact dn _ _ hasDerivAt_sin, by rw [d3, d1, d2], fun x ↦ ?_,
    fun c x ↦ by simp [iteratedDeriv_const]⟩
  have c3 : cos (3 * (π / 2)) = 0 := by
    rw [show 3 * (π / 2) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have s3 : sin (3 * (π / 2)) = -1 := by
    rw [show 3 * (π / 2) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  simp only [triple, c3, s3, cos_pi_div_two, sin_pi_div_two]
  linear_combination (1 / 4) * sin_sq_add_cos_sq x

end Euler.E366
