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

**Limits.** `sin θ = 0`, where the term is a multiple of `e^x` or `e^(−x)`, is left out. Nothing is
said of sums taken in a wider sense.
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

end Euler.E366
