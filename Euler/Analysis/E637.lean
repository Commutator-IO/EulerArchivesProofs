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
# Euler, E637: what is known from the growth of a function (§ 7, p. 55)

Leonhard Euler, « Nova demonstratio, quod evolutio potestatum binomii Newtoniana etiam pro
exponentibus fractis valeat », Nova Acta academiae scientiarum imperialis Petropolitanae 5 (1789),
pp. 52–58.

**What the page states.** `N` is a function of the exponent `n`, `N'` its value for `n + 1`. If
`N' − N = α` and `N = 0` for `n = 0`, then `N = αn` necessarily; and this is wanted for fractions.

**What this file proves.** `αn + sin 2πn` satisfies both conditions and is not `αn` (`fails`). If
`N` is a polynomial in `n`, as it is in the use Euler makes of it, the conclusion is right
(`polynomial`).

**In the use Euler makes of it.** If `(1 + x)ⁿ` is the sum of a series `N₀ + N₁ x + N₂ x² + ⋯` for
small `x`, whatever `n`, then `N_k = n(n − 1)⋯(n − k + 1)/k!`, a polynomial in `n`
(`coefficients`); and with these the series has that sum (`binomial`).
-/

namespace Euler.E637

/-- **p. 55, § 7**: a function that is not `αn`. -/
@[euler "E637, 55"]
theorem fails (α : ℝ) : ∃ N : ℝ → ℝ, Continuous N ∧ (∀ n, N (n + 1) - N n = α) ∧ N 0 = 0 ∧
    N (1 / 4) ≠ α * (1 / 4) := by
  refine ⟨fun n ↦ α * n + Real.sin (2 * Real.pi * n), by fun_prop, fun n ↦ ?_, by simp, ?_⟩
  · have : 2 * Real.pi * (n + 1) = 2 * Real.pi * n + 2 * Real.pi := by ring
    simp only [this, Real.sin_add_two_pi]
    ring
  · have : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
    simp only [this, Real.sin_pi_div_two]
    linarith [add_eq_left (a := α * (1 / 4)) (b := (1 : ℝ)) |>.not.2 one_ne_zero]

/-- **p. 55, § 7**: right for a polynomial. -/
@[euler "E637, 55"]
theorem polynomial {N : Polynomial ℝ} {α : ℝ} (h : ∀ n : ℝ, N.eval (n + 1) - N.eval n = α)
    (h0 : N.eval 0 = 0) : N = Polynomial.C α * Polynomial.X := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := h k
    push_cast
    linarith

/-- The coefficient `n(n − 1)⋯(n − k + 1)/(1·2⋯k)`, as a polynomial in `n`. -/
noncomputable def Q (k : ℕ) : Polynomial ℝ :=
  Polynomial.C (k.factorial : ℝ)⁻¹ * ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℝ))

theorem choose_eq (n : ℝ) (k : ℕ) : Ring.choose n k = (Q k).eval n := by
  rw [Ring.choose_eq_smul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    ← Polynomial.eval_map, algebraMap_int_eq, descPochhammer_map,
    descPochhammer_eval_eq_prod_range, Q, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, smul_eq_mul]
  simp

/-- The binomial series, for any exponent. -/
@[euler "E637, 52"]
theorem binomial (n : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k ↦ (Q k).eval n * x ^ k) ((1 + x) ^ n) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := n)).hasSum (y := x)
    (by simpa [← Real.norm_eq_abs, ← ofReal_norm] using hx)
  rw [zero_add] at h
  refine h.congr_fun fun k ↦ ?_
  rw [binomialSeries_apply, choose_eq]
  simp

/-- **pp. 53–56**: the coefficients, if there are any, are the polynomials `Q k`. -/
@[euler "E637, 55, 56"]
theorem coefficients {N : ℕ → ℝ → ℝ}
    (h : ∀ n x : ℝ, |x| < 1 → HasSum (fun k ↦ N k n * x ^ k) ((1 + x) ^ n)) (k : ℕ) (n : ℝ) :
    N k n = (Q k).eval n := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun k ↦ N k n
  have hr : ((1 / 2 : NNReal) : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    have h1 := (h n (1 / 2) (by norm_num [abs_of_pos])).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at h1
    refine h1.congr fun j ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow]
    norm_num
  have hp : HasFPowerSeriesOnBall (fun x : ℝ ↦ (1 + x) ^ n) p 0 ((1 / 2 : NNReal) : ENNReal) := by
    refine ⟨hr, by norm_num, fun {y} hy ↦ ?_⟩
    have hy' : |y| < 1 / 2 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_coe_iff] at hy
      · simpa using hy
      · exact norm_nonneg y
    rw [zero_add]
    refine (h n y (by linarith)).congr_fun fun j ↦ ?_
    simp [p, mul_comm]
  have e := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := n))
  have e2 := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q k fun _ ↦ 1) e
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, binomialSeries_apply, choose_eq] at e2
  simpa using e2

end Euler.E637
