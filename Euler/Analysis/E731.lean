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
# Euler, E731: the case `v = 1/z` (§§ 9–11, p. 8)

Leonhard Euler, « Solutio problematis ob singularia calculi artificia memorabilis », Mémoires de
l'Académie impériale des sciences de St. Pétersbourg 2 (1810), pp. 3–9.

**What the page states.** The curves for which `∫ v ds` is least, `v` being a function of the
distance `z`, have the equation `dΦ = dz/(z√(nnvvzz − 1))`. They are algebraic whenever `v` is a
power of `z`.

**What this file proves.** For `v = 1/z` the equation is that of the logarithmic spiral
`z = e^(cΦ)`, `c = √(nn − 1)` (`page_8`). It is not algebraic: a polynomial in `x` and `y` that
vanishes on it is zero (`not_algebraic`).
-/

open Real

namespace Euler.E731

/-- **p. 8**: the spiral satisfies the equation for `v = 1/z`. -/
@[euler "E731, 8"]
theorem page_8 (n Φ : ℝ) :
    let z := fun Φ ↦ exp (√(n ^ 2 - 1) * Φ)
    HasDerivAt z (z Φ * √(n ^ 2 * (1 / z Φ) ^ 2 * z Φ ^ 2 - 1)) Φ := by
  intro z
  have hz : z Φ ≠ 0 := (exp_pos _).ne'
  have e : n ^ 2 * (1 / z Φ) ^ 2 * z Φ ^ 2 - 1 = n ^ 2 - 1 := by field_simp
  rw [e]
  have h := ((hasDerivAt_id Φ).const_mul √(n ^ 2 - 1)).exp
  simpa using h

/-- **p. 8**: no polynomial, other than zero, vanishes on the spiral. -/
@[euler "E731, 8"]
theorem not_algebraic {c : ℝ} (hc : 0 < c) (F : MvPolynomial (Fin 2) ℝ)
    (h : ∀ Φ, MvPolynomial.eval ![exp (c * Φ) * cos Φ, exp (c * Φ) * sin Φ] F = 0) : F = 0 := by
  refine MvPolynomial.funext fun w ↦ ?_
  obtain ⟨r, θ, h0, h1⟩ : ∃ r θ : ℝ, w 0 = r * cos θ ∧ w 1 = r * sin θ := by
    refine ⟨‖(⟨w 0, w 1⟩ : ℂ)‖, Complex.arg ⟨w 0, w 1⟩, ?_, ?_⟩
    · rw [Complex.norm_mul_cos_arg]
    · rw [Complex.norm_mul_sin_arg]
  let G : Polynomial ℝ := MvPolynomial.aeval
    ![Polynomial.C (cos θ) * Polynomial.X, Polynomial.C (sin θ) * Polynomial.X] F
  have hG : ∀ r : ℝ, G.eval r = MvPolynomial.eval ![r * cos θ, r * sin θ] F := by
    intro r
    clear h
    induction F using MvPolynomial.induction_on with
    | C a => simp [G]
    | add p q hp hq => simp only [G, map_add, Polynomial.eval_add] at *; rw [hp, hq]
    | mul_X p i hp =>
      simp only [G, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
      rw [hp]
      congr 1
      fin_cases i
      · change Polynomial.eval r (Polynomial.C (cos θ) * Polynomial.X) = r * cos θ
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
      · change Polynomial.eval r (Polynomial.C (sin θ) * Polynomial.X) = r * sin θ
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  have hz : G = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot G ?_
    have inj : Function.Injective fun k : ℕ ↦ exp (c * (θ + k * (2 * π))) := by
      intro a b hab
      have h1 := exp_injective hab
      have h2 := mul_left_cancel₀ hc.ne' h1
      have h3 := mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (add_left_cancel h2)
      exact_mod_cast h3
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨k, rfl⟩
    have := h (θ + k * (2 * π))
    rw [cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi] at this
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hG]
    exact this
  have e : w = ![r * cos θ, r * sin θ] := by
    funext i; fin_cases i <;> simp [h0, h1]
  rw [map_zero, e, ← hG, hz, Polynomial.eval_zero]

end Euler.E731
