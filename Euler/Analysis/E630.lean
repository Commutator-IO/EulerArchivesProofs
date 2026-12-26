/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E464
import Euler.Attr

@[expose] public section

/-!
# Euler, E630: a wrong sign in the twelfth example (pp. 44–45)

Leonhard Euler, « Uberior explicatio methodi singularis nuper expositae integralia alias maxime
abscondita investigandi », Nova Acta Academiae Scientiarum Imperialis Petropolitanae 4 (1789), pp.
17–54.

**What the pages state.** Example XII integrates `xⁿ⁺ᵖ` three times with respect to `p`. The
integral from `0` to `1` of `xⁿ⁺ᵖ/(lx)³ − xⁿ(1/(lx)³ + p/(lx)² + pp/(2 lx))` is
`½(n + p + 1)² l (n + p + 1)/(n + 1) + ¾pp − ½(n + 1)p`.

**What this file proves.** The value with `− ¾pp`, for real `n, p ≥ 0` (`example_twelve`); the
printed one is false for every `p > 0` (`printed_false`).

**Limits.** The other examples are not treated; the lost factor `2` of example XI is left out.
-/

namespace Euler.E630

open Real MeasureTheory

/-- The integral with respect to the exponent, taken three times. -/
theorem triple {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n p : ℝ) :
    ∫ u in (0 : ℝ)..p, (p - u) ^ 2 / 2 * x ^ (n + u) = x ^ (n + p) / log x ^ 3 -
      x ^ n * (1 / log x ^ 3 + p / log x ^ 2 + p ^ 2 / (2 * log x)) := by
  have hl : log x ≠ 0 := (log_neg hx.1 hx.2).ne
  have hd : ∀ u ∈ Set.uIcc 0 p, HasDerivAt (fun u ↦ x ^ (n + u) *
      ((p - u) ^ 2 / (2 * log x) + (p - u) / log x ^ 2 + 1 / log x ^ 3))
      ((p - u) ^ 2 / 2 * x ^ (n + u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u ↦ x ^ (n + u)) (x ^ (n + u) * log x) u := by
      refine (((hasDerivAt_id u).const_add n).const_rpow hx.1).congr_deriv ?_
      simp only [id_eq]
      ring
    have h2 : HasDerivAt (fun u : ℝ ↦ p - u) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub p
    have h3 := h1.mul ((((h2.pow 2).div_const (2 * log x)).add (h2.div_const (log x ^ 2))).add_const
      (1 / log x ^ 3))
    refine h3.congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    field_simp
    ring
  have hc : Continuous fun u : ℝ ↦ (p - u) ^ 2 / 2 * x ^ (n + u) :=
    (by fun_prop : Continuous fun u : ℝ ↦ (p - u) ^ 2 / 2).mul
      (continuous_const.rpow (by fun_prop) fun _ ↦ Or.inl hx.1.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [sub_self, sub_zero, add_zero]
  ring

/-- Example XII, with the right sign. -/
@[euler "E630, 44–45"]
theorem example_twelve {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (x ^ (n + p) / log x ^ 3 -
      x ^ n * (1 / log x ^ 3 + p / log x ^ 2 + p ^ 2 / (2 * log x))) =
        (n + p + 1) ^ 2 / 2 * log ((n + p + 1) / (n + 1)) - 3 / 4 * p ^ 2 - (n + 1) * p / 2 := by
  have hm : Measurable (Function.uncurry fun x u : ℝ ↦ (p - u) ^ 2 / 2 * x ^ (n + u)) :=
    (((measurable_snd.const_sub p).pow_const 2).div_const 2).mul
      (measurable_fst.pow (measurable_snd.const_add n))
  rw [← E464.integral_congr_Ioo fun x hx ↦ triple hx n p,
    E464.swap_bounded (M := p ^ 2 / 2) hm hp fun x hx u hu ↦ ?_]
  · have h1 : ∀ u ∈ Set.uIcc 0 p, ∫ x in (0 : ℝ)..1, (p - u) ^ 2 / 2 * x ^ (n + u) =
        (p - u) ^ 2 / (2 * (n + u + 1)) := by
      intro u hu
      rw [Set.uIcc_of_le hp] at hu
      have hu0 : 0 < n + u + 1 := by linarith [hu.1]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), one_rpow,
        zero_rpow hu0.ne']
      field_simp
      ring
    rw [intervalIntegral.integral_congr h1]
    have hd : ∀ u ∈ Set.uIcc 0 p, HasDerivAt (fun u ↦ (n + p + 1) ^ 2 / 2 * log (n + u + 1) -
        (n + p + 1) * (n + u + 1) + (n + u + 1) ^ 2 / 4) ((p - u) ^ 2 / (2 * (n + u + 1))) u := by
      intro u hu
      rw [Set.uIcc_of_le hp] at hu
      have hu0 : 0 < n + u + 1 := by linarith [hu.1]
      have h2 : HasDerivAt (fun u : ℝ ↦ n + u + 1) 1 u :=
        ((hasDerivAt_id u).const_add n).add_const 1
      have h3 := (((h2.log hu0.ne').const_mul ((n + p + 1) ^ 2 / 2)).sub
        (h2.const_mul (n + p + 1))).add ((h2.pow 2).div_const 4)
      refine h3.congr_deriv ?_
      field_simp
      ring
    have hc : ContinuousOn (fun u : ℝ ↦ (p - u) ^ 2 / (2 * (n + u + 1))) (Set.uIcc 0 p) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_
      rw [Set.uIcc_of_le hp] at hu
      have hu0 : 0 < n + u + 1 := by linarith [hu.1]
      positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
      log_div (by positivity) (by positivity)]
    ring_nf
  · have h0 := rpow_nonneg hx.1.le (n + u)
    have h1 := rpow_le_one hx.1.le hx.2 (by linarith [hu.1] : 0 ≤ n + u)
    rw [abs_of_nonneg (by positivity)]
    have h2 : (p - u) ^ 2 ≤ p ^ 2 :=
      pow_le_pow_left₀ (by linarith [hu.2]) (by linarith [hu.1]) 2
    calc (p - u) ^ 2 / 2 * x ^ (n + u) ≤ (p - u) ^ 2 / 2 * 1 := by gcongr
      _ ≤ p ^ 2 / 2 := by linarith

/-- Example XII, as printed, is false for every `p > 0`. -/
@[euler "E630, 45"]
theorem printed_false {n p : ℝ} (hn : 0 ≤ n) (hp : 0 < p) :
    ∫ x in (0 : ℝ)..1, (x ^ (n + p) / log x ^ 3 -
      x ^ n * (1 / log x ^ 3 + p / log x ^ 2 + p ^ 2 / (2 * log x))) <
        (n + p + 1) ^ 2 / 2 * log ((n + p + 1) / (n + 1)) + 3 / 4 * p ^ 2 - (n + 1) * p / 2 := by
  rw [example_twelve hn hp.le]
  have : 0 < p ^ 2 := by positivity
  linarith

end Euler.E630
