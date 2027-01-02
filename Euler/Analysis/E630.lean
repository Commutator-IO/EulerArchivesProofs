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
# Euler, E630: Examples V–XII of Problem IV (pp. 40–45)

Leonhard Euler, « Uberior explicatio methodi singularis nuper expositae integralia alias maxime
abscondita investigandi », Nova Acta Academiae Scientiarum Imperialis Petropolitanae 4 (1789), pp.
17–54.

**What the pages state.** Examples V–VIII integrate `(1 − x)ᵏ (x^(n + p) − xⁿ)/lx` from `0` to
`1` (`k = 0, 1, 2, 3`) as `Σ ± C(k, j) l((n + p + j + 1)/(n + j + 1))`; Examples IX–XI the same with
`x^(n + p)/(lx)² − xⁿ(1/(lx)² + p/lx)`, as `Σ ± C(k, j)((n + p + j + 1) l(…) − p)`. Example XII
integrates `xⁿ⁺ᵖ` three times with respect to `p`. The integral from `0` to `1` of
`xⁿ⁺ᵖ/(lx)³ − xⁿ(1/(lx)³ + p/(lx)² + pp/(2 lx))` is
`½(n + p + 1)² l (n + p + 1)/(n + 1) + ¾pp − ½(n + 1)p`.

**What this file proves.** Both sums, for every `k` and real `n, p ≥ 0` (`weighted_one`,
`weighted_two`), and Examples V–XI as printed (`example_five` … `example_eleven`), the last with
the factor `2` its print loses. For Example XII, the value with `− ¾pp`, for real `n, p ≥ 0`
(`example_twelve`); the printed one is false for every `p > 0` (`printed_false`).

**Limits.** None for Examples V–XII. Problems I–III and the integrals of pp. 49–54 are not
treated.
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

/-! ### Examples V–XI: the weights `(1 − x)ᵏ` and `ν = 1, 2` -/

/-- The integral with respect to the exponent, taken once. -/
theorem single {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n p : ℝ) :
    ∫ u in (0 : ℝ)..p, x ^ (n + u) = (x ^ (n + p) - x ^ n) / log x := by
  have hl : log x ≠ 0 := (log_neg hx.1 hx.2).ne
  have hd : ∀ u ∈ Set.uIcc 0 p, HasDerivAt (fun u ↦ x ^ (n + u) / log x) (x ^ (n + u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u ↦ x ^ (n + u)) (x ^ (n + u) * log x) u := by
      refine (((hasDerivAt_id u).const_add n).const_rpow hx.1).congr_deriv ?_
      simp only [id_eq]
      ring
    refine (h1.div_const (log x)).congr_deriv ?_
    field_simp
  have hc : Continuous fun u : ℝ ↦ x ^ (n + u) :=
    continuous_const.rpow (by fun_prop) fun _ ↦ Or.inl hx.1.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), add_zero,
    sub_div]

/-- The integral with respect to the exponent, taken twice. -/
theorem double {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n p : ℝ) :
    ∫ u in (0 : ℝ)..p, (p - u) * x ^ (n + u) =
      x ^ (n + p) / log x ^ 2 - x ^ n * (1 / log x ^ 2 + p / log x) := by
  have hl : log x ≠ 0 := (log_neg hx.1 hx.2).ne
  have hd : ∀ u ∈ Set.uIcc 0 p, HasDerivAt (fun u ↦ x ^ (n + u) *
      ((p - u) / log x + 1 / log x ^ 2)) ((p - u) * x ^ (n + u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u ↦ x ^ (n + u)) (x ^ (n + u) * log x) u := by
      refine (((hasDerivAt_id u).const_add n).const_rpow hx.1).congr_deriv ?_
      simp only [id_eq]
      ring
    have h2 : HasDerivAt (fun u : ℝ ↦ p - u) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub p
    refine (h1.mul ((h2.div_const (log x)).add_const (1 / log x ^ 2))).congr_deriv ?_
    field_simp
    ring
  have hc : Continuous fun u : ℝ ↦ (p - u) * x ^ (n + u) :=
    (by fun_prop : Continuous fun u : ℝ ↦ p - u).mul
      (continuous_const.rpow (by fun_prop) fun _ ↦ Or.inl hx.1.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [sub_self, sub_zero, add_zero, zero_div, zero_add]
  ring

/-- `∫₀¹ (1 − x)ᵏ xᵃ dx = Σ (−1)ʲ C(k, j)/(a + j + 1)`. -/
theorem inner (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k * x ^ a =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (k.choose j : ℝ) / (a + j + 1) := by
  have e : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (1 - x) ^ k * x ^ a =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (k.choose j : ℝ) * x ^ (a + j) := by
    intro x hx
    rw [show (1 - x) = -x + 1 by ring, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rpow_add hx.1, rpow_natCast, one_pow, neg_pow]
    ring
  have hj : ∀ j : ℕ, -1 < a + j := fun j ↦ by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  rw [E464.integral_congr_Ioo e, intervalIntegral.integral_finsetSum fun j _ ↦
    ((intervalIntegral.intervalIntegrable_rpow' (hj j)).const_mul _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (hj j)), one_rpow,
    zero_rpow (by linarith [hj j])]
  ring

/-- The bound for the exchange of the two integrals. -/
theorem bound {k : ℕ} {n p x u : ℝ} (hn : 0 ≤ n) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hu : u ∈ Set.Ioc 0 p) : 0 ≤ (1 - x) ^ k * x ^ (n + u) ∧ (1 - x) ^ k * x ^ (n + u) ≤ 1 := by
  have h0 := rpow_nonneg hx.1.le (n + u)
  have h1 := rpow_le_one hx.1.le hx.2 (by linarith [hu.1] : 0 ≤ n + u)
  have h2 : 0 ≤ 1 - x := by linarith [hx.2]
  have h3 : (1 - x) ^ k ≤ 1 := pow_le_one₀ h2 (by linarith [hx.1])
  exact ⟨by positivity, by nlinarith [pow_nonneg h2 k]⟩

theorem cont_den {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) (j : ℕ) (c : ℝ) :
    ContinuousOn (fun u : ℝ ↦ c / (n + u + j + 1)) (Set.uIcc 0 p) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_
  rw [Set.uIcc_of_le hp] at hu
  have := hu.1
  positivity

/-- The outer integral, for `ν = 1`. -/
theorem outer_one {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) (j : ℕ) (c : ℝ) :
    ∫ u in (0 : ℝ)..p, c / (n + u + j + 1) = c * log ((n + p + j + 1) / (n + j + 1)) := by
  have hd : ∀ u ∈ Set.uIcc 0 p, HasDerivAt (fun u ↦ c * log (n + u + j + 1))
      (c / (n + u + j + 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le hp] at hu
    have hu0 : 0 < n + u + j + 1 := by have := hu.1; positivity
    have h2 : HasDerivAt (fun u : ℝ ↦ n + u + j + 1) 1 u :=
      (((hasDerivAt_id u).const_add n).add_const _).add_const 1
    refine ((h2.log hu0.ne').const_mul c).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cont_den hn hp j c).intervalIntegrable,
    log_div (by positivity) (by positivity)]
  ring_nf

/-- The outer integral, for `ν = 2`. -/
theorem outer_two {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) (j : ℕ) (c : ℝ) :
    ∫ u in (0 : ℝ)..p, (p - u) * (c / (n + u + j + 1)) =
      c * ((n + p + j + 1) * log ((n + p + j + 1) / (n + j + 1)) - p) := by
  have hd : ∀ u ∈ Set.uIcc 0 p, HasDerivAt (fun u ↦ c * ((n + p + j + 1) * log (n + u + j + 1) - u))
      ((p - u) * (c / (n + u + j + 1))) u := by
    intro u hu
    rw [Set.uIcc_of_le hp] at hu
    have hu0 : 0 < n + u + j + 1 := by have := hu.1; positivity
    have h2 : HasDerivAt (fun u : ℝ ↦ n + u + j + 1) 1 u :=
      (((hasDerivAt_id u).const_add n).add_const _).add_const 1
    refine ((((h2.log hu0.ne').const_mul (n + p + j + 1)).sub (hasDerivAt_id u)).const_mul
      c).congr_deriv ?_
    field_simp
    ring
  have hc : ContinuousOn (fun u ↦ (p - u) * (c / (n + u + j + 1))) (Set.uIcc 0 p) :=
    (by fun_prop : Continuous fun u : ℝ ↦ p - u).continuousOn.mul (cont_den hn hp j c)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    log_div (by positivity) (by positivity)]
  ring_nf

/-- **Examples V–VIII, pp. 40–42**, in general: the weight `(1 − x)ᵏ` and `ν = 1` give
`Σ (−1)ʲ C(k, j) l((n + p + j + 1)/(n + j + 1))`. -/
@[euler "E630, 40–42"]
theorem weighted_one (k : ℕ) {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k * ((x ^ (n + p) - x ^ n) / log x) =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (k.choose j : ℝ) *
        log ((n + p + j + 1) / (n + j + 1)) := by
  have hm : Measurable (Function.uncurry fun x u : ℝ ↦ (1 - x) ^ k * x ^ (n + u)) :=
    ((measurable_fst.const_sub 1).pow_const k).mul
      (measurable_fst.pow (measurable_snd.const_add n))
  rw [← E464.integral_congr_Ioo fun x hx ↦ (show ∫ u in (0 : ℝ)..p,
      (1 - x) ^ k * x ^ (n + u) = (1 - x) ^ k * ((x ^ (n + p) - x ^ n) / log x) by
    rw [intervalIntegral.integral_const_mul, single hx]),
    E464.swap_bounded (M := 1) hm hp fun x hx u hu ↦ ?_]
  · have h1 : ∀ u ∈ Set.uIcc 0 p, ∫ x in (0 : ℝ)..1, (1 - x) ^ k * x ^ (n + u) =
        ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (k.choose j : ℝ) / (n + u + j + 1) := by
      intro u hu
      rw [Set.uIcc_of_le hp] at hu
      exact inner k (by linarith [hu.1])
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_finsetSum fun j _ ↦
      (cont_den hn hp j _).intervalIntegrable]
    exact Finset.sum_congr rfl fun j _ ↦ outer_one hn hp j _
  · have := bound (k := k) hn hx hu
    rw [abs_of_nonneg this.1]
    exact this.2

/-- **Examples IX–XI, pp. 42–44**, in general: the weight `(1 − x)ᵏ` and `ν = 2` give
`Σ (−1)ʲ C(k, j) ((n + p + j + 1) l((n + p + j + 1)/(n + j + 1)) − p)`. -/
@[euler "E630, 42–44"]
theorem weighted_two (k : ℕ) {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k *
        (x ^ (n + p) / log x ^ 2 - x ^ n * (1 / log x ^ 2 + p / log x)) =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (k.choose j : ℝ) *
        ((n + p + j + 1) * log ((n + p + j + 1) / (n + j + 1)) - p) := by
  have hm : Measurable (Function.uncurry fun x u : ℝ ↦ (p - u) * ((1 - x) ^ k * x ^ (n + u))) :=
    (measurable_snd.const_sub p).mul (((measurable_fst.const_sub 1).pow_const k).mul
      (measurable_fst.pow (measurable_snd.const_add n)))
  rw [← E464.integral_congr_Ioo fun x hx ↦ (show ∫ u in (0 : ℝ)..p,
      (p - u) * ((1 - x) ^ k * x ^ (n + u)) =
        (1 - x) ^ k * (x ^ (n + p) / log x ^ 2 - x ^ n * (1 / log x ^ 2 + p / log x)) by
    rw [← double hx, ← intervalIntegral.integral_const_mul]
    congr 1; ext u; ring),
    E464.swap_bounded (M := p) hm hp fun x hx u hu ↦ ?_]
  · have h1 : ∀ u ∈ Set.uIcc 0 p, ∫ x in (0 : ℝ)..1, (p - u) * ((1 - x) ^ k * x ^ (n + u)) =
        ∑ j ∈ Finset.range (k + 1), (p - u) * ((-1) ^ j * (k.choose j : ℝ) / (n + u + j + 1)) := by
      intro u hu
      rw [Set.uIcc_of_le hp] at hu
      rw [intervalIntegral.integral_const_mul, inner k (by linarith [hu.1]), Finset.mul_sum]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_finsetSum
      (f := fun j u ↦ (p - u) * ((-1) ^ j * (k.choose j : ℝ) / (n + u + j + 1))) fun j _ ↦
      ((by fun_prop : Continuous fun u : ℝ ↦ p - u).continuousOn.mul
        (cont_den hn hp j _)).intervalIntegrable]
    exact Finset.sum_congr rfl fun j _ ↦ outer_two hn hp j _
  · have := bound (k := k) hn hx hu
    rw [abs_of_nonneg (mul_nonneg (by linarith [hu.2]) this.1)]
    calc (p - u) * ((1 - x) ^ k * x ^ (n + u)) ≤ (p - u) * 1 :=
          mul_le_mul_of_nonneg_left this.2 (by linarith [hu.2])
      _ ≤ p := by linarith [hu.1]

/-- **Example V, p. 40**: `∫ (x^(n + p) − xⁿ)/lx dx = l((n + p + 1)/(n + 1))`, Euler's theorem. -/
@[euler "E630, 40"]
theorem example_five {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (x ^ (n + p) - x ^ n) / log x = log ((n + p + 1) / (n + 1)) := by
  have h := weighted_one 0 hn hp
  simp only [pow_zero, one_mul, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
    mul_one, Nat.cast_zero, add_zero] at h
  exact h

/-- **Example VI, pp. 40–41**: `∫ (1 − x)(x^(n + p) − xⁿ)/lx dx`, the double integral at `x = 1`. -/
@[euler "E630, 40"]
theorem example_six {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (1 - x) * ((x ^ (n + p) - x ^ n) / log x) =
      log ((n + p + 1) / (n + 1)) - log ((n + p + 2) / (n + 2)) := by
  have h := weighted_one 1 hn hp
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [h]; norm_num; ring_nf

/-- **Example VII, p. 41**. -/
@[euler "E630, 41"]
theorem example_seven {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ 2 * ((x ^ (n + p) - x ^ n) / log x) =
      log ((n + p + 1) / (n + 1)) - 2 * log ((n + p + 2) / (n + 2)) +
        log ((n + p + 3) / (n + 3)) := by
  rw [weighted_one 2 hn hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]; ring_nf

/-- **Example VIII, pp. 41–42**. -/
@[euler "E630, 41–42"]
theorem example_eight {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ 3 * ((x ^ (n + p) - x ^ n) / log x) =
      log ((n + p + 1) / (n + 1)) - 3 * log ((n + p + 2) / (n + 2)) +
        3 * log ((n + p + 3) / (n + 3)) - log ((n + p + 4) / (n + 4)) := by
  rw [weighted_one 3 hn hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]; ring_nf

/-- **Example IX, p. 42**. -/
@[euler "E630, 42"]
theorem example_nine {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (x ^ (n + p) / log x ^ 2 - x ^ n * (1 / log x ^ 2 + p / log x)) =
      (n + p + 1) * log ((n + p + 1) / (n + 1)) - p := by
  have h := weighted_two 0 hn hp
  simp only [pow_zero, one_mul, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
    Nat.cast_zero, add_zero] at h
  exact h

/-- **Example X, pp. 42–43**. -/
@[euler "E630, 43"]
theorem example_ten {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (1 - x) * (x ^ (n + p) / log x ^ 2 - x ^ n * (1 / log x ^ 2 + p / log x)) =
      (n + p + 1) * log ((n + p + 1) / (n + 1)) - (n + p + 2) * log ((n + p + 2) / (n + 2)) := by
  have h := weighted_two 1 hn hp
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [h]; norm_num; ring_nf

/-- **Example XI, pp. 43–44**, with the factor `2` that the print loses in its second line:
`(n + p + 1) l(…) − 2(n + p + 2) l((n + p + 2)/(n + 2)) + (n + p + 3) l((n + p + 3)/(n + 3))`. -/
@[euler "E630, 44"]
theorem example_eleven {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ 2 *
        (x ^ (n + p) / log x ^ 2 - x ^ n * (1 / log x ^ 2 + p / log x)) =
      (n + p + 1) * log ((n + p + 1) / (n + 1)) - 2 * ((n + p + 2) * log ((n + p + 2) / (n + 2))) +
        (n + p + 3) * log ((n + p + 3) / (n + 3)) := by
  rw [weighted_two 2 hn hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]; ring_nf

end Euler.E630
