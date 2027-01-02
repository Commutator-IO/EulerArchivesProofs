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
# Euler, E630: Problems I–III and Examples V–XII of Problem IV (pp. 23–45)

Leonhard Euler, « Uberior explicatio methodi singularis nuper expositae integralia alias maxime
abscondita investigandi », Nova Acta Academiae Scientiarum Imperialis Petropolitanae 4 (1789), pp.
17–54.

**What the pages state.** Problem I (pp. 23–27) gives, at `x = 1`, the derivatives of
`x^(n + p) (lx)^ν`: Examples I–IV, `1`, `2(n + p) − 1`, `0` and `2` for `ν = 1, 2` and the first and
second derivatives. Problem II (pp. 27–32) integrates `x^(n + p) (lx)^ν` from `0` to `1`:
`± 1·2⋯ν/(n + p + 1)^(ν + 1)` (Examples I–IV), and Examples V–VIII integrate it two and three times,
read by the Propositio of p. 31 as one integral with the weight `(1 − x)^(μ − 1)/(μ − 1)!`. Problem
III (pp. 32–37) takes the `ν`-fold integral `R` of `x^(n + p)` with respect to `p` and finds, at
`x = 1`, `R = p^ν/ν!` (Examples II–IV), `∂R/∂x = p^ν (n(ν + 1) + p)/(ν + 1)!` (Examples I and V) and
`∂²R/∂x² = n(n − 1)p^ν/ν! + (2n − 1)p^(ν + 1)/(ν + 1)! + 2p^(ν + 2)/(ν + 2)!` (Example VI). Examples
V–VIII of Problem IV integrate `(1 − x)ᵏ (x^(n + p) − xⁿ)/lx` from `0` to `1` (`k = 0, 1, 2, 3`) as
`Σ ± C(k, j) l((n + p + j + 1)/(n + j + 1))`; Examples IX–XI the same with
`x^(n + p)/(lx)² − xⁿ(1/(lx)² + p/lx)`, as `Σ ± C(k, j)((n + p + j + 1) l(…) − p)`. Example XII
integrates `xⁿ⁺ᵖ` three times with respect to `p`. The integral from `0` to `1` of
`xⁿ⁺ᵖ/(lx)³ − xⁿ(1/(lx)³ + p/(lx)² + pp/(2 lx))` is
`½(n + p + 1)² l (n + p + 1)/(n + 1) + ¾pp − ½(n + 1)p`.

**What this file proves.** Both sums, for every `k` and real `n, p ≥ 0` (`weighted_one`,
`weighted_two`), and Examples V–XI as printed (`example_five` … `example_eleven`), the last with the
factor `2` its print loses. For Example XII, the value with `− ¾pp`, for real `n, p ≥ 0`
(`example_twelve`); the printed one is false for every `p > 0` (`printed_false`). Problem I,
Examples I–IV, for every real `n + p` (`problem_one_examples`). The Corollarium for every `μ` and
`ν`: at `x = 1`, `∂^μ (x^(n + p) (lx)^ν)/∂x^μ = ∂^ν M/∂p^ν` with
`M = (n + p)(n + p − 1)⋯(n + p − μ + 1)` (`corollarium`). The Scholion with `V = xᵖX`, for every
`μ`, `ν` and every `X` of class `C^μ` near `1`: `M = Σ C(μ, i) p(p − 1)⋯(p − i + 1) A⁽μ⁻ⁱ⁾`
(`scholion`), the value `0` when `ν > μ` (`scholion_vanish`), and the six values of p. 27
(`scholion_values`). Euler's « always `0` except for `ν = 1` » for the first derivative supposes
`ν ≥ 1`; for `ν = 0` the value is `pA + A'`. Problem II for every `ν` and `n + p > 0`
(`integral_pow_log`, `problem_two_examples`), and Examples V–VIII through the weight `(1 − x)ᵏ`
(`weighted_log`, `problem_two_iterated`). Problem III, Examples I–VI, as limits at `x → 1`
(`R_tendsto`, `problem_three_examples`, `problem_three_one`, `problem_three_five`,
`problem_three_six`). Example I of Problem II prints `(n + p − 1)²` for `(n + p + 1)²`, Example VIII
`(n + p + 2)` for `(n + p + 3)` in its last term, and Example VI of Problem III lacks the factor `2`
of its last term.

**Limits.** Of Problem I, the Solutio for an arbitrary `V(x, p)` (the exchange of the
differentiations in `x` and `p`) is proved only through the cases `V = x^(n + p)` and `V = xᵖX`.
Problem II needs `n + p > 0`. The integrals of pp. 49–54 are not treated.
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

/-! ### Problem I: the derivatives at `x = 1` -/

theorem hasDerivAt_pow_log (s : ℝ) (ν : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ x ^ s * log x ^ (ν + 1))
      (x ^ (s - 1) * (s * log x ^ (ν + 1) + (ν + 1) * log x ^ ν)) x := by
  refine ((hasDerivAt_rpow_const (p := s) (Or.inl hx.ne')).mul
    ((hasDerivAt_log hx.ne').pow (ν + 1))).congr_deriv ?_
  rw [rpow_sub_one hx.ne', Nat.add_sub_cancel]
  simp only [Pi.pow_apply]
  push_cast
  field_simp

/-- **Problem I, Examples I–IV, pp. 25–26**: at `x = 1`, with `s = n + p`,
`d(xˢ lx)/dx = 1`, `dd(xˢ lx)/dx² = 2s − 1`, `d(xˢ (lx)²)/dx = 0` and `dd(xˢ (lx)²)/dx² = 2`. -/
@[euler "E630, 25–26"]
theorem problem_one_examples (s : ℝ) :
    deriv (fun x ↦ x ^ s * log x) 1 = 1 ∧
    deriv (deriv fun x ↦ x ^ s * log x) 1 = 2 * s - 1 ∧
    deriv (fun x ↦ x ^ s * log x ^ 2) 1 = 0 ∧
    deriv (deriv fun x ↦ x ^ s * log x ^ 2) 1 = 2 := by
  have e0 := fun {x : ℝ} (hx : 0 < x) ↦ hasDerivAt_pow_log s 0 hx
  have e1 := fun {x : ℝ} (hx : 0 < x) ↦ hasDerivAt_pow_log s 1 hx
  simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, one_mul] at e0 e1
  norm_num at e1
  have ev : ∀ᶠ x in nhds (1 : ℝ), 0 < x := Ioi_mem_nhds one_pos
  have d0 : deriv (fun x ↦ x ^ s * log x) =ᶠ[nhds 1]
      fun x ↦ x ^ (s - 1) * (s * log x + 1) := ev.mono fun x hx ↦ (e0 hx).deriv
  have d1 : deriv (fun x ↦ x ^ s * log x ^ 2) =ᶠ[nhds 1]
      fun x ↦ x ^ (s - 1) * (s * log x ^ 2 + 2 * log x) := ev.mono fun x hx ↦ (e1 hx).deriv
  have hr := hasDerivAt_rpow_const (x := (1 : ℝ)) (p := s - 1) (Or.inl one_ne_zero)
  have hl := hasDerivAt_log (x := (1 : ℝ)) one_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(e0 one_pos).deriv]; simp
  · rw [d0.deriv_eq, (hr.fun_mul ((hl.const_mul s).add_const 1)).deriv]; simp; ring
  · rw [(e1 one_pos).deriv]; simp
  · rw [d1.deriv_eq, (hr.fun_mul (((hl.fun_pow 2).const_mul s).fun_add
      (hl.const_mul 2))).deriv]
    simp

/-! ### Problem II: `∫₀¹ xˢ (lx)^ν dx` -/

/-- `xˢ (lx)^ν` is continuous on `[0, 1]`, with the value `0` at `0`, for `s > 0`. -/
theorem cont_pow_log {s : ℝ} (hs : 0 < s) (ν : ℕ) :
    ContinuousOn (fun x : ℝ ↦ x ^ s * log x ^ ν) (Set.Icc 0 1) := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simp only [pow_zero, mul_one]
    exact (continuous_rpow_const hs.le).continuousOn
  have hr : 0 < s / ν := by positivity
  have e : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ s * log x ^ ν =
      ((ν / s) * (x ^ (s / ν) * log (x ^ (s / ν)))) ^ ν := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [zero_rpow hs.ne', zero_rpow hr.ne', zero_mul, zero_mul, mul_zero,
        zero_pow hν.ne']
    · rw [log_rpow hx0, mul_pow, mul_pow, mul_pow, ← rpow_natCast (x ^ (s / ν)),
        ← rpow_mul hx0.le, div_mul_cancel₀ _ (by positivity : (ν : ℝ) ≠ 0)]
      have h1 : ((ν : ℝ) / s) ^ ν * (s / ν) ^ ν = 1 := by
        rw [← mul_pow, div_mul_div_comm, mul_comm (ν : ℝ) s, div_self (by positivity), one_pow]
      linear_combination (-(x ^ s * log x ^ ν)) * h1
  refine ContinuousOn.congr ?_ e
  exact ((continuous_const.mul (continuous_mul_log.comp (continuous_rpow_const hr.le))).pow
    ν).continuousOn

/-- **Problem II, Example IV, p. 29**: `∫₀¹ xˢ (lx)^ν dx = ± 1·2·3⋯ν/(s + 1)^(ν + 1)`, the sign
`+` for `ν` even. -/
@[euler "E630, 29"]
theorem integral_pow_log (ν : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, x ^ s * log x ^ ν = (-1) ^ ν * ν.factorial / (s + 1) ^ (ν + 1) := by
  induction ν with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow (by linarith)]
    ring
  | succ ν ih =>
    have hs1 : 0 < s + 1 := by linarith
    have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt
        (fun x ↦ x ^ (s + 1) * log x ^ (ν + 1) / (s + 1))
        (x ^ s * log x ^ (ν + 1) + (ν + 1) / (s + 1) * (x ^ s * log x ^ ν)) x := by
      intro x hx
      have h1 := hasDerivAt_rpow_const (p := s + 1) (Or.inl hx.1.ne')
      have h2 := ((hasDerivAt_log hx.1.ne').pow (ν + 1))
      refine ((h1.mul h2).div_const (s + 1)).congr_deriv ?_
      rw [show s + 1 - 1 = s by ring, rpow_add_one hx.1.ne']
      simp only [Pi.pow_apply, Nat.add_sub_cancel]
      field_simp
      push_cast
      linear_combination (x ^ s * log x ^ ν * (ν + 1)) * mul_inv_cancel₀ hx.1.ne'
    have hc1 := cont_pow_log hs (ν + 1)
    have hc0 := cont_pow_log hs ν
    have hF : ContinuousOn (fun x ↦ x ^ (s + 1) * log x ^ (ν + 1) / (s + 1)) (Set.Icc 0 1) :=
      (cont_pow_log (by linarith) (ν + 1)).div_const _
    have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi0 := (hc0.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul
      ((ν + 1) / (s + 1))
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF hd
      (hi1.add hi0)
    rw [intervalIntegral.integral_add hi1 hi0, intervalIntegral.integral_const_mul, ih] at key
    simp only [log_one, zero_rpow (by linarith : s + 1 ≠ 0), one_rpow] at key
    rw [Nat.factorial_succ]
    push_cast
    field_simp at key ⊢
    linear_combination key

/-- **Problem II, Examples I–III, pp. 28–29**: `ν = 1, 2, 3`. In Example I the print has
`(n + p − 1)²` for `(n + p + 1)²`. -/
@[euler "E630, 28"]
theorem problem_two_examples {n p : ℝ} (h : 0 < n + p) :
    ∫ x in (0 : ℝ)..1, x ^ (n + p) * log x = -1 / (n + p + 1) ^ 2 ∧
    ∫ x in (0 : ℝ)..1, x ^ (n + p) * log x ^ 2 = 2 / (n + p + 1) ^ 3 ∧
    ∫ x in (0 : ℝ)..1, x ^ (n + p) * log x ^ 3 = -6 / (n + p + 1) ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · have := integral_pow_log 1 h
    simp only [pow_one] at this
    rw [this]; norm_num
  · rw [integral_pow_log 2 h]; norm_num [Nat.factorial]
  · rw [integral_pow_log 3 h]; norm_num [Nat.factorial]

/-- The weight `(1 − x)ᵏ`, by which the Propositio of p. 31 reads the `k + 1` integrations of
Problem II: `∫₀¹ (1 − x)ᵏ xˢ (lx)^ν dx = Σ (−1)ʲ C(k, j) (±ν!)/(s + j + 1)^(ν + 1)`. -/
theorem weighted_log (k ν : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k * (x ^ s * log x ^ ν) =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (k.choose j : ℝ) *
        ((-1) ^ ν * ν.factorial / (s + j + 1) ^ (ν + 1)) := by
  have e : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (1 - x) ^ k * (x ^ s * log x ^ ν) =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (k.choose j : ℝ) * (x ^ (s + j) * log x ^ ν) := by
    intro x hx
    rw [show (1 - x) = -x + 1 by ring, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rpow_add hx.1, rpow_natCast, one_pow, neg_pow]
    ring
  have hj : ∀ j : ℕ, 0 < s + j := fun j ↦ by positivity
  rw [E464.integral_congr_Ioo e, intervalIntegral.integral_finsetSum fun j _ ↦
    (((cont_pow_log (hj j) ν).intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow_log ν (hj j)]

/-- **Problem II, Examples V–VIII, pp. 29–30**, read by the Propositio of p. 31 as
`∫₀¹ (1 − x)^(μ − 1) xˢ (lx)^ν dx/(μ − 1)!`. Example VIII with its misprints put right: the last
denominator is `(n + p + 3)^(ν + 1)`, and the first term has the sign `±` too. -/
@[euler "E630, 29–30"]
theorem problem_two_iterated (ν : ℕ) {n p : ℝ} (h : 0 < n + p) :
    ∫ x in (0 : ℝ)..1, (1 - x) * (x ^ (n + p) * log x) =
      -1 / (n + p + 1) ^ 2 + 1 / (n + p + 2) ^ 2 ∧
    ∫ x in (0 : ℝ)..1, (1 - x) * (x ^ (n + p) * log x ^ 2) =
      2 / (n + p + 1) ^ 3 - 2 / (n + p + 2) ^ 3 ∧
    ∫ x in (0 : ℝ)..1, (1 - x) * (x ^ (n + p) * log x ^ ν) =
      (-1) ^ ν * ν.factorial * (1 / (n + p + 1) ^ (ν + 1) - 1 / (n + p + 2) ^ (ν + 1)) ∧
    (∫ x in (0 : ℝ)..1, (1 - x) ^ 2 * (x ^ (n + p) * log x ^ ν)) / 2 =
      (-1) ^ ν * (ν.factorial / 2) * (1 / (n + p + 1) ^ (ν + 1) - 2 / (n + p + 2) ^ (ν + 1) +
        1 / (n + p + 3) ^ (ν + 1)) := by
  have w1 := fun ν ↦ weighted_log 1 ν h
  simp only [pow_one] at w1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := w1 1; simp only [pow_one] at this
    rw [this]; simp [Finset.sum_range_succ]; ring
  · rw [w1 2]; simp [Finset.sum_range_succ, Nat.factorial]; ring
  · rw [w1 ν]; simp [Finset.sum_range_succ]; ring
  · rw [weighted_log 2 ν h]; simp [Finset.sum_range_succ, Nat.choose]; ring

/-! ### Problem III: the values at `x = 1` -/

/-- Euler's `R` of Problem III (p. 33), the `ν`-fold integral of `x^(n + p)` with respect to `p`:
`x^(n + p)/(lx)^ν − xⁿ (1/(lx)^ν + p/(lx)^(ν − 1) + ⋯ + p^(ν − 1)/((ν − 1)! lx))`. -/
noncomputable def R (n p : ℝ) (ν : ℕ) (x : ℝ) : ℝ :=
  x ^ (n + p) / log x ^ ν - x ^ n * ∑ k ∈ Finset.range ν, p ^ k / (k.factorial * log x ^ (ν - k))

/-- The remainder of the exponential series after the term in `tᵛ`. -/
noncomputable def rem (ν : ℕ) (t : ℝ) : ℝ :=
  exp t - ∑ k ∈ Finset.range (ν + 1), t ^ k / k.factorial

theorem R_eq {n p x : ℝ} (ν : ℕ) (hx : 0 < x) (hl : log x ≠ 0) :
    R n p ν x = x ^ n * (p ^ ν / ν.factorial + rem ν (p * log x) / log x ^ ν) := by
  have hs : ∑ k ∈ Finset.range ν, p ^ k / (k.factorial * log x ^ (ν - k)) =
      (∑ k ∈ Finset.range ν, (p * log x) ^ k / k.factorial) / log x ^ ν := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← pow_mul_pow_sub (log x) (Finset.mem_range.1 hk).le]
    field_simp
    ring
  rw [R, hs, rem, Finset.sum_range_succ, rpow_add hx, rpow_def_of_pos hx p, mul_comm (log x) p]
  field_simp
  ring

/-- **Problem III, Example IV, p. 36**: `R`, at `x = 1`, is `p^ν/ν!`. -/
@[euler "E630, 36"]
theorem R_tendsto (n p : ℝ) (ν : ℕ) :
    Filter.Tendsto (R n p ν) (nhdsWithin 1 {1}ᶜ) (nhds (p ^ ν / ν.factorial)) := by
  set C : ℝ := ((ν + 1).succ : ℝ) / ((ν + 1).factorial * (ν + 1 : ℕ))
  have hlog : Filter.Tendsto log (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
    simpa using ((continuousAt_log one_ne_zero).tendsto).mono_left nhdsWithin_le_nhds
  have hxn : Filter.Tendsto (fun x : ℝ ↦ x ^ n) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    simpa using ((continuousAt_rpow_const 1 n (Or.inl one_ne_zero)).tendsto).mono_left
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in nhdsWithin (1 : ℝ) {1}ᶜ, 0 < x ∧ x ≠ 1 :=
    (Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)) fun _ h ↦ h).and
      self_mem_nhdsWithin
  have hsmall : ∀ᶠ x in nhdsWithin (1 : ℝ) {1}ᶜ, |log x| < 1 / (|p| + 1) :=
    (hlog.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 / (|p| + 1) by
      rw [abs_zero]; positivity))).mono fun _ h ↦ h
  have hE : Filter.Tendsto (fun x ↦ rem ν (p * log x) / log x ^ ν) (nhdsWithin 1 {1}ᶜ)
      (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using ((hlog.abs).const_mul (|p| ^ (ν + 1) * C)))
    filter_upwards [hpos, hsmall] with x ⟨hx, hx1⟩ hs
    have hl : log x ≠ 0 := log_ne_zero_of_pos_of_ne_one hx hx1
    have hp1 : |p * log x| ≤ 1 := by
      rw [abs_mul]
      calc |p| * |log x| ≤ |p| * (1 / (|p| + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have hb := exp_bound hp1 (n := ν + 1) (Nat.succ_pos ν)
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
    calc |rem ν (p * log x)| ≤ |p * log x| ^ (ν + 1) * C := hb
      _ = |p| ^ (ν + 1) * C * |log x| * |log x| ^ ν := by rw [abs_mul]; ring
  have key := hxn.mul ((tendsto_const_nhds (x := p ^ ν / ν.factorial)).add hE)
  rw [add_zero, one_mul] at key
  refine key.congr' ?_
  filter_upwards [hpos] with x ⟨hx, hx1⟩
  rw [R_eq ν hx (log_ne_zero_of_pos_of_ne_one hx hx1)]

/-- **Problem III, Examples II and III, pp. 35–36**: `(x^(n + p) − xⁿ)/lx = p` and
`(x^(n + p) − xⁿ)/(lx)² − pxⁿ/lx = pp/2` at `x = 1`. -/
@[euler "E630, 35–36"]
theorem problem_three_examples (n p : ℝ) :
    Filter.Tendsto (fun x ↦ (x ^ (n + p) - x ^ n) / log x) (nhdsWithin 1 {1}ᶜ) (nhds p) ∧
    Filter.Tendsto (fun x ↦ (x ^ (n + p) - x ^ n) / log x ^ 2 - p * x ^ n / log x)
      (nhdsWithin 1 {1}ᶜ) (nhds (p ^ 2 / 2)) := by
  constructor
  · have := R_tendsto n p 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this
    refine this.congr fun x ↦ ?_
    simp [R]
    ring
  · have := R_tendsto n p 2
    simp only [Nat.factorial_two, Nat.cast_ofNat] at this
    refine this.congr fun x ↦ ?_
    simp [R, Finset.sum_range_succ]
    ring

theorem rem_succ (m : ℕ) (t : ℝ) : rem m t = t ^ (m + 1) / (m + 1).factorial + rem (m + 1) t := by
  rw [rem, rem, Finset.sum_range_succ _ (m + 1)]; ring

theorem hasDerivAt_rem (m : ℕ) (t : ℝ) :
    HasDerivAt (rem m) (rem m t + t ^ m / m.factorial) t := by
  have hs : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1), t ^ k / (k.factorial : ℝ))
      (∑ k ∈ Finset.range (m + 1), ((k : ℝ) * t ^ (k - 1)) / (k.factorial : ℝ)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k t).div_const _
  refine ((hasDerivAt_exp t).sub hs).congr_deriv ?_
  rw [rem, Finset.sum_range_succ' _ m]
  have : ∀ j ∈ Finset.range m, ((j + 1 : ℕ) * t ^ (j + 1 - 1)) / ((j + 1).factorial : ℝ) =
      t ^ j / j.factorial := fun j _ ↦ by
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
  rw [Finset.sum_congr rfl this, Finset.sum_range_succ _ m]
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]
  ring

/-- `G m x = rem m (p lx)/(lx)^m`. -/
noncomputable def G (p : ℝ) (m : ℕ) (x : ℝ) : ℝ := rem m (p * log x) / log x ^ m

/-- The rule for the derivatives: `x G'_m = p^(m + 1)/(m + 1)! + p G_m − m G_(m + 1)`. -/
theorem hasDerivAt_G (p : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) (hl : log x ≠ 0) :
    HasDerivAt (G p m) ((p ^ (m + 1) / (m + 1).factorial + p * G p m x - m * G p (m + 1) x) / x)
      x := by
  have h1 : HasDerivAt (fun x ↦ p * log x) (p * x⁻¹) x := (hasDerivAt_log hx.ne').const_mul p
  have h2 := (hasDerivAt_rem m (p * log x)).comp x h1
  have h3 : HasDerivAt (fun x ↦ log x ^ m) (m * log x ^ (m - 1) * x⁻¹) x :=
    (hasDerivAt_log hx.ne').pow m
  refine (h2.div h3 (pow_ne_zero _ hl)).congr_deriv ?_
  simp only [G, Function.comp_apply]
  rw [rem_succ m (p * log x)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; field_simp; ring
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast
    field_simp
    ring

theorem G_tendsto (p : ℝ) (m : ℕ) :
    Filter.Tendsto (G p m) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
  have h := R_tendsto 0 p m
  have hR : ∀ᶠ x in nhdsWithin (1 : ℝ) {1}ᶜ, G p m x = R 0 p m x - p ^ m / m.factorial := by
    filter_upwards [(Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos))
      fun _ h ↦ h).and self_mem_nhdsWithin] with x ⟨hx, hx1⟩
    rw [R_eq m hx (log_ne_zero_of_pos_of_ne_one hx hx1), rpow_zero, one_mul, G]; ring
  simpa using (h.sub_const (p ^ m / m.factorial)).congr' (hR.mono fun _ h ↦ h.symm)

theorem near_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : {y : ℝ | 0 < y ∧ y ≠ 1} ∈ nhds x :=
  (isOpen_Ioi.inter isOpen_ne).mem_nhds (s := Set.Ioi 0 ∩ {y | y ≠ 1}) ⟨hx, hx1⟩

theorem eventually_near_one : ∀ᶠ x in nhdsWithin (1 : ℝ) {1}ᶜ, 0 < x ∧ x ≠ 1 :=
  (Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)) fun _ h ↦ h).and
    self_mem_nhdsWithin

/-- The first derivative of `R`, away from `x = 1`. -/
noncomputable def D1 (n p : ℝ) (ν : ℕ) (x : ℝ) : ℝ :=
  x ^ (n - 1) * (n * (p ^ ν / ν.factorial) + p ^ (ν + 1) / (ν + 1).factorial +
    (n + p) * G p ν x - ν * G p (ν + 1) x)

theorem hasDerivAt_R (n p : ℝ) (ν : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt (R n p ν) (D1 n p ν x) x := by
  have hl := log_ne_zero_of_pos_of_ne_one hx hx1
  have he : (fun y ↦ y ^ n * (p ^ ν / ν.factorial + G p ν y)) =ᶠ[nhds x] R n p ν :=
    Filter.eventually_of_mem (near_one hx hx1) fun y ⟨hy, hy1⟩ ↦
      (R_eq ν hy (log_ne_zero_of_pos_of_ne_one hy hy1)).symm
  refine (((hasDerivAt_rpow_const (p := n) (Or.inl hx.ne')).mul
    ((hasDerivAt_G p ν hx hl).const_add (p ^ ν / ν.factorial))).congr_of_eventuallyEq
    he.symm).congr_deriv ?_
  rw [D1, rpow_sub_one hx.ne']
  field_simp
  ring

/-- The second derivative of `R`, away from `x = 1`. -/
noncomputable def D2 (n p : ℝ) (ν : ℕ) (x : ℝ) : ℝ :=
  x ^ (n - 2) * ((n - 1) * (n * (p ^ ν / ν.factorial) + p ^ (ν + 1) / (ν + 1).factorial +
    (n + p) * G p ν x - ν * G p (ν + 1) x) +
    (n + p) * (p ^ (ν + 1) / (ν + 1).factorial + p * G p ν x - ν * G p (ν + 1) x) -
    ν * (p ^ (ν + 2) / (ν + 2).factorial + p * G p (ν + 1) x - (ν + 1 : ℕ) * G p (ν + 2) x))

theorem hasDerivAt_D1 (n p : ℝ) (ν : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt (D1 n p ν) (D2 n p ν x) x := by
  have hl := log_ne_zero_of_pos_of_ne_one hx hx1
  have h := (hasDerivAt_rpow_const (p := n - 1) (Or.inl hx.ne')).mul
    ((((hasDerivAt_G p ν hx hl).const_mul (n + p)).sub
      ((hasDerivAt_G p (ν + 1) hx hl).const_mul (ν : ℝ))).const_add
      (n * (p ^ ν / ν.factorial) + p ^ (ν + 1) / (ν + 1).factorial))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [D1, Pi.mul_apply, Pi.sub_apply]; ring)).congr_deriv ?_
  rw [D2, show n - 1 - 1 = n - 2 by ring, show n - 2 = (n - 1) - 1 by ring,
    rpow_sub_one hx.ne' (n - 1)]
  simp only [Pi.sub_apply]
  push_cast
  field_simp
  ring

theorem rpow_tendsto (a : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ a) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
  simpa using ((continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto).mono_left
    nhdsWithin_le_nhds

/-- **Problem III, Example V, p. 36**: `∂R/∂x`, at `x = 1`, is `p^ν (n(ν + 1) + p)/(ν + 1)!`. -/
@[euler "E630, 36"]
theorem problem_three_five (n p : ℝ) (ν : ℕ) :
    Filter.Tendsto (deriv (R n p ν)) (nhdsWithin 1 {1}ᶜ)
      (nhds (p ^ ν * (n * (ν + 1) + p) / (ν + 1).factorial)) := by
  have hd : ∀ᶠ x in nhdsWithin (1 : ℝ) {1}ᶜ, D1 n p ν x = deriv (R n p ν) x :=
    eventually_near_one.mono fun x ⟨hx, hx1⟩ ↦ (hasDerivAt_R n p ν hx hx1).deriv.symm
  have h := (rpow_tendsto (n - 1)).mul ((((tendsto_const_nhds (x := n * (p ^ ν / ν.factorial) +
    p ^ (ν + 1) / (ν + 1).factorial)).add ((G_tendsto p ν).const_mul (n + p))).sub
    ((G_tendsto p (ν + 1)).const_mul (ν : ℝ))))
  refine (h.congr' hd).mono_right (le_of_eq (congrArg nhds ?_))
  · simp only [mul_zero, add_zero, sub_zero, one_mul]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- **Problem III, Example I, pp. 33–35**: `∂/∂x ((x^(n + p) − xⁿ)/lx)`, at `x = 1`, is
`np + pp/2`. -/
@[euler "E630, 33"]
theorem problem_three_one (n p : ℝ) :
    Filter.Tendsto (deriv fun x ↦ (x ^ (n + p) - x ^ n) / log x) (nhdsWithin 1 {1}ᶜ)
      (nhds (n * p + p ^ 2 / 2)) := by
  have e : (fun x ↦ (x ^ (n + p) - x ^ n) / log x) = R n p 1 := by
    funext x; simp [R]; ring
  rw [e]
  refine (problem_three_five n p 1).mono_right (le_of_eq (congrArg nhds ?_))
  norm_num
  ring

/-- **Problem III, Example VI, p. 37**: `∂²R/∂x²`, at `x = 1`, is
`n(n − 1)p^ν/ν! + (2n − 1)p^(ν + 1)/(ν + 1)! + 2p^(ν + 2)/(ν + 2)!`; the print lacks the
factor `2` of the last term. -/
@[euler "E630, 37"]
theorem problem_three_six (n p : ℝ) (ν : ℕ) :
    Filter.Tendsto (deriv (deriv (R n p ν))) (nhdsWithin 1 {1}ᶜ)
      (nhds (n * (n - 1) * p ^ ν / ν.factorial + (2 * n - 1) * p ^ (ν + 1) / (ν + 1).factorial +
        2 * p ^ (ν + 2) / (ν + 2).factorial)) := by
  have hd : ∀ᶠ x in nhdsWithin (1 : ℝ) {1}ᶜ, D2 n p ν x = deriv (deriv (R n p ν)) x := by
    refine eventually_near_one.mono fun x ⟨hx, hx1⟩ ↦ ?_
    have he : deriv (R n p ν) =ᶠ[nhds x] D1 n p ν :=
      Filter.eventually_of_mem (near_one hx hx1) fun y ⟨hy, hy1⟩ ↦
        (hasDerivAt_R n p ν hy hy1).deriv
    rw [he.deriv_eq, (hasDerivAt_D1 n p ν hx hx1).deriv]
  have g0 := G_tendsto p ν
  have g1 := G_tendsto p (ν + 1)
  have g2 := G_tendsto p (ν + 2)
  have h := (rpow_tendsto (n - 2)).mul
    ((((((tendsto_const_nhds (x := n * (p ^ ν / ν.factorial) + p ^ (ν + 1) / (ν + 1).factorial)).add
      (g0.const_mul (n + p))).sub (g1.const_mul (ν : ℝ))).const_mul (n - 1)).add
      ((((tendsto_const_nhds (x := p ^ (ν + 1) / (ν + 1).factorial)).add (g0.const_mul p)).sub
        (g1.const_mul (ν : ℝ))).const_mul (n + p))).sub
      ((((tendsto_const_nhds (x := p ^ (ν + 2) / (ν + 2).factorial)).add (g1.const_mul p)).sub
        (g2.const_mul ((ν + 1 : ℕ) : ℝ))).const_mul (ν : ℝ)))
  refine (h.congr' (hd.mono fun x hx ↦ ?_)).mono_right (le_of_eq (congrArg nhds ?_))
  · rw [← hx, D2]
  · simp only [mul_zero, add_zero, sub_zero, one_mul]
    rw [Nat.factorial_succ (ν + 1), Nat.factorial_succ ν]
    push_cast
    field_simp
    ring

/-! ### Problem I, Corollarium and Scholion: every `μ` and `ν` -/

/-- The operator `Q ↦ aQ + Q'`: `d/dx (xᵃ Q(lx)) = xᵃ⁻¹ (aQ + Q')(lx)`. -/
noncomputable def stepOp (a : ℝ) : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ :=
  a • LinearMap.id + Polynomial.derivative

/-- The operator taking `Q` to the polynomial of the `μ`-th derivative of `xᵃ Q(lx)`. -/
noncomputable def chainOp : ℕ → ℝ → Polynomial ℝ →ₗ[ℝ] Polynomial ℝ
  | 0, _ => LinearMap.id
  | μ + 1, a => (chainOp μ (a - 1)).comp (stepOp a)

theorem hasDerivAt_rpow_mul_eval (a : ℝ) (Q : Polynomial ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ x ^ a * Q.eval (log x))
      (x ^ (a - 1) * (stepOp a Q).eval (log x)) x := by
  refine ((hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).mul
    ((Q.hasDerivAt (log x)).comp x (hasDerivAt_log hx.ne'))).congr_deriv ?_
  simp only [stepOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul, Function.comp_apply]
  rw [rpow_sub_one hx.ne']
  field_simp

theorem iteratedDeriv_rpow_mul_eval (μ : ℕ) : ∀ (a : ℝ) (Q : Polynomial ℝ),
    iteratedDeriv μ (fun x ↦ x ^ a * Q.eval (log x)) 1 = (chainOp μ a Q).eval 0 := by
  induction μ with
  | zero => intro a Q; simp [chainOp]
  | succ μ ih =>
    intro a Q
    have h : deriv (fun x ↦ x ^ a * Q.eval (log x)) =ᶠ[nhds 1]
        fun x ↦ x ^ (a - 1) * (stepOp a Q).eval (log x) :=
      (eventually_gt_nhds one_pos).mono fun x hx ↦ (hasDerivAt_rpow_mul_eval a Q hx).deriv
    rw [iteratedDeriv_succ', h.iteratedDeriv_eq μ, ih]
    rfl

theorem iterate_derivative_X_mul (q : Polynomial ℝ) (ν : ℕ) :
    Polynomial.derivative^[ν + 1] (Polynomial.X * q) =
      Polynomial.C ((ν : ℝ) + 1) * Polynomial.derivative^[ν] q +
        Polynomial.X * Polynomial.derivative^[ν + 1] q := by
  induction ν generalizing q with
  | zero => simp [Polynomial.derivative_mul]
  | succ ν ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_mul, Polynomial.derivative_X,
      one_mul, iterate_map_add, ih, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Polynomial.C_add,
      Polynomial.C_1]
    ring

theorem iterate_derivative_comp_X_add_C (p : Polynomial ℝ) (c : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (p.comp (Polynomial.X + Polynomial.C c)) =
      (Polynomial.derivative^[k] p).comp (Polynomial.X + Polynomial.C c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_comp,
      Function.iterate_succ_apply']
    simp

theorem chainOp_X_pow (μ : ℕ) : ∀ (s : ℝ) (ν : ℕ),
    (chainOp μ s (Polynomial.X ^ ν)).eval 0 =
      (Polynomial.derivative^[ν] (descPochhammer ℝ μ)).eval s := by
  induction μ with
  | zero =>
    intro s ν
    rcases ν with _ | ν
    · simp [chainOp]
    · simp [chainOp, Function.iterate_succ_apply]
  | succ μ ih =>
    intro s ν
    have e : chainOp (μ + 1) s (Polynomial.X ^ ν) =
        chainOp μ (s - 1) (s • Polynomial.X ^ ν + Polynomial.derivative (Polynomial.X ^ ν)) :=
      rfl
    rw [e, Polynomial.derivative_X_pow, ← Polynomial.smul_eq_C_mul, map_add, map_smul, map_smul,
      Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_smul, ih, ih,
      descPochhammer_succ_left]
    rcases ν with _ | ν
    · simp [Polynomial.eval_comp]
    · have hX : (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X + Polynomial.C (-1) := by
        simp [sub_eq_add_neg]
      rw [iterate_derivative_X_mul, hX,
        iterate_derivative_comp_X_add_C, iterate_derivative_comp_X_add_C]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_comp, smul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring_nf

theorem iteratedDeriv_eval (P : Polynomial ℝ) (ν : ℕ) :
    iteratedDeriv ν (fun p ↦ P.eval p) = fun p ↦ (Polynomial.derivative^[ν] P).eval p := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext p
    exact Polynomial.deriv _

/-- At `x = 1`, the `μ`-th derivative of `xˢ (lx)^ν` is the `ν`-th derivative of the falling
factorial `s(s − 1)⋯(s − μ + 1)`, as polynomials. -/
theorem iteratedDeriv_rpow_log (s : ℝ) (μ ν : ℕ) :
    iteratedDeriv μ (fun x ↦ x ^ s * log x ^ ν) 1 =
      (Polynomial.derivative^[ν] (descPochhammer ℝ μ)).eval s := by
  have h1 := iteratedDeriv_rpow_mul_eval μ s (Polynomial.X ^ ν)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h1
  rw [h1, chainOp_X_pow]

/-- **Problem I, Corollarium, p. 25**: for all `μ` and `ν`, at `x = 1`,
`∂^μ (x^(n + p) (lx)^ν)/∂x^μ = ∂^ν M/∂p^ν` with `M = (n + p)(n + p − 1)⋯(n + p − μ + 1)`. -/
@[euler "E630, 25"]
theorem corollarium (n p : ℝ) (μ ν : ℕ) :
    iteratedDeriv μ (fun x ↦ x ^ (n + p) * log x ^ ν) 1 =
      iteratedDeriv ν (fun p ↦ ∏ j ∈ Finset.range μ, (n + p - j)) p := by
  have h2 : (fun p ↦ ∏ j ∈ Finset.range μ, (n + p - j)) =
      fun p ↦ ((descPochhammer ℝ μ).comp (Polynomial.X + Polynomial.C n)).eval p := by
    ext p
    simp [Polynomial.eval_comp, descPochhammer_eval_eq_prod_range, add_comm]
  rw [iteratedDeriv_rpow_log, h2, iteratedDeriv_eval, iterate_derivative_comp_X_add_C]
  simp [Polynomial.eval_comp, add_comm]

/-- The Scholion through Leibniz's rule: the `μ`-th derivative of `xᵖ X (lx)^ν` at `x = 1`. -/
theorem scholion_sum (p : ℝ) (μ ν : ℕ) {X : ℝ → ℝ} (hX : ContDiffAt ℝ μ X 1) :
    iteratedDeriv μ (fun x ↦ x ^ p * X x * log x ^ ν) 1 =
      ∑ i ∈ Finset.range (μ + 1), (μ.choose i : ℝ) *
        (Polynomial.derivative^[ν] (descPochhammer ℝ i)).eval p * iteratedDeriv (μ - i) X 1 := by
  have e : (fun x ↦ x ^ p * X x * log x ^ ν) = (fun x ↦ x ^ p * log x ^ ν) * X := by
    ext x
    simp only [Pi.mul_apply]
    ring
  have hf : ContDiffAt ℝ μ (fun x ↦ x ^ p * log x ^ ν) 1 :=
    (contDiffAt_id.rpow_const_of_ne one_ne_zero).mul ((contDiffAt_log.2 one_ne_zero).pow ν)
  rw [e, iteratedDeriv_mul hf hX]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_rpow_log]

/-- **Problem I, Scholion, pp. 25–27**: for `V = xᵖX`, with `A⁽ᵏ⁾` the `k`-th derivative of `X`
at `x = 1`, `∂^μ (xᵖ X (lx)^ν)/∂x^μ = ∂^ν M/∂p^ν` at `x = 1`, where
`M = Σ C(μ, i) p(p − 1)⋯(p − i + 1) A⁽ᵏ⁾` with `k = μ − i`
(`pA + A'`, `p(p − 1)A + 2pA' + A''`, …). -/
@[euler "E630, 25–27"]
theorem scholion (p : ℝ) (μ ν : ℕ) {X : ℝ → ℝ} (hX : ContDiffAt ℝ μ X 1) :
    iteratedDeriv μ (fun x ↦ x ^ p * X x * log x ^ ν) 1 =
      iteratedDeriv ν (fun p : ℝ ↦ ∑ i ∈ Finset.range (μ + 1),
        (μ.choose i : ℝ) * (∏ j ∈ Finset.range i, (p - j)) * iteratedDeriv (μ - i) X 1) p := by
  have h : (fun p : ℝ ↦ ∑ i ∈ Finset.range (μ + 1),
      (μ.choose i : ℝ) * (∏ j ∈ Finset.range i, (p - j)) * iteratedDeriv (μ - i) X 1) =
      fun p ↦ (∑ i ∈ Finset.range (μ + 1), Polynomial.C ((μ.choose i : ℝ) *
        iteratedDeriv (μ - i) X 1) * descPochhammer ℝ i).eval p := by
    ext p
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_prod_range]
    ring
  rw [scholion_sum p μ ν hX, h, iteratedDeriv_eval, Polynomial.iterate_derivative_sum]
  dsimp only
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- **Problem I, Scholion, p. 26**: the `μ`-th derivative of `xᵖ X (lx)^ν` vanishes at `x = 1`
when `ν > μ` (Euler says so for `μ = 1, 2, 3`). -/
@[euler "E630, 26"]
theorem scholion_vanish (p : ℝ) {μ ν : ℕ} (h : μ < ν) {X : ℝ → ℝ} (hX : ContDiffAt ℝ μ X 1) :
    iteratedDeriv μ (fun x ↦ x ^ p * X x * log x ^ ν) 1 = 0 := by
  rw [scholion_sum p μ ν hX]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Polynomial.iterate_derivative_eq_zero (by
    rw [descPochhammer_natDegree]
    have := Finset.mem_range.1 hi
    omega)]
  simp

/-- **Problem I, Scholion, pp. 26–27**: the values Euler lists at `x = 1`, with `A = X(1)`,
`A' = X'(1)`, `A'' = X''(1)`: `d(xᵖX lx)/dx = A`; `dd(xᵖX lx)/dx² = (2p − 1)A + 2A'` and
`dd(xᵖX (lx)²)/dx² = 2A`; `d³(xᵖX lx)/dx³ = (3pp − 6p + 2)A + 3(2p − 1)A' + 3A''`,
`d³(xᵖX (lx)²)/dx³ = (6p − 6)A + 6A'` and `d³(xᵖX (lx)³)/dx³ = 6A`. -/
@[euler "E630, 26–27"]
theorem scholion_values (p : ℝ) {X : ℝ → ℝ} (hX : ContDiffAt ℝ 3 X 1) :
    deriv (fun x ↦ x ^ p * X x * log x) 1 = X 1 ∧
    iteratedDeriv 2 (fun x ↦ x ^ p * X x * log x) 1 = (2 * p - 1) * X 1 + 2 * deriv X 1 ∧
    iteratedDeriv 2 (fun x ↦ x ^ p * X x * log x ^ 2) 1 = 2 * X 1 ∧
    iteratedDeriv 3 (fun x ↦ x ^ p * X x * log x) 1 =
      (3 * p ^ 2 - 6 * p + 2) * X 1 + 3 * (2 * p - 1) * deriv X 1 + 3 * iteratedDeriv 2 X 1 ∧
    iteratedDeriv 3 (fun x ↦ x ^ p * X x * log x ^ 2) 1 = (6 * p - 6) * X 1 + 6 * deriv X 1 ∧
    iteratedDeriv 3 (fun x ↦ x ^ p * X x * log x ^ 3) 1 = 6 * X 1 := by
  have h1 := scholion_sum p 1 1 (hX.of_le (by norm_num))
  have h2 := scholion_sum p 2 1 (hX.of_le (by norm_num))
  have h3 := scholion_sum p 2 2 (hX.of_le (by norm_num))
  have h4 := scholion_sum p 3 1 hX
  have h5 := scholion_sum p 3 2 hX
  have h6 := scholion_sum p 3 3 hX
  simp only [pow_one] at h1 h2 h4
  simp [Finset.sum_range_succ, descPochhammer_succ_right, Polynomial.derivative_mul]
    at h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h1
  · rw [h2]; ring
  · rw [h3]; ring
  · rw [h4]; ring
  · rw [h5]; ring
  · rw [h6]; ring

end Euler.E630
