/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
import Euler.Analysis.E041

@[expose] public section

/-!
# Euler, E63: proof of the sum of the series `1 + 1/4 + 1/9 + ⋯` (pp. 115–127)

Leonhard Euler, « Démonstration de la somme de cette suite 1 + 1/4 + 1/9 + 1/16 + 1/25 + 1/36 +
etc. », Journal littéraire d'Allemagne, de Suisse et du Nord 2 (1743), pp. 115–127. The
transcription follows Stäckel's reprint (Bibliotheca Mathematica, 3rd ser., 8, 1907), which marks
the pages of the 1743 printing; those are the page numbers here.

**What the pages state.** With `s` the arc of sine `x` in the circle of radius `1`,
`ds = dx/√(1−xx)`, and `s = π/2` at `x = 1` (p. 117). First method: `∫ s ds = ss/2`, which is
`ππ/8` at `x = 1` (p. 118); `s` is the series `x + x³/(2·3) + 1·3 x⁵/(2·4·5) + ⋯` (p. 118);
the reduction `∫ x^(n+2) dx/√(1−xx) = (n+1)/(n+2) ∫ xⁿ dx/√(1−xx) − x^(n+1)√(1−xx)/(n+2)`
(p. 119), whence at `x = 1` the table `∫ x dx/√(1−xx) = 1`, `∫ x³ … = 2/3`, `∫ x⁵ … = 2·4/(3·5)`,
… (p. 120); multiplying each integral by its coefficient gives
`ππ/8 = 1 + 1/9 + 1/25 + 1/49 + ⋯` (p. 120), and removing the quarter of `1 + 1/4 + 1/9 + ⋯`
gives `ππ/6 = 1 + 1/4 + 1/9 + ⋯` (p. 121). Second method: `y = ss/2` satisfies
`dy √(1−xx) = dx ∫ dx/√(1−xx)` and, differentiated, `ddy (1−xx) − x dx dy = dx²` (pp. 122–123);
its series `y = α xx + β x⁴ + γ x⁶ + ⋯` has `α = 1/2`, `β = 2·2α/(3·4)`, `γ = 4·4β/(5·6)`, …
(p. 124); multiplied by `ds` and integrated, at `x = 1`, with the even table
`∫ xx dx/√(1−xx) = (1/2)(π/2)`, `∫ x⁴ … = (1·3)/(2·4)(π/2)`, … (p. 125), it gives
`π³/48 = (1/(2·2) + 1/(4·4) + 1/(6·6) + ⋯) π/2` and again `ππ/6 = 1 + 1/4 + 1/9 + ⋯` (p. 125).
Page 126: the table of `1 + 1/2^(2r) + 1/3^(2r) + ⋯ = 2^(2r−1)/(1·2⋯(2r+1)) · c_r · π^(2r)` for
`2r = 2, …, 26`, with `c_r = 1/2, 1/6, 1/6, 3/10, 5/6, 691/210, 35/2, …, 76977927/2`.

**What this file proves.** Euler's integrals `∫₀¹ xⁿ dx/√(1−xx)` are taken in his own variable,
the arc: with `x = sin s` they are `I n = ∫₀^{π/2} sin s ^ n ds`. The general reduction (for every
upper bound), its value at `x = 1`, both tables (`I_odd`, `I_even`), and the two identities on
which the methods rest — the coefficient of `x^(2k+1)` in `s` times `I (2k+1)` is `1/(2k+1)²`
(p. 120), the coefficient of `x^(2k+2)` in `ss/2` times `I (2k+2)` is `(π/2)/(2k+2)²` (p. 124) —
are proved. So are the values of the left sides (`∫₀^{π/2} s ds = π²/8`, `∫₀^{π/2} s²/2 ds =
π³/48`), the derivative of `ss/2` and the second-order equation it satisfies on `(−1, 1)`, the
recursion of `α, β, γ, …` read off that equation, Euler's two deductions of `π²/6` (from the odd
squares, p. 121, and from `π³/48`, p. 125) as implications, and the odd-squares sum `π²/8`. The
table of p. 126 is proved for every row, `2r = 2` to `26`: rows 2–12 from the Bernoulli numbers
of E41, rows 14–26 from `B₁₄, …, B₂₆` computed here from their recursion; `c_r` is
`(2r+1)|B_{2r}|` and Mathlib's `hasSum_zeta_nat` gives the sums.

**Where they differ.** The step common to both methods — expanding `arcsin x` (resp.
`arcsin² x / 2`) in a power series and integrating it term by term up to `x = 1` — is not
formalised: Mathlib has neither series. Each term is computed exactly as Euler does, but the
sums `π²/8` and `π²/6` are taken from Mathlib (`hasSum_zeta_two`), not from the term-by-term
integration. The transcription's misprints are corrected here: `ddx` for `ddy` in the
differentiated equation (p. 122), `3·5·8` for `3·5·6` in the series of `s³/6` (p. 124), the
factor `3/3` for `3/4` in the reduction of `∫ x⁴` (p. 125), and `π³/6` for `ππ/6` in the final
sum (p. 125); the word « dont » for « donc » (p. 120) does not touch a formula. Every closed
value Euler gives is right.
-/

namespace Euler.E063

open Real Filter Topology Finset
open scoped Nat

/-- Shift a sum to start at `n = 1` when its term at `n = 0` vanishes. -/
theorem hasSum_succ {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (h0 : f 0 = 0) :
    HasSum (fun n ↦ f (n + 1)) a :=
  E041.hasSum_succ hf h0

/-! ### Page 117–120: the first method -/

/-- **p. 117**: at `x = 1` the arc `s = ∫ dx/√(1−xx)` is the quadrant, `π/2`. -/
@[euler "E63, 117"]
theorem arcsin_one_eq : arcsin 1 = π / 2 :=
  Real.arcsin_one

/-- **p. 118**: `∫ s ds = ss/2`, which at `x = 1` (`s = π/2`) is `ππ/8`. -/
@[euler "E63, 118"]
theorem integral_arc : ∫ s in (0 : ℝ)..π / 2, s = π ^ 2 / 8 := by
  rw [integral_id]
  ring

/-- Euler's integral `∫₀¹ xⁿ dx/√(1−xx)`, written in the arc `s` (`x = sin s`,
`ds = dx/√(1−xx)`): `∫₀^{π/2} sin s ^ n ds`. -/
noncomputable def I (n : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..π / 2, sin s ^ n

/-- **p. 119**: the general reduction, for an arc `b` of sine `x`:
`∫ x^(n+2) dx/√(1−xx) = (n+1)/(n+2) ∫ xⁿ dx/√(1−xx) − x^(n+1) √(1−xx)/(n+2)`. -/
@[euler "E63, 119"]
theorem integral_sin_pow_reduction (n : ℕ) (b : ℝ) :
    ∫ s in (0 : ℝ)..b, sin s ^ (n + 2) =
      (n + 1) / (n + 2) * (∫ s in (0 : ℝ)..b, sin s ^ n) - sin b ^ (n + 1) * cos b / (n + 2) := by
  rw [integral_sin_pow, sin_zero, zero_pow (by omega : n + 1 ≠ 0), zero_mul, zero_sub]
  ring

/-- **p. 119**: at `x = 1` the algebraic part vanishes:
`∫ x^(n+2) dx/√(1−xx) = (n+1)/(n+2) ∫ xⁿ dx/√(1−xx)`. -/
@[euler "E63, 119"]
theorem I_add_two (n : ℕ) : I (n + 2) = (n + 1) / (n + 2) * I n := by
  unfold I
  rw [integral_sin_pow_reduction, cos_pi_div_two, mul_zero, zero_div, sub_zero]

/-- **p. 120**: `∫ x dx/√(1−xx) = 1 − √(1−xx) = 1` at `x = 1`. -/
@[euler "E63, 120"]
theorem I_one : I 1 = 1 := by
  unfold I
  simp only [pow_one]
  rw [integral_sin, cos_zero, cos_pi_div_two, sub_zero]

/-- **p. 120**: the table `∫ x^(2k+1) dx/√(1−xx) = 2·4⋯(2k) / (3·5⋯(2k+1))` at `x = 1`. -/
@[euler "E63, 120"]
theorem I_odd (k : ℕ) : I (2 * k + 1) = ∏ i ∈ range k, (2 * (i : ℝ) + 2) / (2 * i + 3) := by
  induction k with
  | zero => simp [I_one]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, I_add_two, ih, prod_range_succ]
    push_cast
    ring

/-- The coefficient of `x^(2k+1)` in the series of `s` (p. 118):
`1·3⋯(2k−1) / (2·4⋯(2k) · (2k+1))`. -/
noncomputable def arcCoeff (k : ℕ) : ℝ :=
  (∏ i ∈ range k, (2 * (i : ℝ) + 1) / (2 * i + 2)) / (2 * k + 1)

theorem prod_mul_prod_odd (k : ℕ) :
    (∏ i ∈ range k, (2 * (i : ℝ) + 1) / (2 * i + 2)) *
      ∏ i ∈ range k, (2 * (i : ℝ) + 2) / (2 * i + 3) = 1 / (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, mul_mul_mul_comm, ih]
    push_cast
    field_simp
    ring

/-- **p. 120**: each integral times its coefficient: the coefficient of `x^(2k+1)` in `s` times
`∫ x^(2k+1) dx/√(1−xx)` is `1/(2k+1)²`. -/
@[euler "E63, 120"]
theorem arcCoeff_mul_I (k : ℕ) : arcCoeff k * I (2 * k + 1) = 1 / (2 * k + 1) ^ 2 := by
  rw [arcCoeff, I_odd, div_mul_eq_mul_div, prod_mul_prod_odd, div_div, ← sq]

/-- **p. 120**: `ππ/8 = 1 + 1/9 + 1/25 + 1/49 + ⋯`, the squares of the odd numbers. -/
@[euler "E63, 120"]
theorem sum_inv_odd_sq : HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  have he : HasSum (fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
    convert hasSum_zeta_two.mul_left (1 / 4) using 1
    · funext k
      push_cast
      ring
    · ring
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by
    have : 2 * a + 1 = 2 * b + 1 := hab
    omega
  have ho := hasSum_zeta_two.summable.comp_injective hinj
  have h := HasSum.even_add_odd (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) he ho.hasSum
  have hu := h.unique hasSum_zeta_two
  convert ho.hasSum using 1
  · funext k
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  · linarith

/-- **p. 120**: the first method, term by term: the integrals of the series of `s ds`, each times
its coefficient, add up to `∫₀^{π/2} s ds = ππ/8`. -/
@[euler "E63, 120"]
theorem hasSum_first_method :
    HasSum (fun k : ℕ ↦ arcCoeff k * I (2 * k + 1)) (∫ s in (0 : ℝ)..π / 2, s) := by
  rw [integral_arc]
  convert sum_inv_odd_sq using 1
  funext k
  exact arcCoeff_mul_I k

/-- **p. 121**: removing its quarter from `1 + 1/4 + 1/9 + ⋯` leaves the odd squares, which are
therefore three quarters of it: if the odd squares sum to `a`, all the squares sum to `4a/3`. -/
@[euler "E63, 121"]
theorem sum_inv_sq_of_odd {a : ℝ} (h : HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) a) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (4 / 3 * a) := by
  have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  have he : HasSum (fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℝ) ^ 2) (1 / 4 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) := by
    convert hs.hasSum.mul_left (1 / 4) using 1
    funext k
    push_cast
    ring
  have ho : HasSum (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) a := by
    convert h using 1
    funext k
    norm_num
  have hu := (HasSum.even_add_odd (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) he ho).unique hs.hasSum
  have hall : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (4 / 3 * a) := by
    convert hs.hasSum using 1
    linarith
  exact hasSum_succ hall (by simp)

/-- **p. 121**: `ππ/6 = 1 + 1/4 + 1/9 + 1/16 + ⋯`. -/
@[euler "E63, 121"]
theorem sum_inv_sq : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
  convert sum_inv_sq_of_odd sum_inv_odd_sq using 1
  ring

/-! ### Pages 122–125: the second method -/

/-- **p. 122**: `y = ss/2`, with `s = arcsin x`, has `dy = dx/√(1−xx) ∫ dx/√(1−xx)`. -/
@[euler "E63, 122"]
theorem hasDerivAt_half_arcsin_sq {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    HasDerivAt (fun x ↦ arcsin x ^ 2 / 2) (arcsin x / √(1 - x ^ 2)) x := by
  have ha := hasDerivAt_arcsin hx₁.ne' hx₂.ne
  have e : (fun y ↦ arcsin y ^ 2 / 2) = fun y ↦ arcsin y * arcsin y / 2 := by
    funext y
    ring
  rw [e]
  convert (ha.fun_mul ha).div_const 2 using 1
  ring

/-- **p. 122**: `dy √(1−xx) = dx ∫ dx/√(1−xx)`. -/
@[euler "E63, 122"]
theorem deriv_mul_sqrt {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    deriv (fun x ↦ arcsin x ^ 2 / 2) x * √(1 - x ^ 2) = arcsin x := by
  have hq : 0 < 1 - x ^ 2 := by nlinarith
  rw [(hasDerivAt_half_arcsin_sq hx₁ hx₂).deriv]
  exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hq)

/-- **pp. 122–123** (`ddx` printed for `ddy` on p. 122): differentiating again,
`ddy (1−xx) − x dx dy = dx²`, i.e. `(1 − x²) y'' − x y' = 1` with `y' = arcsin x/√(1−x²)`. -/
@[euler "E63, 122–123"]
theorem second_order {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    (1 - x ^ 2) * deriv (fun x ↦ arcsin x / √(1 - x ^ 2)) x - x * (arcsin x / √(1 - x ^ 2)) =
      1 := by
  have hq : 0 < 1 - x ^ 2 := by nlinarith
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
    convert (hasDerivAt_pow 2 x).const_sub 1 using 1
    norm_num
  have hs := h1.sqrt hq.ne'
  have hd := (hasDerivAt_arcsin hx₁.ne' hx₂.ne).fun_div hs (Real.sqrt_ne_zero'.mpr hq)
  rw [hd.deriv]
  have hq2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hq.le
  have hq0 : √(1 - x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hq
  set q := √(1 - x ^ 2)
  rw [← hq2]
  field_simp
  ring

/-- The coefficient of `x^(2k+2)` in the series of `y = ss/2` (p. 124):
`α = 1/2`, `β = 2/3 · 1/4`, `γ = 2·4/(3·5) · 1/6`, … -/
noncomputable def yCoeff (k : ℕ) : ℝ :=
  (∏ i ∈ range k, (2 * (i : ℝ) + 2) / (2 * i + 3)) / (2 * k + 2)

/-- **p. 124**: `α = 1/2`. -/
@[euler "E63, 124"]
theorem yCoeff_zero : yCoeff 0 = 1 / 2 := by
  norm_num [yCoeff]

/-- **pp. 123–124**: the coefficients satisfy the equation `ddy (1−xx) − x dx dy = dx²` term by
term: the coefficient of `x^(2k+2)` in it is
`(2k+3)(2k+4) a_{k+1} − (2k+2)(2k+1) a_k − (2k+2) a_k = 0`, i.e. `β = 2·2α/(3·4)`,
`γ = 4·4β/(5·6)`, … -/
@[euler "E63, 123–124"]
theorem yCoeff_succ (k : ℕ) :
    (2 * k + 3) * (2 * k + 4) * yCoeff (k + 1) - (2 * k + 2) * (2 * k + 1) * yCoeff k -
      (2 * k + 2) * yCoeff k = 0 := by
  unfold yCoeff
  rw [prod_range_succ]
  push_cast
  field_simp
  ring

theorem prod_mul_prod_even (k : ℕ) :
    (∏ i ∈ range k, (2 * (i : ℝ) + 2) / (2 * i + 3)) *
      ∏ i ∈ range (k + 1), (2 * (i : ℝ) + 1) / (2 * i + 2) = 1 / (2 * k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [prod_range_succ (fun i : ℕ ↦ (2 * (i : ℝ) + 2) / (2 * i + 3)) k,
      prod_range_succ (fun i : ℕ ↦ (2 * (i : ℝ) + 1) / (2 * i + 2)) (k + 1), mul_mul_mul_comm, ih]
    push_cast
    field_simp
    ring

/-- **p. 125**: `∫ dx/√(1−xx) = π/2` at `x = 1`. -/
@[euler "E63, 125"]
theorem I_zero : I 0 = π / 2 := by
  unfold I
  simp

/-- **p. 125**: the table `∫ x^(2k) dx/√(1−xx) = 1·3⋯(2k−1) / (2·4⋯(2k)) · π/2` at `x = 1`
(`3/3` printed for `3/4` in the row of `x⁴`). -/
@[euler "E63, 125"]
theorem I_even (k : ℕ) :
    I (2 * k) = π / 2 * ∏ i ∈ range k, (2 * (i : ℝ) + 1) / (2 * i + 2) := by
  induction k with
  | zero => simp [I_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, I_add_two, ih, prod_range_succ]
    push_cast
    ring

/-- **p. 124** (`3·5·8` printed for `3·5·6`): the coefficient of `x^(2k+2)` in `y` times
`∫ x^(2k+2) dx/√(1−xx)` is `1/(2k+2)² · π/2`. -/
@[euler "E63, 124–125"]
theorem yCoeff_mul_I (k : ℕ) : yCoeff k * I (2 * k + 2) = 1 / (2 * k + 2) ^ 2 * (π / 2) := by
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, I_even, yCoeff]
  have h := prod_mul_prod_even k
  calc (∏ i ∈ range k, (2 * (i : ℝ) + 2) / (2 * i + 3)) / (2 * k + 2) *
        (π / 2 * ∏ i ∈ range (k + 1), (2 * (i : ℝ) + 1) / (2 * i + 2))
      = π / 2 * ((∏ i ∈ range k, (2 * (i : ℝ) + 2) / (2 * i + 3)) *
          ∏ i ∈ range (k + 1), (2 * (i : ℝ) + 1) / (2 * i + 2)) / (2 * k + 2) := by ring
    _ = 1 / (2 * k + 2) ^ 2 * (π / 2) := by
      rw [h]
      field_simp

/-- **p. 125**: `∫ ss ds/2 = s³/6`, which at `x = 1` is `π³/48`. -/
@[euler "E63, 125"]
theorem integral_half_arc_sq : ∫ s in (0 : ℝ)..π / 2, s ^ 2 / 2 = π ^ 3 / 48 := by
  rw [intervalIntegral.integral_div, integral_pow]
  push_cast
  ring

/-- **p. 125**: the second method, term by term: the integrals of the series of `ss ds/2`,
each times its coefficient, add up to `∫₀^{π/2} ss/2 ds = π³/48`:
`π³/48 = (1/(2·2) + 1/(4·4) + 1/(6·6) + ⋯) π/2`. -/
@[euler "E63, 125"]
theorem hasSum_second_method :
    HasSum (fun k : ℕ ↦ yCoeff k * I (2 * k + 2)) (∫ s in (0 : ℝ)..π / 2, s ^ 2 / 2) := by
  rw [integral_half_arc_sq]
  convert sum_inv_sq.mul_left (π / 8) using 1
  · funext k
    rw [yCoeff_mul_I]
    push_cast
    field_simp
    ring
  · ring

/-- **p. 125** (`π³/6` printed for `ππ/6`): dividing by `π/2` and multiplying by `4`,
`π³/48 = ∑ (π/2)/(2k+2)²` gives `ππ/6 = 1 + 1/4 + 1/9 + ⋯`. -/
@[euler "E63, 125"]
theorem sum_inv_sq_of_cube
    (h : HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 2) ^ 2 * (π / 2)) (π ^ 3 / 48)) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
  convert h.mul_left (8 / π) using 1
  · funext k
    push_cast
    field_simp
    ring
  · field_simp
    ring

/-! ### Page 126: the table of the even powers -/

theorem choose_eq {n k c : ℕ} (h : k ≤ n ∧ n ! / (k ! * (n - k)!) = c) : n.choose k = c := by
  rw [Nat.choose_eq_factorial_div_factorial h.1, h.2]

/-! #### The Bernoulli numbers `B₁₃, …, B₂₆` -/

theorem bernoulli'_thirteen : bernoulli' 13 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨6, by norm_num⟩ (by norm_num)

theorem bernoulli'_fourteen : bernoulli' 14 = 7 / 6 := by
  have c2 : Nat.choose 14 2 = 91 := choose_eq (by norm_num)
  have c4 : Nat.choose 14 4 = 1001 := choose_eq (by norm_num)
  have c6 : Nat.choose 14 6 = 3003 := choose_eq (by norm_num)
  have c8 : Nat.choose 14 8 = 3003 := choose_eq (by norm_num)
  have c10 : Nat.choose 14 10 = 1001 := choose_eq (by norm_num)
  have c12 : Nat.choose 14 12 = 91 := choose_eq (by norm_num)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, c10, c12, E041.bernoulli'_five',
    E041.bernoulli'_six, E041.bernoulli'_seven, E041.bernoulli'_eight, E041.bernoulli'_nine,
    E041.bernoulli'_ten, E041.bernoulli'_eleven, E041.bernoulli'_twelve, bernoulli'_thirteen]

theorem bernoulli'_fifteen : bernoulli' 15 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨7, by norm_num⟩ (by norm_num)

theorem bernoulli'_sixteen : bernoulli' 16 = -3617 / 510 := by
  have c2 : Nat.choose 16 2 = 120 := choose_eq (by norm_num)
  have c4 : Nat.choose 16 4 = 1820 := choose_eq (by norm_num)
  have c6 : Nat.choose 16 6 = 8008 := choose_eq (by norm_num)
  have c8 : Nat.choose 16 8 = 12870 := choose_eq (by norm_num)
  have c10 : Nat.choose 16 10 = 8008 := choose_eq (by norm_num)
  have c12 : Nat.choose 16 12 = 1820 := choose_eq (by norm_num)
  have c14 : Nat.choose 16 14 = 120 := choose_eq (by norm_num)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, c10, c12, c14, E041.bernoulli'_five',
    E041.bernoulli'_six, E041.bernoulli'_seven, E041.bernoulli'_eight, E041.bernoulli'_nine,
    E041.bernoulli'_ten, E041.bernoulli'_eleven, E041.bernoulli'_twelve, bernoulli'_thirteen,
    bernoulli'_fourteen, bernoulli'_fifteen]

theorem bernoulli'_seventeen : bernoulli' 17 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨8, by norm_num⟩ (by norm_num)

theorem bernoulli'_eighteen : bernoulli' 18 = 43867 / 798 := by
  have c2 : Nat.choose 18 2 = 153 := choose_eq (by norm_num)
  have c4 : Nat.choose 18 4 = 3060 := choose_eq (by norm_num)
  have c6 : Nat.choose 18 6 = 18564 := choose_eq (by norm_num)
  have c8 : Nat.choose 18 8 = 43758 := choose_eq (by norm_num)
  have c10 : Nat.choose 18 10 = 43758 := choose_eq (by norm_num)
  have c12 : Nat.choose 18 12 = 18564 := choose_eq (by norm_num)
  have c14 : Nat.choose 18 14 = 3060 := choose_eq (by norm_num)
  have c16 : Nat.choose 18 16 = 153 := choose_eq (by norm_num)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, c10, c12, c14, c16, E041.bernoulli'_five',
    E041.bernoulli'_six, E041.bernoulli'_seven, E041.bernoulli'_eight, E041.bernoulli'_nine,
    E041.bernoulli'_ten, E041.bernoulli'_eleven, E041.bernoulli'_twelve, bernoulli'_thirteen,
    bernoulli'_fourteen, bernoulli'_fifteen, bernoulli'_sixteen, bernoulli'_seventeen]

theorem bernoulli'_nineteen : bernoulli' 19 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨9, by norm_num⟩ (by norm_num)

theorem bernoulli'_twenty : bernoulli' 20 = -174611 / 330 := by
  have c2 : Nat.choose 20 2 = 190 := choose_eq (by norm_num)
  have c4 : Nat.choose 20 4 = 4845 := choose_eq (by norm_num)
  have c6 : Nat.choose 20 6 = 38760 := choose_eq (by norm_num)
  have c8 : Nat.choose 20 8 = 125970 := choose_eq (by norm_num)
  have c10 : Nat.choose 20 10 = 184756 := choose_eq (by norm_num)
  have c12 : Nat.choose 20 12 = 125970 := choose_eq (by norm_num)
  have c14 : Nat.choose 20 14 = 38760 := choose_eq (by norm_num)
  have c16 : Nat.choose 20 16 = 4845 := choose_eq (by norm_num)
  have c18 : Nat.choose 20 18 = 190 := choose_eq (by norm_num)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, c10, c12, c14, c16, c18, E041.bernoulli'_five',
    E041.bernoulli'_six, E041.bernoulli'_seven, E041.bernoulli'_eight, E041.bernoulli'_nine,
    E041.bernoulli'_ten, E041.bernoulli'_eleven, E041.bernoulli'_twelve, bernoulli'_thirteen,
    bernoulli'_fourteen, bernoulli'_fifteen, bernoulli'_sixteen, bernoulli'_seventeen,
    bernoulli'_eighteen, bernoulli'_nineteen]

theorem bernoulli'_twentyOne : bernoulli' 21 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨10, by norm_num⟩ (by norm_num)

theorem bernoulli'_twentyTwo : bernoulli' 22 = 854513 / 138 := by
  have c2 : Nat.choose 22 2 = 231 := choose_eq (by norm_num)
  have c4 : Nat.choose 22 4 = 7315 := choose_eq (by norm_num)
  have c6 : Nat.choose 22 6 = 74613 := choose_eq (by norm_num)
  have c8 : Nat.choose 22 8 = 319770 := choose_eq (by norm_num)
  have c10 : Nat.choose 22 10 = 646646 := choose_eq (by norm_num)
  have c12 : Nat.choose 22 12 = 646646 := choose_eq (by norm_num)
  have c14 : Nat.choose 22 14 = 319770 := choose_eq (by norm_num)
  have c16 : Nat.choose 22 16 = 74613 := choose_eq (by norm_num)
  have c18 : Nat.choose 22 18 = 7315 := choose_eq (by norm_num)
  have c20 : Nat.choose 22 20 = 231 := choose_eq (by norm_num)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, c10, c12, c14, c16, c18, c20,
    E041.bernoulli'_five', E041.bernoulli'_six, E041.bernoulli'_seven, E041.bernoulli'_eight,
    E041.bernoulli'_nine, E041.bernoulli'_ten, E041.bernoulli'_eleven, E041.bernoulli'_twelve,
    bernoulli'_thirteen, bernoulli'_fourteen, bernoulli'_fifteen, bernoulli'_sixteen,
    bernoulli'_seventeen, bernoulli'_eighteen, bernoulli'_nineteen, bernoulli'_twenty,
    bernoulli'_twentyOne]

theorem bernoulli'_twentyThree : bernoulli' 23 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨11, by norm_num⟩ (by norm_num)

theorem bernoulli'_twentyFour : bernoulli' 24 = -236364091 / 2730 := by
  have c2 : Nat.choose 24 2 = 276 := choose_eq (by norm_num)
  have c4 : Nat.choose 24 4 = 10626 := choose_eq (by norm_num)
  have c6 : Nat.choose 24 6 = 134596 := choose_eq (by norm_num)
  have c8 : Nat.choose 24 8 = 735471 := choose_eq (by norm_num)
  have c10 : Nat.choose 24 10 = 1961256 := choose_eq (by norm_num)
  have c12 : Nat.choose 24 12 = 2704156 := choose_eq (by norm_num)
  have c14 : Nat.choose 24 14 = 1961256 := choose_eq (by norm_num)
  have c16 : Nat.choose 24 16 = 735471 := choose_eq (by norm_num)
  have c18 : Nat.choose 24 18 = 134596 := choose_eq (by norm_num)
  have c20 : Nat.choose 24 20 = 10626 := choose_eq (by norm_num)
  have c22 : Nat.choose 24 22 = 276 := choose_eq (by norm_num)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, c10, c12, c14, c16, c18, c20, c22,
    E041.bernoulli'_five', E041.bernoulli'_six, E041.bernoulli'_seven, E041.bernoulli'_eight,
    E041.bernoulli'_nine, E041.bernoulli'_ten, E041.bernoulli'_eleven, E041.bernoulli'_twelve,
    bernoulli'_thirteen, bernoulli'_fourteen, bernoulli'_fifteen, bernoulli'_sixteen,
    bernoulli'_seventeen, bernoulli'_eighteen, bernoulli'_nineteen, bernoulli'_twenty,
    bernoulli'_twentyOne, bernoulli'_twentyTwo, bernoulli'_twentyThree]

theorem bernoulli'_twentyFive : bernoulli' 25 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨12, by norm_num⟩ (by norm_num)

theorem bernoulli'_twentySix : bernoulli' 26 = 8553103 / 6 := by
  have c2 : Nat.choose 26 2 = 325 := choose_eq (by norm_num)
  have c4 : Nat.choose 26 4 = 14950 := choose_eq (by norm_num)
  have c6 : Nat.choose 26 6 = 230230 := choose_eq (by norm_num)
  have c8 : Nat.choose 26 8 = 1562275 := choose_eq (by norm_num)
  have c10 : Nat.choose 26 10 = 5311735 := choose_eq (by norm_num)
  have c12 : Nat.choose 26 12 = 9657700 := choose_eq (by norm_num)
  have c14 : Nat.choose 26 14 = 9657700 := choose_eq (by norm_num)
  have c16 : Nat.choose 26 16 = 5311735 := choose_eq (by norm_num)
  have c18 : Nat.choose 26 18 = 1562275 := choose_eq (by norm_num)
  have c20 : Nat.choose 26 20 = 230230 := choose_eq (by norm_num)
  have c22 : Nat.choose 26 22 = 14950 := choose_eq (by norm_num)
  have c24 : Nat.choose 26 24 = 325 := choose_eq (by norm_num)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, c10, c12, c14, c16, c18, c20, c22, c24,
    E041.bernoulli'_five', E041.bernoulli'_six, E041.bernoulli'_seven, E041.bernoulli'_eight,
    E041.bernoulli'_nine, E041.bernoulli'_ten, E041.bernoulli'_eleven, E041.bernoulli'_twelve,
    bernoulli'_thirteen, bernoulli'_fourteen, bernoulli'_fifteen, bernoulli'_sixteen,
    bernoulli'_seventeen, bernoulli'_eighteen, bernoulli'_nineteen, bernoulli'_twenty,
    bernoulli'_twentyOne, bernoulli'_twentyTwo, bernoulli'_twentyThree, bernoulli'_twentyFour,
    bernoulli'_twentyFive]

/-- `1 + 1/2^(2r) + 1/3^(2r) + ⋯ = 2^(2r−1)/(2r+1)! · c · π^(2r)` with
`c = (−1)^(r+1) B_{2r} (2r+1)`, Euler's form of `hasSum_zeta_nat`. -/
theorem hasSum_euler_form {r : ℕ} (hr : r ≠ 0) {c : ℚ}
    (hc : (-1 : ℚ) ^ (r + 1) * bernoulli (2 * r) * (2 * r + 1) = c) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * r))
      (2 ^ (2 * r - 1) / ((2 * r + 1)! : ℝ) * (c : ℝ) * π ^ (2 * r)) := by
  have h0 : (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * r)) 0 = 0 := by simp [hr]
  convert hasSum_succ (hasSum_zeta_nat hr) h0 using 1
  rw [← hc, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **p. 126**, row 1: `1 + 1/2^2 + 1/3^2 + ⋯ = 2^1/(1·2⋯3) · 1/2 · π^2`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_two :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2)
      (2 ^ 1 / (3 ! : ℝ) * (1 / 2) * π ^ 2) := by
  convert hasSum_euler_form (r := 1) (by norm_num) (c := 1 / 2)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_two]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 2: `1 + 1/2^4 + 1/3^4 + ⋯ = 2^3/(1·2⋯5) · 1/6 · π^4`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_four :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 4)
      (2 ^ 3 / (5 ! : ℝ) * (1 / 6) * π ^ 4) := by
  convert hasSum_euler_form (r := 2) (by norm_num) (c := 1 / 6)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_four]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 3: `1 + 1/2^6 + 1/3^6 + ⋯ = 2^5/(1·2⋯7) · 1/6 · π^6`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_six :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 6)
      (2 ^ 5 / (7 ! : ℝ) * (1 / 6) * π ^ 6) := by
  convert hasSum_euler_form (r := 3) (by norm_num) (c := 1 / 6)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      E041.bernoulli'_six]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 4: `1 + 1/2^8 + 1/3^8 + ⋯ = 2^7/(1·2⋯9) · 3/10 · π^8`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_eight :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 8)
      (2 ^ 7 / (9 ! : ℝ) * (3 / 10) * π ^ 8) := by
  convert hasSum_euler_form (r := 4) (by norm_num) (c := 3 / 10)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      E041.bernoulli'_eight]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 5: `1 + 1/2^10 + 1/3^10 + ⋯ = 2^9/(1·2⋯11) · 5/6 · π^10`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_ten :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 10)
      (2 ^ 9 / (11 ! : ℝ) * (5 / 6) * π ^ 10) := by
  convert hasSum_euler_form (r := 5) (by norm_num) (c := 5 / 6)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      E041.bernoulli'_ten]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 6: `1 + 1/2^12 + 1/3^12 + ⋯ = 2^11/(1·2⋯13) · 691/210 · π^12`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_twelve :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 12)
      (2 ^ 11 / (13 ! : ℝ) * (691 / 210) * π ^ 12) := by
  convert hasSum_euler_form (r := 6) (by norm_num) (c := 691 / 210)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      E041.bernoulli'_twelve]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 7: `1 + 1/2^14 + 1/3^14 + ⋯ = 2^13/(1·2⋯15) · 35/2 · π^14`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_fourteen :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 14)
      (2 ^ 13 / (15 ! : ℝ) * (35 / 2) * π ^ 14) := by
  convert hasSum_euler_form (r := 7) (by norm_num) (c := 35 / 2)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_fourteen]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 8: `1 + 1/2^16 + 1/3^16 + ⋯ = 2^15/(1·2⋯17) · 3617/30 · π^16`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_sixteen :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 16)
      (2 ^ 15 / (17 ! : ℝ) * (3617 / 30) * π ^ 16) := by
  convert hasSum_euler_form (r := 8) (by norm_num) (c := 3617 / 30)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_sixteen]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 9: `1 + 1/2^18 + 1/3^18 + ⋯ = 2^17/(1·2⋯19) · 43867/42 · π^18`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_eighteen :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 18)
      (2 ^ 17 / (19 ! : ℝ) * (43867 / 42) * π ^ 18) := by
  convert hasSum_euler_form (r := 9) (by norm_num) (c := 43867 / 42)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_eighteen]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 10: `1 + 1/2^20 + 1/3^20 + ⋯ = 2^19/(1·2⋯21) · 1222277/110 · π^20`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_twenty :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 20)
      (2 ^ 19 / (21 ! : ℝ) * (1222277 / 110) * π ^ 20) := by
  convert hasSum_euler_form (r := 10) (by norm_num) (c := 1222277 / 110)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_twenty]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 11: `1 + 1/2^22 + 1/3^22 + ⋯ = 2^21/(1·2⋯23) · 854513/6 · π^22`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_twentyTwo :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 22)
      (2 ^ 21 / (23 ! : ℝ) * (854513 / 6) * π ^ 22) := by
  convert hasSum_euler_form (r := 11) (by norm_num) (c := 854513 / 6)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_twentyTwo]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 12: `1 + 1/2^24 + 1/3^24 + ⋯ = 2^23/(1·2⋯25) · 1181820455/546 · π^24`.
-/
@[euler "E63, 126"]
theorem sum_inv_pow_twentyFour :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 24)
      (2 ^ 23 / (25 ! : ℝ) * (1181820455 / 546) * π ^ 24) := by
  convert hasSum_euler_form (r := 12) (by norm_num) (c := 1181820455 / 546)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_twentyFour]; norm_num)
    using 1 <;> norm_num

/-- **p. 126**, row 13: `1 + 1/2^26 + 1/3^26 + ⋯ = 2^25/(1·2⋯27) · 76977927/2 · π^26`. -/
@[euler "E63, 126"]
theorem sum_inv_pow_twentySix :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 26)
      (2 ^ 25 / (27 ! : ℝ) * (76977927 / 2) * π ^ 26) := by
  convert hasSum_euler_form (r := 13) (by norm_num) (c := 76977927 / 2)
    (by simp only [Nat.reduceMul]; rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_twentySix]; norm_num)
    using 1 <;> norm_num

end Euler.E063
