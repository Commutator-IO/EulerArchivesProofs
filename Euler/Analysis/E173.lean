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
# Euler, E173: two curves that are not reciprocal trajectories (§§ 33–35, pp. 83–85)

Leonhard Euler, « Nova methodus inveniendi trajectorias reciprocas algebraicas », Opuscula varii
argumenti 3 (1751), pp. 54–87.

**What the pages state.** A curve is a reciprocal trajectory when `MN = 1`, `M` and `N` being the
values of `dy/dx` at `u` and at `−u`. § 33: with `T = √(1+uu) + u`, the pair
`x = −(nn−λλ)u^λ + λ(λ−1)u^(λ−2)`, `y = λu^(λ−2)(λ−1 − nu√(1+uu) + λuu)Tⁿ` gives such curves.
§ 34: for `n = 3`, `x = u` and `y = 3x(2 − 3x√(1+xx) + 3xx)T³`, whence the « nova linea quinti
ordinis » `yy − 18xxy − 12x⁴y = 36xx + 27x⁴`. § 35: for `λ = n − 2` the coefficient of `u√(1+uu)` is
printed `n − 2`, and `n = 5` gives `6y = x(6 + 25xx + 20x⁴ − (9x + 20x³)√(1+xx))T⁵`.

**What this file proves.** The rule of § 33 is right for every real `n` (`rule`): `dy = Tⁿ dx`, and
`T(u)T(−u) = 1` (`T_mul`). § 34: the printed `y` has `dy/dx = 6T³` (`hasDerivAt_y34`), so that
`MN = 36` (`product_34`); it does satisfy the printed quintic (`printed_quintic`). Divided by 6 it
is a reciprocal trajectory (`right_34`), of equation `4yy − 12xxy − 8x⁴y = 4xx + 3x⁴`
(`right_quintic`). § 35: the coefficient is `n` (`rule_35`); in the example `9x` must be `15x`
(`right_35`), and with `9x` `MN` is greater than 1 at every point but the origin (`printed_35`).

**Limits.** `λ` is a whole number, at least 2. -/

namespace Euler.E173

open Real

/-- `√(1+uu) + u`. -/
noncomputable def T (u : ℝ) : ℝ := √(1 + u ^ 2) + u

theorem root_sq (u : ℝ) : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := sq_sqrt (by positivity)

theorem root_pos (u : ℝ) : 0 < √(1 + u ^ 2) := by positivity

/-- `MN = 1` for `M = √(1+uu) + u`. -/
@[euler "E173, 58"]
theorem T_mul (u : ℝ) : T u * T (-u) = 1 := by
  simp only [T, neg_sq]
  linear_combination root_sq u

theorem T_pos (u : ℝ) : 0 < T u := by
  have h := abs_lt_of_sq_lt_sq (show u ^ 2 < √(1 + u ^ 2) ^ 2 by rw [root_sq]; linarith)
    (root_pos u).le
  rw [T]
  linarith [(abs_lt.1 h).1]

theorem hasDerivAt_root (u : ℝ) : HasDerivAt (fun u ↦ √(1 + u ^ 2)) (u / √(1 + u ^ 2)) u := by
  refine (((hasDerivAt_pow 2 u).const_add 1).sqrt (by positivity)).congr_deriv ?_
  have := root_pos u
  field_simp
  push_cast
  ring

theorem hasDerivAt_T (u : ℝ) : HasDerivAt T (T u / √(1 + u ^ 2)) u := by
  refine ((hasDerivAt_root u).add (hasDerivAt_id' u)).congr_deriv ?_
  have := root_pos u
  rw [T]
  field_simp
  ring

/-- The abscissa of § 33, with `λ = k + 2`. -/
noncomputable def x (n : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  -(n ^ 2 - (k + 2) ^ 2) * u ^ (k + 2) + (k + 2) * (k + 1) * u ^ k

/-- The ordinate of § 33, with `λ = k + 2`. -/
noncomputable def y (n : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (k + 2) * u ^ k * (k + 1 - n * u * √(1 + u ^ 2) + (k + 2) * u ^ 2) * T u ^ n

/-- § 33: `dy = Tⁿ dx`. -/
@[euler "E173, 83"]
theorem rule (n : ℝ) (k : ℕ) (u : ℝ) :
    ∃ x', HasDerivAt (x n k) x' u ∧ HasDerivAt (y n k) (T u ^ n * x') u := by
  have hx : HasDerivAt (x n k) (-(n ^ 2 - (k + 2) ^ 2) * ((k + 2) * u ^ (k + 1)) +
        (k + 2) * (k + 1) * (k * u ^ (k - 1))) u := by
    refine (((hasDerivAt_pow (k + 2) u).const_mul _).add
      ((hasDerivAt_pow k u).const_mul _)).congr_deriv ?_
    push_cast
    rfl
  refine ⟨_, hx, ?_⟩
  have hr := root_pos u
  have hs := root_sq u
  have hT := T_pos u
  have hA := ((hasDerivAt_pow k u).const_mul ((k : ℝ) + 2))
  have hB := ((((hasDerivAt_id' u).const_mul n).mul (hasDerivAt_root u)).const_sub
    ((k : ℝ) + 1)).add ((hasDerivAt_pow 2 u).const_mul ((k : ℝ) + 2))
  have hC := (hasDerivAt_T u).rpow_const (p := n) (Or.inl hT.ne')
  refine ((hA.mul hB).mul hC).congr_deriv ?_
  have e : T u / √(1 + u ^ 2) * n * T u ^ (n - 1) = n * T u ^ n / √(1 + u ^ 2) := by
    rw [rpow_sub hT, rpow_one]
    field_simp
  rw [e]
  simp only [Pi.mul_apply, Pi.add_apply]
  generalize T u ^ n = W
  generalize √(1 + u ^ 2) = r at *
  rcases k with _ | k
  · simp
    field_simp
    linear_combination (-W * n) * hs
  · rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    linear_combination (-W * n * (k + 2) * u * u ^ k) * hs

/-- § 35, `λ = n − 2`: in `y` the coefficient of `u√(1+uu)` is `n`, not `n − 2`. -/
@[euler "E173, 84"]
theorem rule_35 (k : ℕ) (u : ℝ) :
    let n : ℝ := k + 4
    x n k u = (n - 2) * (n - 3) * u ^ k - 4 * (n - 1) * u ^ (k + 2) ∧
      y n k u = (n - 2) * u ^ k * (n - 3 + (n - 2) * u ^ 2 - n * u * √(1 + u ^ 2)) * T u ^ n := by
  intro n
  simp only [n, x, y]
  constructor <;> ring

/-- The ordinate of § 34, as printed. -/
noncomputable def y34 (x : ℝ) : ℝ := 3 * x * (2 - 3 * x * √(1 + x ^ 2) + 3 * x ^ 2) * T x ^ 3

theorem y34_eq (x : ℝ) :
    y34 x = 9 * x ^ 2 + 6 * x ^ 4 + 6 * x * (1 + x ^ 2) * √(1 + x ^ 2) := by
  have hs := root_sq x
  rw [y34, T]
  generalize √(1 + x ^ 2) = r at *
  linear_combination (6 * x * r * (1 - 3 * x ^ 2) - 9 * x ^ 2 * (r ^ 2 - 1 + x ^ 2)) * hs

/-- For the printed `y`, `dy/dx = 6T³`. -/
@[euler "E173, 83"]
theorem hasDerivAt_y34 (x : ℝ) : HasDerivAt y34 (6 * T x ^ 3) x := by
  have hr := root_pos x
  have hs := root_sq x
  rw [show y34 = fun x ↦ 9 * x ^ 2 + 6 * x ^ 4 + 6 * x * (1 + x ^ 2) * √(1 + x ^ 2) from
    funext y34_eq]
  refine ((((hasDerivAt_pow 2 x).const_mul 9).add ((hasDerivAt_pow 4 x).const_mul 6)).add
    ((((hasDerivAt_id' x).const_mul 6).mul ((hasDerivAt_pow 2 x).const_add 1)).mul
      (hasDerivAt_root x))).congr_deriv ?_
  simp only [T]
  generalize √(1 + x ^ 2) = r at *
  have hx : 1 + x ^ 2 = r ^ 2 := hs.symm
  simp only [Pi.mul_apply, hx]
  field_simp
  push_cast
  linear_combination (-18 * x) * hs

/-- So `MN = 36`: the curve of § 34 is not a reciprocal trajectory. -/
@[euler "E173, 84"]
theorem product_34 (x : ℝ) : deriv y34 x * deriv y34 (-x) = 36 := by
  rw [(hasDerivAt_y34 x).deriv, (hasDerivAt_y34 (-x)).deriv,
    show 6 * T x ^ 3 * (6 * T (-x) ^ 3) = 36 * (T x * T (-x)) ^ 3 by ring, T_mul]
  norm_num

/-- Divided by 6 it is one. -/
@[euler "E173, 84"]
theorem right_34 (x : ℝ) :
    deriv (fun x ↦ y34 x / 6) x * deriv (fun x ↦ y34 x / 6) (-x) = 1 := by
  rw [((hasDerivAt_y34 x).div_const 6).deriv, ((hasDerivAt_y34 (-x)).div_const 6).deriv,
    show 6 * T x ^ 3 / 6 * (6 * T (-x) ^ 3 / 6) = (T x * T (-x)) ^ 3 by ring, T_mul, one_pow]

/-- The printed quintic is the equation of the printed `y`. -/
@[euler "E173, 84"]
theorem printed_quintic (x : ℝ) :
    y34 x ^ 2 - 18 * x ^ 2 * y34 x - 12 * x ^ 4 * y34 x = 36 * x ^ 2 + 27 * x ^ 4 := by
  rw [y34_eq]
  linear_combination (36 * x ^ 2 * (1 + x ^ 2) ^ 2) * root_sq x

/-- The quintic that is a reciprocal trajectory. -/
@[euler "E173, 84"]
theorem right_quintic (x : ℝ) :
    let y := y34 x / 6
    4 * y ^ 2 - 12 * x ^ 2 * y - 8 * x ^ 4 * y = 4 * x ^ 2 + 3 * x ^ 4 := by
  intro y
  simp only [y]
  linear_combination printed_quintic x / 9

/-- The ordinate of the example of § 35 (`n = 5`), with the coefficient `c` in place of `9`. -/
noncomputable def y35 (c x : ℝ) : ℝ :=
  x * (6 + 25 * x ^ 2 + 20 * x ^ 4 - (c * x + 20 * x ^ 3) * √(1 + x ^ 2)) * T x ^ 5 / 6

/-- Its derivative, for any `c`. -/
theorem hasDerivAt_y35 (c x : ℝ) :
    HasDerivAt (y35 c) (T x ^ 5 * (1 + (15 - c) / 6 *
      (2 * x * √(1 + x ^ 2) + x ^ 3 / √(1 + x ^ 2) + 5 * x ^ 2))) x := by
  have hr := root_pos x
  have hs := root_sq x
  refine ((((hasDerivAt_id' x).mul ((((hasDerivAt_pow 2 x).const_mul 25).const_add 6).add
    ((hasDerivAt_pow 4 x).const_mul 20) |>.sub ((((hasDerivAt_id' x).const_mul c).add
      ((hasDerivAt_pow 3 x).const_mul 20)).mul (hasDerivAt_root x)))).mul
        ((hasDerivAt_T x).pow 5)).div_const 6).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  generalize T x = W
  generalize √(1 + x ^ 2) = r at *
  field_simp
  push_cast
  linear_combination (-W ^ 5 * (30 * x + 80 * x ^ 3)) * hs

/-- With `15x` the curve is a reciprocal trajectory. -/
@[euler "E173, 85"]
theorem right_35 (x : ℝ) : deriv (y35 15) x * deriv (y35 15) (-x) = 1 := by
  rw [(hasDerivAt_y35 15 x).deriv, (hasDerivAt_y35 15 (-x)).deriv]
  linear_combination ((T x * T (-x)) ^ 4 + (T x * T (-x)) ^ 3 + (T x * T (-x)) ^ 2 +
    T x * T (-x) + 1) * T_mul x

/-- With `9x`, as printed, `MN > 1` everywhere but at the origin. -/
@[euler "E173, 85"]
theorem printed_35 {x : ℝ} (hx : x ≠ 0) : 1 < deriv (y35 9) x * deriv (y35 9) (-x) := by
  have hr := root_pos x
  have hs := root_sq x
  rw [(hasDerivAt_y35 9 x).deriv, (hasDerivAt_y35 9 (-x)).deriv, neg_sq]
  have e : T x ^ 5 * (1 + (15 - 9) / 6 *
        (2 * x * √(1 + x ^ 2) + x ^ 3 / √(1 + x ^ 2) + 5 * x ^ 2)) *
      (T (-x) ^ 5 * (1 + (15 - 9) / 6 *
        (2 * -x * √(1 + x ^ 2) + (-x) ^ 3 / √(1 + x ^ 2) + 5 * x ^ 2))) =
      (T x * T (-x)) ^ 5 * ((1 + 5 * x ^ 2) ^ 2 -
        (2 * x * √(1 + x ^ 2) + x ^ 3 / √(1 + x ^ 2)) ^ 2) := by ring
  have e2 : (2 * x * √(1 + x ^ 2) + x ^ 3 / √(1 + x ^ 2)) ^ 2 =
      4 * x ^ 2 * (1 + x ^ 2) + 4 * x ^ 4 + x ^ 6 / (1 + x ^ 2) := by
    generalize √(1 + x ^ 2) = r at *
    rw [← hs]
    field_simp
    ring
  have e3 : x ^ 6 / (1 + x ^ 2) ≤ x ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x ^ 2)]
  rw [e, T_mul, e2]
  have h1 : 0 < x ^ 2 := by positivity
  have h2 : 0 < x ^ 4 := by positivity
  nlinarith

end Euler.E173
