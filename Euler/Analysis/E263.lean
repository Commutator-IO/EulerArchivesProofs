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
# Euler, E263: arcs of a parabola in a given ratio (§§ 80–81, pp. 114–116)

Leonhard Euler, « Specimen novae methodi curvarum quadraturas et rectificationes aliasque
quantitates transcendentes inter se comparandi », Novi Commentarii academiae scientiarum
Petropolitanae 7 (1758/59, publ. 1761), pp. 83–127.

**What the pages state.** On a parabola, with `E = √(1 + ee) + e` and `F = √(1 + ff) + f`, let
`M² = L + 1/(2EⁿFⁿ)`, `N² = L − 1/(2EⁿFⁿ)`, where
`L = n(FF − EE)(EEFF + 1)/(4EEFF(F²ⁿ − E²ⁿ))`. Then the arc between the abscissae
`p = ½N(Fⁿ + Eⁿ) − ½M(Fⁿ − Eⁿ)` and `z = ½N(Fⁿ + Eⁿ) + ½M(Fⁿ − Eⁿ)` is `n` times the arc between
`e` and `f`. In § 81, `pz = L EⁿFⁿ − (F²ⁿ − E²ⁿ)/(4EⁿFⁿ)`.

**What this file proves.** The theorem, for the parabola `y = xx/2` (`arcs`), from the values of
`√(1 + pp) + p` and `√(1 + zz) + z` (`values`). In § 81 the last term of `pz` has a sum,
`F²ⁿ + E²ⁿ` (`product`); as printed the value is never right (`printed`).

**Limits.** `n` is a whole number. The condition that `N` be real is a hypothesis; Euler has it in
the radical. How he finds `M` and `N` is not followed.
-/

namespace Euler.E263

open Real

/-- `√(1 + xx) + x`. -/
noncomputable def big (x : ℝ) : ℝ := √(1 + x ^ 2) + x

/-- `n(FF − EE)(EEFF + 1)/(4EEFF(F²ⁿ − E²ⁿ))`. -/
noncomputable def L (n : ℕ) (E F : ℝ) : ℝ :=
  n * (F ^ 2 - E ^ 2) * (E ^ 2 * F ^ 2 + 1) / (4 * E ^ 2 * F ^ 2 * (F ^ (2 * n) - E ^ (2 * n)))

theorem big_pos (x : ℝ) : 0 < big x := by
  have h : |x| < √(1 + x ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  unfold big
  linarith [neg_abs_le x]

theorem sqrt_sq (x : ℝ) : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)

theorem big_inv (x : ℝ) : (big x)⁻¹ = √(1 + x ^ 2) - x :=
  inv_eq_of_mul_eq_one_right (by unfold big; linear_combination sqrt_sq x)

theorem big_injective {x y : ℝ} (h : big x = big y) : x = y := by
  have h1 := big_inv x
  rw [h, big_inv y] at h1
  unfold big at h
  linarith

/-- The abscissa whose `√(1 + xx) + x` is a given positive number. -/
theorem big_of_inv {x X Y : ℝ} (hX : 0 < X) (h1 : X * Y = 1) (h2 : 2 * x = X - Y) : big x = X := by
  have hY : 0 < Y := by
    by_contra h
    nlinarith
  have : 1 + x ^ 2 = ((X + Y) / 2) ^ 2 := by
    have : x = (X - Y) / 2 := by linarith
    rw [this]
    linear_combination -h1
  rw [big, this, Real.sqrt_sq (by positivity)]
  linarith

theorem big_lt {e f : ℝ} (h : e < f) : big e < big f := by
  by_contra! h1
  have h2 : (big e)⁻¹ ≤ (big f)⁻¹ := inv_anti₀ (big_pos f) h1
  rw [big_inv, big_inv] at h2
  unfold big at h1
  linarith

/-- The arc of the parabola `y = xx/2`, by `X = √(1 + xx) + x`. -/
theorem arc (a b : ℝ) : ∫ x in a..b, √(1 + x ^ 2) =
    ((big b ^ 2 - (big b)⁻¹ ^ 2) / 8 + log (big b) / 2) -
      ((big a ^ 2 - (big a)⁻¹ ^ 2) / 8 + log (big a) / 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ (big x ^ 2 - (big x)⁻¹ ^ 2) / 8 + log (big x) / 2) (fun x _ ↦ ?_)
    ((by fun_prop : Continuous fun x : ℝ ↦ √(1 + x ^ 2)).intervalIntegrable _ _)
  have hs : 0 < √(1 + x ^ 2) := by positivity
  have h1 : HasDerivAt big (big x / √(1 + x ^ 2)) x := by
    refine ((((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity)).add
      (hasDerivAt_id x)).congr_deriv ?_
    unfold big
    field_simp
    push_cast
    ring
  have hb := big_pos x
  have h := (((h1.pow 2).sub ((h1.inv hb.ne').pow 2)).div_const 8).add
    ((h1.log hb.ne').div_const 2)
  refine h.congr_deriv ?_
  have e1 : big x * (big x)⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  have e2 : √(1 + x ^ 2) = (big x + (big x)⁻¹) / 2 := by rw [big_inv, big]; ring
  simp only [Pi.inv_apply]
  rw [e2]
  field_simp
  push_cast
  linear_combination 8 * e1

section

variable {n : ℕ} {e f M N p z : ℝ}

theorem pow_lt (hn : n ≠ 0) (h : e < f) : big e ^ (2 * n) < big f ^ (2 * n) :=
  pow_lt_pow_left₀ (big_lt h) (big_pos e).le (by omega)

/-- `√(1 + pp) + p = Eⁿ(M + N)` and `√(1 + zz) + z = Fⁿ(M + N)`. -/
@[euler "E263, 115"]
theorem values (hM0 : 0 < M) (hN0 : 0 ≤ N)
    (hM : M ^ 2 = L n (big e) (big f) + 1 / (2 * big e ^ n * big f ^ n))
    (hN : N ^ 2 = L n (big e) (big f) - 1 / (2 * big e ^ n * big f ^ n))
    (hp : p = N * (big f ^ n + big e ^ n) / 2 - M * (big f ^ n - big e ^ n) / 2)
    (hz : z = N * (big f ^ n + big e ^ n) / 2 + M * (big f ^ n - big e ^ n) / 2) :
    big p = big e ^ n * (M + N) ∧ big z = big f ^ n * (M + N) := by
  have hE := pow_pos (big_pos e) n
  have hF := pow_pos (big_pos f) n
  have h : big e ^ n * big f ^ n * ((M + N) * (M - N)) = 1 := by
    rw [show (M + N) * (M - N) = M ^ 2 - N ^ 2 by ring, hM, hN]
    field_simp
    ring
  constructor
  · refine big_of_inv (Y := big f ^ n * (M - N)) (by positivity) (by linear_combination h) ?_
    rw [hp]
    ring
  · refine big_of_inv (Y := big e ^ n * (M - N)) (by positivity) (by linear_combination h) ?_
    rw [hz]
    ring

/-- The arc from `p` to `z` is `n` times the arc from `e` to `f`. -/
@[euler "E263, 116"]
theorem arcs (hn : n ≠ 0) (hef : e < f) (hM0 : 0 < M) (hN0 : 0 ≤ N)
    (hM : M ^ 2 = L n (big e) (big f) + 1 / (2 * big e ^ n * big f ^ n))
    (hN : N ^ 2 = L n (big e) (big f) - 1 / (2 * big e ^ n * big f ^ n))
    (hp : p = N * (big f ^ n + big e ^ n) / 2 - M * (big f ^ n - big e ^ n) / 2)
    (hz : z = N * (big f ^ n + big e ^ n) / 2 + M * (big f ^ n - big e ^ n) / 2) :
    ∫ x in p..z, √(1 + x ^ 2) = n * ∫ x in e..f, √(1 + x ^ 2) := by
  obtain ⟨h1, h2⟩ := values hM0 hN0 hM hN hp hz
  have hE := big_pos e
  have hF := big_pos f
  have hd := pow_lt hn hef
  have h : big e ^ n * big f ^ n * ((M + N) * (M - N)) = 1 := by
    rw [show (M + N) * (M - N) = M ^ 2 - N ^ 2 by ring, hM, hN]
    field_simp
    ring
  have i1 : (big p)⁻¹ = big f ^ n * (M - N) := by
    rw [h1]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h)
  have i2 : (big z)⁻¹ = big e ^ n * (M - N) := by
    rw [h2]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h)
  have hS : M ^ 2 + N ^ 2 = 2 * L n (big e) (big f) := by rw [hM, hN]; ring
  have hL : 4 * L n (big e) (big f) * (big f ^ (2 * n) - big e ^ (2 * n)) =
      n * ((big f ^ 2 - (big f)⁻¹ ^ 2) - (big e ^ 2 - (big e)⁻¹ ^ 2)) := by
    have : big f ^ (2 * n) - big e ^ (2 * n) ≠ 0 := by linarith
    unfold L
    field_simp
    ring
  rw [arc, arc, i1, i2, h1, h2, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  have e1 (x : ℝ) : x ^ (2 * n) = (x ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [e1, e1] at hL
  linear_combination (((big f ^ n) ^ 2 - (big e ^ n) ^ 2) / 4) * hS + hL / 8

/-- § 81 put right: `pz = L EⁿFⁿ − (F²ⁿ + E²ⁿ)/(4EⁿFⁿ)`. -/
@[euler "E263, 116"]
theorem product (hM : M ^ 2 = L n (big e) (big f) + 1 / (2 * big e ^ n * big f ^ n))
    (hN : N ^ 2 = L n (big e) (big f) - 1 / (2 * big e ^ n * big f ^ n))
    (hp : p = N * (big f ^ n + big e ^ n) / 2 - M * (big f ^ n - big e ^ n) / 2)
    (hz : z = N * (big f ^ n + big e ^ n) / 2 + M * (big f ^ n - big e ^ n) / 2) :
    p * z = L n (big e) (big f) * (big e ^ n * big f ^ n) -
      (big f ^ (2 * n) + big e ^ (2 * n)) / (4 * big e ^ n * big f ^ n) := by
  have hE := pow_pos (big_pos e) n
  have hF := pow_pos (big_pos f) n
  have h : p * z =
      (N ^ 2 * (big f ^ n + big e ^ n) ^ 2 - M ^ 2 * (big f ^ n - big e ^ n) ^ 2) / 4 := by
    rw [hp, hz]
    ring
  have e1 (x : ℝ) : x ^ (2 * n) = (x ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h, hM, hN, e1, e1]
  generalize L n (big e) (big f) = l
  field_simp
  ring

/-- § 81 as printed, with a difference, is never right. -/
@[euler "E263, 116"]
theorem printed (hM : M ^ 2 = L n (big e) (big f) + 1 / (2 * big e ^ n * big f ^ n))
    (hN : N ^ 2 = L n (big e) (big f) - 1 / (2 * big e ^ n * big f ^ n))
    (hp : p = N * (big f ^ n + big e ^ n) / 2 - M * (big f ^ n - big e ^ n) / 2)
    (hz : z = N * (big f ^ n + big e ^ n) / 2 + M * (big f ^ n - big e ^ n) / 2) :
    p * z ≠ L n (big e) (big f) * (big e ^ n * big f ^ n) -
      (big f ^ (2 * n) - big e ^ (2 * n)) / (4 * big e ^ n * big f ^ n) := by
  rw [product hM hN hp hz]
  have hE := pow_pos (big_pos e) n
  have hF := pow_pos (big_pos f) n
  have h := pow_pos (big_pos e) (2 * n)
  intro h1
  have h2 := sub_right_injective h1
  field_simp at h2
  linarith

end

end Euler.E263
