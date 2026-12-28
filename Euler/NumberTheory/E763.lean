/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Root
import Euler.Attr

@[expose] public section

/-!
# Euler, E763: numbers with a square sum and a biquadrate for the sum of squares (pp. 5–13)

Leonhard Euler, « De tribus pluribusve numeris inveniendis, quorum summa sit quadratum, quadratorum
vero summa biquadratum », Mémoires de l'Académie impériale des sciences de St. Pétersbourg 9
(1824), pp. 3–13.

**What the pages state.** P. 6: Fermat's two numbers. Pp. 7–11: rules and examples for three, four
and five numbers, and « the law is easily seen » for any number of them (§ 23): with
`p = t + (3/2)s − r − q − …` the problem is solved. P. 8, § 14: `49, 64, 8` « are without doubt the
simplest » three numbers. P. 12: three numbers prime to each other whose sum also is a biquadrate.

**What this file proves.** The law of § 23 for any number of numbers (`page_11`) and the examples
(`examples_three`, `examples_four`, `example_five`). The triple `8, 49, 64` is the simplest: every
other one has a sum of squares above `9⁴` (`page_8`). The rule of p. 12 (`page_12`), with the sign
of its denominator put right, and its examples (`examples_12`).

**Limits.** That Fermat's two numbers are the smallest (p. 6) is not proved, only that they satisfy
the problem (`page_6`).
-/

namespace Euler.E763

open Finset

/-- **§ 7, p. 6**: Fermat's numbers. -/
@[euler "E763, 6"]
theorem page_6 : 4565486027761 + 1061652293520 = 2372159 ^ 2 ∧
    4565486027761 ^ 2 + 1061652293520 ^ 2 = 2165017 ^ 4 := by norm_num

/-- **§ 23, p. 11**: the law for any number of numbers. The numbers are `x`, `2ae`, `2be` and
`2(cᵢ)e`, one for each `i`; for an empty family this is the rule of p. 7 for three numbers. -/
@[euler "E763, 11"]
theorem page_11 {ι : Type*} (I : Finset ι) (q : ι → ℚ) (p s t a b e : ℚ) (c : ι → ℚ)
    (hp : p = t + 3 / 2 * s - ∑ i ∈ I, q i)
    (ha : a = p ^ 2 + ∑ i ∈ I, q i ^ 2 + s ^ 2 - t ^ 2) (hb : b = 2 * p * t)
    (hc : ∀ i, c i = 2 * q i * t) (he : e = 2 * s * t) :
    (a ^ 2 + b ^ 2 + ∑ i ∈ I, c i ^ 2 - e ^ 2) + 2 * a * e + 2 * b * e + ∑ i ∈ I, 2 * c i * e =
      (p ^ 2 + (∑ i ∈ I, q i ^ 2 + s ^ 2 - t ^ 2) + 2 * s * t + 2 * t ^ 2) ^ 2 ∧
    (a ^ 2 + b ^ 2 + ∑ i ∈ I, c i ^ 2 - e ^ 2) ^ 2 + (2 * a * e) ^ 2 + (2 * b * e) ^ 2 +
      ∑ i ∈ I, (2 * c i * e) ^ 2 = (p ^ 2 + ∑ i ∈ I, q i ^ 2 + s ^ 2 + t ^ 2) ^ 4 := by
  have h1 : ∑ i ∈ I, c i ^ 2 = 4 * t ^ 2 * ∑ i ∈ I, q i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hc]; ring
  have h2 : ∑ i ∈ I, 2 * c i * e = 4 * t * e * ∑ i ∈ I, q i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hc]; ring
  have h3 : ∑ i ∈ I, (2 * c i * e) ^ 2 = 16 * t ^ 2 * e ^ 2 * ∑ i ∈ I, q i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hc]; ring
  have h4 : ∑ i ∈ I, q i = t + 3 / 2 * s - p := by rw [hp]; ring
  rw [h1, h2, h3, h4, ha, hb, he]
  constructor <;> ring

/-- **§§ 11, 12, 14, pp. 7–8**: the examples for three numbers. -/
@[euler "E763, 7"]
theorem examples_three : (409 + 152 + 64 = 25 ^ 2 ∧ 409 ^ 2 + 152 ^ 2 + 64 ^ 2 = 21 ^ 4) ∧
    (961 + 400 + 320 = 41 ^ 2 ∧ 961 ^ 2 + 400 ^ 2 + 320 ^ 2 = 33 ^ 4) ∧
    (49 + 64 + 8 = 11 ^ 2 ∧ 49 ^ 2 + 64 ^ 2 + 8 ^ 2 = 9 ^ 4) := by norm_num

/-- **§§ 17, 18, p. 9**: the examples for four numbers. -/
@[euler "E763, 9"]
theorem examples_four :
    (193 + 104 + 48 + 16 = 19 ^ 2 ∧ 193 ^ 2 + 104 ^ 2 + 48 ^ 2 + 16 ^ 2 = 15 ^ 4) ∧
    (137 + 88 + 32 + 32 = 17 ^ 2 ∧ 137 ^ 2 + 88 ^ 2 + 32 ^ 2 + 32 ^ 2 = 13 ^ 4) := by norm_num

/-- **§ 22, p. 11**: the example for five numbers. -/
@[euler "E763, 11"]
theorem example_five : 89 + 72 + 32 + 16 + 16 = 15 ^ 2 ∧
    89 ^ 2 + 72 ^ 2 + 32 ^ 2 + 16 ^ 2 + 16 ^ 2 = 11 ^ 4 := by norm_num

/-- The search: `z` is the greatest number, `x ≤ y` the others. -/
def test (B y x : ℕ) : Bool :=
  Nat.beq x 0 || Nat.blt (B ^ 4) (x * x + y * y) ||
    !Nat.beq (root (B ^ 4 - x * x - y * y) * root (B ^ 4 - x * x - y * y))
      (B ^ 4 - x * x - y * y) ||
    !Nat.beq (root (x + y + root (B ^ 4 - x * x - y * y)) *
      root (x + y + root (B ^ 4 - x * x - y * y))) (x + y + root (B ^ 4 - x * x - y * y)) ||
    Nat.blt (root (B ^ 4 - x * x - y * y)) y || (Nat.beq B 9 && Nat.beq x 8 && Nat.beq y 49)

theorem search : (below 10 fun B ↦ below 82 fun y ↦ below (y + 1) fun x ↦ test B y x) = true := by
  decide +kernel

/-- **§ 14, p. 8**: `8, 49, 64` are the simplest three numbers. -/
@[euler "E763, 8"]
theorem page_8 {x y z B : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h1 : IsSquare (x + y + z)) (h2 : x ^ 2 + y ^ 2 + z ^ 2 = B ^ 4) (hB : B ≤ 9) :
    B = 9 ∧ x = 8 ∧ y = 49 ∧ z = 64 := by
  obtain ⟨A, hA⟩ := h1
  have hB4 : B ^ 4 ≤ 9 ^ 4 := Nat.pow_le_pow_left hB 4
  have hz : B ^ 4 - x * x - y * y = z * z := by rw [← h2]; simp only [sq]; omega
  have hz' : z < 82 := by nlinarith
  have key := of_below (of_below (of_below search B (by omega)) y (by omega)) x (by omega)
  have hA' : A < 1024 := by nlinarith
  rw [test, hz, root_eq (by omega : z < 1024), hA, root_eq hA'] at key
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq,
    beq_false, Nat.blt_eq, ne_eq, not_true_eq_false, or_false] at key
  obtain ⟨rfl, rfl, rfl⟩ : B = 9 ∧ x = 8 ∧ y = 49 := by
    have : x * x + y * y ≤ B ^ 4 := by rw [← h2]; nlinarith
    omega
  refine ⟨rfl, rfl, rfl, ?_⟩
  nlinarith

/-- **§§ 25, 26, p. 12**: three numbers whose sum and sum of squares both are biquadrates. The
page prints `gg + 3fg − ff` for the value of `r`; read `gg − 3fg − ff`. -/
@[euler "E763, 12"]
theorem page_12 (f g p q r a b c : ℚ) (hq : q = f ^ 2 + 2 * f * g - g ^ 2)
    (hr : r = g ^ 2 - 3 * f * g - f ^ 2) (hp : p = f ^ 2 / 2 - g ^ 2 / 2)
    (ha : a = p ^ 2 + q ^ 2 - r ^ 2) (hb : b = 2 * p * r) (hc : c = 2 * q * r) :
    (a ^ 2 + b ^ 2 - c ^ 2) + 2 * a * c + 2 * b * c = ((f ^ 2 + g ^ 2) / 2) ^ 4 ∧
    (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 + (2 * a * c) ^ 2 + (2 * b * c) ^ 2 =
      (p ^ 2 + q ^ 2 + r ^ 2) ^ 4 := by
  subst ha hb hc hp hq hr
  constructor <;> ring

/-- **§§ 27, 28, pp. 12–13**: the examples, prime to each other. The page prints `63` for `64`. -/
@[euler "E763, 13"]
theorem examples_12 :
    (409 + 152 + 64 = 5 ^ 4 ∧ 409 ^ 2 + 152 ^ 2 + 64 ^ 2 = 21 ^ 4 ∧
      Nat.gcd (Nat.gcd 409 152) 64 = 1) ∧
    (580993 + 17424 + 108864 = 29 ^ 4 ∧ 580993 ^ 2 + 17424 ^ 2 + 108864 ^ 2 = 769 ^ 4 ∧
      Nat.gcd (Nat.gcd 580993 17424) 108864 = 1) := by norm_num

end Euler.E763
