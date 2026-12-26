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
# Euler, E228: numbers left out of the exceptions (§§ 26, 35, 40, 44)

Leonhard Euler, « De numeris, qui sunt aggregata duorum quadratorum », Novi Commentarii academiae
scientiarum Petropolitanae 4 (1758), pp. 3–40.

**What the pages state.** § 26 (p. 20): a sum of two squares divisible by a number that is not a
sum of two squares is divisible by the square of that number. § 35 (p. 27): a number `4n + 1` that
can be resolved in a single way into two squares prime to each other is prime; § 44 (p. 32): one
that can be resolved in a single way is « without fail » prime. § 40 (p. 30): if
`N = aa + bb = cc + dd`, then `N` has for divisor `(a − c)² + (d − b)²`, or its half, or its
quarter.

**What this file proves.** § 26 is true for prime numbers (`prime_divisor`) and false in general:
`45` and `15`, `18` and `6` (`section_26`). §§ 35 and 44: `25` has a single resolution into squares
prime to each other, and `45` a single resolution, and neither is prime (`section_35`,
`section_44`). § 40: for `325 = 18² + 1² = 15² + 10²` neither `90` nor its half is a divisor, and
its quarter is not a whole number (`section_40`).

**Limits.** §§ 41 and 42 bring the fraction to its least terms, which puts § 40 right; this is not
proved here. -/

namespace Euler.E228

/-- § 26, for a prime number: it divides the two roots, and its square divides the sum. -/
@[euler "E228, 20"]
theorem prime_divisor {p a b : ℕ} (hp : p.Prime) (h : ¬ ∃ x y, p = x ^ 2 + y ^ 2)
    (hd : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b ∧ p ^ 2 ∣ a ^ 2 + b ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : p % 4 = 3 := by
    by_contra h4
    obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq h4
    exact h ⟨x, y, hxy.symm⟩
  have key : ∀ {a b : ℕ}, p ∣ a ^ 2 + b ^ 2 → p ∣ b := by
    intro a b hd
    by_contra hb
    have hb' : (b : ZMod p) ≠ 0 := fun h0 ↦ hb ((ZMod.natCast_eq_zero_iff b p).1 h0)
    have h0 : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
      have := (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) p).2 hd
      exact_mod_cast this
    refine (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 ⟨(a : ZMod p) / b, ?_⟩ h3
    field_simp
    linear_combination -h0
  have hb := key hd
  have ha := key (by rwa [add_comm] at hd)
  exact ⟨ha, hb, dvd_add (pow_dvd_pow_of_dvd ha 2) (pow_dvd_pow_of_dvd hb 2)⟩

/-- § 26. In general the statement is false. -/
@[euler "E228, 20"]
theorem section_26 :
    (45 = 6 ^ 2 + 3 ^ 2 ∧ 15 ∣ 45 ∧ (¬ ∃ x y, 15 = x ^ 2 + y ^ 2) ∧ ¬ 15 ^ 2 ∣ 45) ∧
      (18 = 3 ^ 2 + 3 ^ 2 ∧ 6 ∣ 18 ∧ (¬ ∃ x y, 6 = x ^ 2 + y ^ 2) ∧ ¬ 6 ^ 2 ∣ 18) := by
  refine ⟨⟨by norm_num, by norm_num, ?_, by norm_num⟩, by norm_num, by norm_num, ?_, by norm_num⟩
  · rintro ⟨x, y, h⟩
    have hx : x < 4 := by nlinarith
    have hy : y < 4 := by nlinarith
    interval_cases x <;> interval_cases y <;> omega
  · rintro ⟨x, y, h⟩
    have hx : x < 3 := by nlinarith
    have hy : y < 3 := by nlinarith
    interval_cases x <;> interval_cases y <;> omega

/-- § 35. `25` has a single resolution into two squares prime to each other, and is not prime. -/
@[euler "E228, 27"]
theorem section_35 : (∀ x y : ℕ, x ≤ y → x.Coprime y → (25 = x ^ 2 + y ^ 2 ↔ x = 3 ∧ y = 4)) ∧
    ¬ Nat.Prime 25 := by
  refine ⟨fun x y hxy hc ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]; norm_num⟩, by norm_num⟩
  have hx : x < 6 := by nlinarith
  have hy : y < 6 := by nlinarith
  interval_cases x <;> interval_cases y <;> simp_all

/-- § 44. `45` has a single resolution into two squares, and is not prime. -/
@[euler "E228, 32"]
theorem section_44 : (∀ x y : ℕ, x ≤ y → (45 = x ^ 2 + y ^ 2 ↔ x = 3 ∧ y = 6)) ∧ 45 % 4 = 1 ∧
    ¬ Nat.Prime 45 := by
  refine ⟨fun x y hxy ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]; norm_num⟩, by norm_num, by norm_num⟩
  have hx : x < 7 := by nlinarith
  have hy : y < 7 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

/-- § 40. The number `(a − c)² + (d − b)²` need not divide `N`, nor its half; its quarter need not
be whole. -/
@[euler "E228, 30"]
theorem section_40 : (325 : ℤ) = 18 ^ 2 + 1 ^ 2 ∧ (325 : ℤ) = 15 ^ 2 + 10 ^ 2 ∧
    ((18 - 15) ^ 2 + (10 - 1) ^ 2 : ℤ) = 90 ∧ ¬ (90 : ℤ) ∣ 325 ∧ ¬ (45 : ℤ) ∣ 325 ∧
      ¬ (4 : ℤ) ∣ 90 := by norm_num

end Euler.E228
