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
# Euler, E556: divisors of `tt + fg` and the equation `fxx + gyy = hzz` (pp. 233–235)

Leonhard Euler, « De criteriis aequationis fxx + gyy = hzz, utrum ea resolutionem admittat nec
ne? », Opuscula analytica 1 (1783), pp. 211–241.

**What the pages state.** If `fxx + gyy = hzz` can be solved, `h` divides a number `tt + fg` with
`t` not above `h/2` (§ 41). If `h` divides a number `tt + fg`, it does not follow that
`fxx + gyy = hzz` can be solved, but only that some equation `ζxx + ηyy = hzz` with `ζη = fg` can
be (§ 43). If `tt + fg = hh'` and the equation can be solved for `h`, it can be for `h'` (§ 46).

**What this file proves.** Both theorems (`theorem_1`, `theorem_2`), and what § 45 draws from the
first (`corollary_4`). What is left standing in § 43 is false (`section_43`): `3` divides
`1·1 + 5`, but no equation `ζxx + ηyy = 3zz` with `ζη = 5` has a solution other than zero, whatever
the signs of `ζ` and `η`.

**A gap.** P. 219: the primes that divide `2g` are not all found by the rule (`primes_missed`).

**Limits.** In § 41 `x` and `y` are taken without common divisor, as Euler does.
-/

namespace Euler.E556

/-- **§ 41, Theorema 1.** -/
@[euler "E556, 233"]
theorem theorem_1 {f g h x y z : ℤ} (hh : 0 < h) (hxy : IsCoprime x y)
    (e : f * x ^ 2 + g * y ^ 2 = h * z ^ 2) : ∃ t, h ∣ t ^ 2 + f * g ∧ 2 * |t| ≤ h := by
  obtain ⟨u, v, huv⟩ := hxy
  -- `p = u`, `q = -v` in Euler's letters, so that `p y - q x = 1` up to the names
  have h1 : h ∣ (f * x * v - g * y * u) ^ 2 + f * g :=
    ⟨z ^ 2 * (f * v ^ 2 + g * u ^ 2), by
      linear_combination (f * v ^ 2 + g * u ^ 2) * e - f * g * (u * x + v * y + 1) * huv⟩
  obtain ⟨s, hs⟩ : ∃ s, s = f * x * v - g * y * u := ⟨_, rfl⟩
  rw [← hs] at h1
  have key : ∀ k : ℤ, h ∣ (s - h * k) ^ 2 + f * g := fun k ↦ by
    have := h1.add (Dvd.intro (h * k ^ 2 - 2 * s * k) rfl)
    convert this using 1
    ring
  have h2 := Int.emod_add_mul_ediv s h
  have h3 := Int.emod_nonneg s hh.ne'
  have h4 := Int.emod_lt_of_pos s hh
  by_cases h5 : 2 * (s % h) ≤ h
  · refine ⟨s % h, ?_, by rwa [abs_of_nonneg h3]⟩
    have := key (s / h)
    rwa [show s - h * (s / h) = s % h by linarith] at this
  · refine ⟨s % h - h, ?_, by rw [abs_of_neg (by linarith)]; linarith⟩
    have := key (s / h + 1)
    rwa [show s - h * (s / h + 1) = s % h - h by linarith] at this

/-- **§ 45, Corollarium 4**: if `h` divides no `tt + fg` with `t` up to `h/2`, no equation
`ζxx + ηyy = hzz` with `ζη = fg` can be solved. -/
@[euler "E556, 234"]
theorem corollary_4 {f g h : ℤ} (hh : 0 < h) (H : ∀ t, 2 * |t| ≤ h → ¬ h ∣ t ^ 2 + f * g)
    {ζ η : ℤ} (hf : ζ * η = f * g) {x y z : ℤ} (hxy : IsCoprime x y) :
    ζ * x ^ 2 + η * y ^ 2 ≠ h * z ^ 2 := fun e ↦ by
  obtain ⟨t, h1, h2⟩ := theorem_1 hh hxy e
  exact H t h2 (hf ▸ h1)

/-- **§ 46, Theorema 2**: if `tt + fg = hh'` and `fxx + gyy = hzz` can be solved, so can
`fxx + gyy = h'zz`. -/
@[euler "E556, 234"]
theorem theorem_2 {f g h h' t x y z : ℤ} (hh : h ≠ 0) (hz : z ≠ 0) (ht : t ^ 2 + f * g = h * h')
    (e : f * x ^ 2 + g * y ^ 2 = h * z ^ 2) :
    ∃ x' y' z', z' ≠ 0 ∧ f * x' ^ 2 + g * y' ^ 2 = h' * z' ^ 2 :=
  ⟨t * x + g * y, t * y - f * x, h * z, mul_ne_zero hh hz, by
    linear_combination (t ^ 2 + f * g) * e + h * z ^ 2 * ht⟩

/-- A sum of three squares divisible by `4` has all its roots even. -/
theorem even_of_four {x y z : ℤ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ x y z : ZMod 4, x ^ 2 + y ^ 2 + z ^ 2 = 0 →
      (x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2) ∧ (z = 0 ∨ z = 2) := by decide
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h
  push_cast at h1
  have h2 : ∀ w : ℤ, ((w : ZMod 4) = 0 ∨ (w : ZMod 4) = 2) → 2 ∣ w := by
    rintro w (hw | hw)
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 hw
      omega
    · have := (ZMod.intCast_eq_intCast_iff_dvd_sub w 2 4).1 (by push_cast; exact hw)
      omega
  obtain ⟨a, b, c⟩ := key _ _ _ h1
  exact ⟨h2 _ a, h2 _ b, h2 _ c⟩

/-- `xx + 5yy = 3zz` has no solution but zero. -/
theorem no_solution : ∀ (n : ℕ) {x y z : ℤ}, z.natAbs ≤ n → x ^ 2 + 5 * y ^ 2 = 3 * z ^ 2 →
    z = 0 := by
  intro n
  induction n with
  | zero => intro x y z h _; omega
  | succ n ih =>
    intro x y z h e
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ :=
      even_of_four (x := x) (y := y) (z := z) ⟨z ^ 2 - y ^ 2, by linear_combination e⟩
    by_contra hc
    have hc' : c ≠ 0 := by rintro rfl; exact hc rfl
    exact hc' (ih (x := a) (y := b) (by omega) (by linarith [e]))

/-- **§ 43** does not hold: `3` divides `1·1 + 5`, but no equation `ζxx + ηyy = 3zz` with `ζη = 5`
can be solved. -/
@[euler "E556, 234"]
theorem section_43 : (3 : ℤ) ∣ 1 ^ 2 + 5 ∧ ∀ ζ η x y z : ℤ, ζ * η = 5 →
    ζ * x ^ 2 + η * y ^ 2 = 3 * z ^ 2 → x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨by norm_num, fun ζ η x y z h e ↦ ?_⟩
  have h5 : ζ ∣ 5 := ⟨η, h.symm⟩
  have h6 : ζ = 1 ∨ ζ = 5 ∨ ζ = -1 ∨ ζ = -5 := by
    have h7 := Int.le_of_dvd (by norm_num) h5
    have h8 := Int.le_of_dvd (by norm_num) ((neg_dvd).2 h5)
    have h9 : -5 ≤ ζ := by omega
    interval_cases ζ <;> omega
  have zero : ∀ {a b : ℤ}, a ^ 2 + 5 * b ^ 2 = 0 → a = 0 ∧ b = 0 := fun {a b} h ↦ by
    have h1 : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
  rcases h6 with rfl | rfl | rfl | rfl
  · obtain rfl : η = 5 := by omega
    have hz := no_solution _ le_rfl (x := x) (y := y) (z := z) (by linear_combination e)
    subst hz
    obtain ⟨hx, hy⟩ := zero (a := x) (b := y) (by linear_combination e)
    exact ⟨hx, hy, rfl⟩
  · obtain rfl : η = 1 := by omega
    have hz := no_solution _ le_rfl (x := y) (y := x) (z := z) (by linear_combination e)
    subst hz
    obtain ⟨hy, hx⟩ := zero (a := y) (b := x) (by linear_combination e)
    exact ⟨hx, hy, rfl⟩
  · obtain rfl : η = -5 := by omega
    have hz : z ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    obtain ⟨hx, hy⟩ := zero (a := x) (b := y) (by linear_combination -e - 3 * hz)
    exact ⟨hx, hy, pow_eq_zero_iff two_ne_zero |>.1 hz⟩
  · obtain rfl : η = -1 := by omega
    have hz : z ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    obtain ⟨hy, hx⟩ := zero (a := y) (b := x) (by linear_combination -e - 3 * hz)
    exact ⟨hx, hy, pow_eq_zero_iff two_ne_zero |>.1 hz⟩

/-- **p. 219**: primes that divide `2g`, and are not found by the rule: `2` for `xx + 7yy = szz`,
`3` for `xx − 6yy = szz`. -/
@[euler "E556, 219"]
theorem primes_missed : (1 ^ 2 + 7 * 1 ^ 2 : ℤ) = 2 * 2 ^ 2 ∧
    (3 ^ 2 - 6 * 1 ^ 2 : ℤ) = 3 * 1 ^ 2 := by
  norm_num

end Euler.E556
