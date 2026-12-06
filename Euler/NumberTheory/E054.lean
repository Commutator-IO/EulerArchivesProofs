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
# Euler, E54: a proof of some theorems on prime numbers (pp. 141–146)

Leonhard Euler, « Theorematum quorundam ad numeros primos spectantium demonstratio »,
Commentarii academiae scientiarum Petropolitanae 8 (1741), pp. 141–146.

**What the pages state.** Page 143: for `p` prime, `a ^ (p−1) − 1` is divisible by `p` unless
`p` divides `a` (Fermat's little theorem); first the case `a = 2`, for `p` an odd prime. Pages
143–144: two proofs of it from the binomial expansion of `(1 + 1) ^ (p−1)` and of `(1 + 1) ^ p`,
whose terms but the first and the last are divisible by `p`, so that `p ∣ 2 ^ p − 2`. Pages
144–145 (§. 4, printed §. 5): hence `p ∣ 2 ^ (m(p−1)) − 1`. Page 145: for `p` prime other than
`3`, `p ∣ 3 ^ (p−1) − 1`, from `(1 + 2) ^ p` (`p ∣ 3 ^ p − 2 ^ p − 1`) and the case `a = 2`. Page
146: if `p ∣ a ^ p − a` then `p ∣ (a + 1) ^ p − (a + 1)`, again by the binomial expansion; §. 7:
hence `p ∣ (a + b) ^ p − (a + b)` for every `b`, and from `a = 2` every `(b + 2) ^ p − (b + 2)`,
whence the theorem.

**What this file proves.** Each of these statements, in the order of the pages. The first proof
of the case `a = 2` (pp. 143–144) is followed through the identity
`2 ^ (2q) − 1 = C(2q+1, 2) + C(2q+1, 4) + ⋯ + C(2q+1, 2q)` (`two_pow_sub_one_eq_sum_choose`).
The second proof (p. 144, *Aliter*) is followed literally: `2 ^ p = ∑ C(p, k)` and
`p ∣ C(p, k)` for `0 < k < p`. For `(x + y) ^ p` the binomial argument is Mathlib's
`add_pow_char` in `ZMod p` (`dvd_add_pow_sub_pow_sub_pow`). Divisibility is in `ℕ` where
Euler's quantity is a natural number and nothing is subtracted beyond it, and in `ℤ` otherwise.

**Where they differ.** Both proofs of the case `a = 2` are followed. In the first (pp. 143–144),
Euler pairs the terms of `(1 + 1) ^ (p−1)` after the first and adds each pair as
`C(p−1, 2j−1) + C(p−1, 2j) = C(p, 2j)` (Pascal's rule, `Nat.choose_succ_succ'`), where he
multiplies out the fractions; that `p` divides `C(p, 2j)`, since no factor of the denominator
can cancel the prime `p`, is Mathlib's `Nat.Prime.dvd_choose_self`. The induction of §. 7 starts
here from `a = 0` (`0 ^ p − 0 = 0`), which gives every `a ≥ 0`, where Euler starts from `a = 2`;
his start is `dvd_two_add_pow_sub`. Mathlib already has Fermat's little theorem
(`ZMod.pow_card_sub_one_eq_one`, `Int.ModEq.pow_card_sub_one_eq_one`); it is not used here.
-/

namespace Euler.E054

variable {p : ℕ}

/-! ### Pages 143–145: the case `a = 2` -/

/-- Gather the terms of `∑_{k ≤ 2n} f k` after the first two by two. -/
theorem sum_range_pairs (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), f k =
      f 0 + ∑ j ∈ Finset.range n, (f (2 * j + 1) + f (2 * j + 1 + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ _ (2 * n + 1 + 1),
      Finset.sum_range_succ _ (2 * n + 1), ih, Finset.sum_range_succ _ n]
    ring

/-- **pp. 143–144, first proof.** For `p = 2q + 1`, `2 ^ (p−1) − 1 = (1 + 1) ^ (p−1) − 1` is the
sum of the `p − 1` terms `C(p−1, k)`, `0 < k < p`; gathered two by two, they give
`C(p−1, 2j−1) + C(p−1, 2j) = C(p, 2j)`: `2 ^ (p−1) − 1 = C(p, 2) + C(p, 4) + ⋯ + C(p, p−1)`. -/
@[euler "E54, 143–144"]
theorem two_pow_sub_one_eq_sum_choose (q : ℕ) :
    2 ^ (2 * q) - 1 = ∑ j ∈ Finset.range q, Nat.choose (2 * q + 1) (2 * j + 2) := by
  rw [← Nat.sum_range_choose (2 * q), sum_range_pairs, Nat.choose_zero_right,
    Nat.add_sub_cancel_left]
  exact Finset.sum_congr rfl fun j _ ↦ (Nat.choose_succ_succ' (2 * q) (2 * j + 1)).symm

/-- **p. 144.** The last of these terms is `C(p, p−1) = p`. -/
@[euler "E54, 144"]
theorem choose_last (q : ℕ) : Nat.choose (2 * q + 1) (2 * q) = 2 * q + 1 :=
  Nat.choose_succ_self_right (2 * q)

/-- **pp. 143–144, first proof.** For `p` an odd prime, `2 ^ (p−1) − 1` is divisible by `p`: each
`C(p, 2j)`, `0 < 2j < p`, is. -/
@[euler "E54, 143–144"]
theorem dvd_two_pow_pred_sub_one_of_pairs (hp : p.Prime) (h2 : p ≠ 2) :
    p ∣ 2 ^ (p - 1) - 1 := by
  obtain ⟨q, rfl⟩ := hp.odd_of_ne_two h2
  rw [Nat.add_sub_cancel, two_pow_sub_one_eq_sum_choose]
  refine Finset.dvd_sum fun j hj ↦ hp.dvd_choose_self (by omega) ?_
  rw [Finset.mem_range] at hj
  omega

/-- **p. 144, *Aliter*.** `2 ^ p − 2` is divisible by `p`: in `2 ^ p = (1 + 1) ^ p = ∑ C(p, k)`,
the first and the last terms are `1` and every other one is divisible by `p`. -/
@[euler "E54, 144"]
theorem dvd_two_pow_sub_two (hp : p.Prime) : p ∣ 2 ^ p - 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [← Nat.sum_range_choose, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self,
    Nat.choose_zero_right]
  have e : ∀ x : ℕ, x + 1 + 1 - 2 = x := fun x ↦ by omega
  rw [e]
  refine Finset.dvd_sum fun i hi ↦ hp.dvd_choose_self (by omega) ?_
  rw [Finset.mem_range] at hi
  omega

/-- **p. 143.** For `p` an odd prime, `2 ^ (p−1) − 1` is divisible by `p`: it is half of
`2 ^ p − 2`. -/
@[euler "E54, 143–144"]
theorem dvd_two_pow_pred_sub_one (hp : p.Prime) (h2 : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  have h := dvd_two_pow_sub_two hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.add_sub_cancel]
  have e : 2 ^ (q + 1) - 2 = (2 ^ q - 1) * 2 := by
    have : 0 < 2 ^ q := by positivity
    rw [pow_succ]
    omega
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) h2

/-- **pp. 144–145 (§. 4, printed §. 5).** Hence `2 ^ (m(p−1)) − 1` is divisible by `p`, for every
`m`: the theorem holds for every power of `2`. -/
@[euler "E54, 144–145"]
theorem dvd_two_pow_mul_sub_one (hp : p.Prime) (h2 : p ≠ 2) (m : ℕ) :
    p ∣ 2 ^ (m * (p - 1)) - 1 := by
  have h : Nat.ModEq p (2 ^ (p - 1)) 1 :=
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (dvd_two_pow_pred_sub_one hp h2)).symm
  have := h.pow m
  rw [one_pow, ← pow_mul, mul_comm] at this
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp this.symm

/-! ### The binomial argument -/

/-- The binomial argument of pp. 145–146: in `(x + y) ^ p`, every term but the first and the last
is divisible by `p`, i.e. `p ∣ (x + y) ^ p − x ^ p − y ^ p` (in Mathlib's form: the Frobenius of
`ZMod p` is additive). -/
theorem dvd_add_pow_sub_pow_sub_pow (hp : p.Prime) (x y : ℤ) :
    (p : ℤ) ∣ (x + y) ^ p - x ^ p - y ^ p := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [add_pow_char]
  ring

/-- `p ∣ 2 ^ p − 2`, in `ℤ`. -/
theorem int_dvd_two_pow_sub_two (hp : p.Prime) : (p : ℤ) ∣ 2 ^ p - 2 := by
  have := dvd_add_pow_sub_pow_sub_pow hp 1 1
  rwa [one_pow, show (1 : ℤ) + 1 = 2 by norm_num, sub_sub, show (1 : ℤ) + 1 = 2 by norm_num]
    at this

/-! ### Page 145: the theorem on `3 ^ (p−1) − 1` -/

/-- **p. 145.** `3 ^ p − 2 ^ p − 1` is divisible by `p`: in `3 ^ p = (1 + 2) ^ p`, every term but
the first and the last is divisible by `p`. -/
@[euler "E54, 145"]
theorem dvd_three_pow_sub_two_pow_sub_one (hp : p.Prime) : (p : ℤ) ∣ 3 ^ p - 2 ^ p - 1 := by
  have := dvd_add_pow_sub_pow_sub_pow hp 1 2
  rw [one_pow, show (1 : ℤ) + 2 = 3 by norm_num] at this
  rwa [show (3 : ℤ) ^ p - 2 ^ p - 1 = 3 ^ p - 1 - 2 ^ p by ring]

/-- **p. 145.** Hence `3 ^ p − 3 = (3 ^ p − 2 ^ p − 1) + (2 ^ p − 2)` is divisible by `p`. -/
@[euler "E54, 145"]
theorem dvd_three_pow_sub_three (hp : p.Prime) : (p : ℤ) ∣ 3 ^ p - 3 := by
  have e : (3 : ℤ) ^ p - 3 = (3 ^ p - 2 ^ p - 1) + (2 ^ p - 2) := by ring
  rw [e]
  exact dvd_add (dvd_three_pow_sub_two_pow_sub_one hp) (int_dvd_two_pow_sub_two hp)

/-- **p. 145, Theorema.** For `p` a prime other than `3`, `3 ^ (p−1) − 1` is divisible by `p`. -/
@[euler "E54, 145"]
theorem dvd_three_pow_pred_sub_one (hp : p.Prime) (h3 : p ≠ 3) :
    (p : ℤ) ∣ 3 ^ (p - 1) - 1 := by
  have h := dvd_three_pow_sub_three hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.add_sub_cancel]
  rw [show (3 : ℤ) ^ (q + 1) - 3 = 3 * (3 ^ q - 1) by ring] at h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h
  · have h' : q + 1 ∣ 3 := by exact_mod_cast h
    exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h') h3
  · exact h

/-! ### Page 146: the step from `a` to `a + 1`, and the general theorem -/

/-- **p. 146, Theorema.** If `p ∣ a ^ p − a`, then `p ∣ (a + 1) ^ p − a − 1`: in `(1 + a) ^ p`,
every term but the first and the last is divisible by `p`. -/
@[euler "E54, 146"]
theorem dvd_add_one_pow_sub (hp : p.Prime) {a : ℤ} (h : (p : ℤ) ∣ a ^ p - a) :
    (p : ℤ) ∣ (a + 1) ^ p - a - 1 := by
  have h1 := dvd_add_pow_sub_pow_sub_pow hp a 1
  rw [one_pow] at h1
  have e : (a + 1) ^ p - a - 1 = ((a + 1) ^ p - a ^ p - 1) + (a ^ p - a) := by ring
  rw [e]
  exact dvd_add h1 h

/-- **p. 146, §. 7.** Hence, if `p ∣ a ^ p − a`, then `p ∣ (a + b) ^ p − a − b` for every `b`. -/
@[euler "E54, 146"]
theorem dvd_add_pow_sub (hp : p.Prime) {a : ℤ} (h : (p : ℤ) ∣ a ^ p - a) (b : ℕ) :
    (p : ℤ) ∣ (a + b) ^ p - a - b := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    have := dvd_add_one_pow_sub hp (a := a + b) (by rwa [sub_sub] at ih)
    have e : (a + ((b + 1 : ℕ) : ℤ)) ^ p - a - ((b + 1 : ℕ) : ℤ) =
        (a + b + 1) ^ p - (a + b) - 1 := by push_cast; ring
    rwa [e]

/-- **p. 146, §. 7.** From `a = 2`: `p ∣ (b + 2) ^ p − b − 2` for every `b`. -/
@[euler "E54, 146"]
theorem dvd_two_add_pow_sub (hp : p.Prime) (b : ℕ) : (p : ℤ) ∣ (2 + b) ^ p - 2 - b :=
  dvd_add_pow_sub hp (int_dvd_two_pow_sub_two hp) b

/-- `p ∣ a ^ p − a` for every natural number `a`, by the induction of §. 7 started at `a = 0`. -/
@[euler "E54, 146"]
theorem dvd_pow_sub_self (hp : p.Prime) (a : ℕ) : (p : ℤ) ∣ (a : ℤ) ^ p - a := by
  have h0 : (p : ℤ) ∣ (0 : ℤ) ^ p - 0 := by
    rw [zero_pow hp.ne_zero, sub_zero]
    exact dvd_zero _
  have := dvd_add_pow_sub hp h0 a
  rwa [zero_add, sub_sub, zero_add] at this

/-- **p. 143, the theorem proved on p. 146** (Fermat): for `p` prime, `a ^ (p−1) − 1` is divisible
by `p` unless `a` is. -/
@[euler "E54, 143"]
theorem dvd_pow_pred_sub_one (hp : p.Prime) {a : ℕ} (ha : ¬ p ∣ a) :
    (p : ℤ) ∣ (a : ℤ) ^ (p - 1) - 1 := by
  have h := dvd_pow_sub_self hp a
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.add_sub_cancel]
  rw [show (a : ℤ) ^ (q + 1) - a = a * (a ^ q - 1) by ring] at h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h
  · exact absurd (Int.natCast_dvd_natCast.mp h) ha
  · exact h

end Euler.E054
