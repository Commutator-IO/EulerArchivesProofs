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
# Euler, E523: three squares whose sum, products by pairs and product are squares (§ 8, p. 35)

Leonhard Euler, « De tribus numeris quadratis, quorum tam summa quam summa productorum ex binis sit
quadratum », Acta academiae scientiarum Petropolitanae 1779: I (1782), pp. 30–39.

**What the page states.** The squares of `28`, `432` and `9` are without doubt the least that
satisfy the problem: their sum is `433²`, the sum of their products by pairs is `12708²`, and
their product is a square of itself.

**What this file proves.** The three squares do satisfy the problem (`example_two`), but they are
not the least. The squares of `35`, `72` and `96` have the sum `125²` and the sum of products
`8088²` (`smaller`), and these are the least of all, as to the sum: no other three have a sum up to
`125²` (`least`).

**A slip.** §§ 16 and 17, pp. 38–39: a sign is lost, and the example `468`, `37`, `1776` does not
satisfy the problem; with the right sign it is `108`, `7`, `336` (`example_four`).

**Limits.** The least is found by a search through all the cases, not by a method.
-/

namespace Euler.E523

/-- The squares of `x`, `y`, `z` satisfy the problem. -/
def Solves (x y z : ℕ) : Prop :=
  IsSquare (x ^ 2 + y ^ 2 + z ^ 2) ∧ IsSquare (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2)

/-- **p. 35**: Euler's three squares, with the roots he gives. -/
@[euler "E523, 35"]
theorem example_two : 28 ^ 2 + 432 ^ 2 + 9 ^ 2 = 433 ^ 2 ∧
    28 ^ 2 * 432 ^ 2 + 28 ^ 2 * 9 ^ 2 + 432 ^ 2 * 9 ^ 2 = 12708 ^ 2 := by
  norm_num

/-- **p. 35**: the squares of `35`, `72` and `96` do it as well, and are smaller. -/
@[euler "E523, 35"]
theorem smaller : 35 ^ 2 + 72 ^ 2 + 96 ^ 2 = 125 ^ 2 ∧
    35 ^ 2 * 72 ^ 2 + 35 ^ 2 * 96 ^ 2 + 72 ^ 2 * 96 ^ 2 = 8088 ^ 2 ∧ 125 < 433 := by
  norm_num

/-- `f` holds for all numbers below `n`. -/
def all : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && all n f

theorem all_spec {f : ℕ → Bool} : ∀ {n : ℕ}, all n f = true → ∀ k < n, f k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    rw [all, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact all_spec h.2 k hk
    · exact h.1

/-- One case of the search. The sum of the squares of `x`, `y`, `z` is to be the square of `z + d`,
so that `d` divides `xx + yy`, and the quotient `2z + d` gives `z`. -/
def ok (x y d : ℕ) : Bool :=
  !((x ^ 2 + y ^ 2) % d).beq 0 ||
    let z := ((x ^ 2 + y ^ 2) / d - d) / 2
    let p := x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2
    z.blt y || !(d * (2 * z + d)).beq (x ^ 2 + y ^ 2) || (x == 35 && y == 72 && z == 96) ||
      Nat.blt 125 (z + d) || !(p.sqrt ^ 2).beq p

theorem search : all 73 (fun a => all (90 - a) fun i => all (126 - (a + 1 + i)) fun j =>
    ok (a + 1) (a + 1 + i) (j + 1)) = true := by
  decide +kernel

/-- **p. 35**, corrected: the squares of `35`, `72` and `96` have the least sum. -/
@[euler "E523, 35"]
theorem least {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (h : Solves x y z)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 ≤ 125 ^ 2) : x = 35 ∧ y = 72 ∧ z = 96 := by
  obtain ⟨⟨s, hs1⟩, t, ht⟩ := h
  rw [← pow_two] at hs1 ht
  have hx' : x < 73 := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
  have hy' : y < 90 := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith [pow_pos hx 2])
  have hs' : s ≤ 125 := (Nat.pow_le_pow_iff_left two_ne_zero).1 (by omega)
  have hzs : z < s := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith [pow_pos hx 2])
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hzs
  have key := all_spec (all_spec (all_spec search (x - 1) (by omega)) (y - x) (by omega)) j
    (by omega)
  rw [show x - 1 + 1 = x by omega, show x + (y - x) = y by omega] at key
  have e : x ^ 2 + y ^ 2 = (j + 1) * (2 * z + (j + 1)) := by nlinarith
  have ez : ((x ^ 2 + y ^ 2) / (j + 1) - (j + 1)) / 2 = z := by
    rw [e, Nat.mul_div_cancel_left _ (by omega)]
    omega
  have e0 : (x ^ 2 + y ^ 2) % (j + 1) = 0 := by rw [e, Nat.mul_mod_right]
  have h1 : z.blt y = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
  have h2 : Nat.blt 125 (z + (j + 1)) = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
  simpa only [ok, ez, e0, ← e, ht, Nat.sqrt_eq', h1, h2, Nat.beq_refl, Bool.not_true, Bool.false_or,
    Bool.or_false, Bool.and_eq_true, beq_iff_eq, and_assoc] using key

/-- **p. 39, § 17**: the example is wrong; with the right sign, `q = −48` for `48`, it is
right. -/
@[euler "E523, 38"]
theorem example_four : ¬ Solves 468 37 1776 ∧ Solves 108 7 336 := by
  constructor
  · rintro ⟨-, r, hr⟩
    have h1 : 833940 < r := by nlinarith
    have h2 : r < 833942 := by nlinarith
    obtain rfl : r = 833941 := by omega
    norm_num at hr
  · exact ⟨⟨353, by norm_num⟩, ⟨36372, by norm_num⟩⟩

end Euler.E523
