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
# Euler, E427: the ratios a : c in a Diophantine problem (§§ 20–28, pp. 35–39)

Leonhard Euler, « Problematis cuiusdam Diophantei evolutio », Novi Commentarii academiae scientiarum
Petropolitanae 17 (1773), pp. 24–63.

**What the pages state.** For which ratios `a : c` can `ac(xx + yy) + xy(aa + cc) + 2acxy` be made
a square? Euler excludes (§ 24) those for which `aa + cc` has a prime divisor `8n + 5`, or
`aa + 4ac + cc` one of the form `24n + 13` or `24n + 23`. He lists 49 ratios that are left, says
that all others would be tried in vain, and hardly doubts that all these succeed.

**What this file proves.** The rule excludes too much: `4 : 3`, `8 : 3`, `12 : 5` and `24 : 7`,
all in the list, break it and succeed (`rule_too_strict`). The list lacks seven ratios that
succeed (`missing`), and has four that do not, `20 : 1`, `24 : 5`, `27 : 20` and `28 : 25`
(`in_vain`).

**Limits.** That every ratio succeeds which the rule leaves, a prime in an even power being
admitted, is not decided here. The last fraction of the list is hard to read and is left out.
-/

namespace Euler.E427

/-- The expression to be made a square. -/
@[euler "E427, 35"]
def E (a c x y : ℤ) : ℤ := a * c * (x ^ 2 + y ^ 2) + x * y * (a ^ 2 + c ^ 2) + 2 * a * c * x * y

/-- The ratio `a : c` succeeds: there are `x` and `y`, prime to each other, that give a square. -/
@[euler "E427, 35"]
def Succeeds (a c : ℤ) : Prop := ∃ x y z : ℤ, IsCoprime x y ∧ E a c x y = z ^ 2

/-- **§ 24**: four ratios that the rule excludes, by the divisors `5`, `13`, `13` and `5`, and that
succeed. They stand in Euler's list. -/
@[euler "E427, 36, 37"]
theorem rule_too_strict : (5 ∣ (4 : ℤ) ^ 2 + 3 ^ 2 ∧ Succeeds 4 3) ∧
    (13 ∣ (8 : ℤ) ^ 2 + 4 * 8 * 3 + 3 ^ 2 ∧ Succeeds 8 3) ∧
    (13 ∣ (12 : ℤ) ^ 2 + 5 ^ 2 ∧ Succeeds 12 5) ∧ (5 ∣ (24 : ℤ) ^ 2 + 7 ^ 2 ∧ Succeeds 24 7) := by
  refine ⟨⟨by norm_num, 1, 4, 20, ?_, by norm_num [E]⟩,
    ⟨by norm_num, 1, 1, 13, ?_, by norm_num [E]⟩,
    ⟨by norm_num, 5, 8, 130, ?_, by norm_num [E]⟩, ⟨by norm_num, 12, 13, 450, ?_, by norm_num [E]⟩⟩
  all_goals norm_num

/-- **§ 26**: seven ratios that are not in the list and succeed. -/
@[euler "E427, 37, 38"]
theorem missing : Succeeds 8 5 ∧ Succeeds 13 8 ∧ Succeeds 23 12 ∧ Succeeds 29 4 ∧
    Succeeds 29 16 ∧ Succeeds 29 20 ∧ Succeeds 29 21 := by
  refine ⟨⟨5, 12, 130, ?_, by norm_num [E]⟩, ⟨5, 8, 164, ?_, by norm_num [E]⟩,
    ⟨1, 25, 451, ?_, by norm_num [E]⟩, ⟨5, 16, 346, ?_, by norm_num [E]⟩,
    ⟨16, 175, 4472, ?_, by norm_num [E]⟩, ⟨1, 9, 263, ?_, by norm_num [E]⟩,
    ⟨20, 33, 1599, ?_, by norm_num [E]⟩⟩
  all_goals norm_num

/-- A ratio is tried in vain if `aa + 4ac + cc = pm`, where the prime `p` does not divide `6m` and
`6zz + (a − c)²ss` is not divisible by `p` unless `z` and `s` are. -/
theorem vain {p : ℕ} (hp : p.Prime) {a c m : ℤ} (hm : a ^ 2 + 4 * a * c + c ^ 2 = p * m)
    (h6 : ¬ (p : ℤ) ∣ m * 6)
    (h : ∀ z s : ZMod p, 6 * z ^ 2 + ((a - c : ℤ) : ZMod p) ^ 2 * s ^ 2 = 0 → z = 0 ∧ s = 0) :
    ¬ Succeeds a c := by
  rintro ⟨x, y, z, hxy, hz⟩
  have hp' := Nat.prime_iff_prime_int.1 hp
  have e : p * (m * (x ^ 2 + 4 * x * y + y ^ 2)) = 6 * z ^ 2 + (a - c) ^ 2 * (x - y) ^ 2 := by
    rw [E] at hz
    linear_combination 6 * hz - (x ^ 2 + 4 * x * y + y ^ 2) * hm
  have e' : (6 : ZMod p) * (z : ZMod p) ^ 2 +
      ((a - c : ℤ) : ZMod p) ^ 2 * ((x - y : ℤ) : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Dvd.intro _ e)
    push_cast at this ⊢
    exact this
  obtain ⟨h1, h2⟩ := h _ _ e'
  obtain ⟨u, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h2
  have e2 : m * (x ^ 2 + 4 * x * y + y ^ 2) = p * (6 * u ^ 2 + (a - c) ^ 2 * v ^ 2) := by
    refine mul_left_cancel₀ hp'.ne_zero ?_
    rw [e, hv]
    ring
  have h3 : (p : ℤ) ∣ m * 6 * y ^ 2 := by
    refine ⟨6 * u ^ 2 + (a - c) ^ 2 * v ^ 2 - m * v * (x + 5 * y), ?_⟩
    linear_combination e2 - m * (x + 5 * y) * hv
  have h4 : (p : ℤ) ∣ y := hp'.dvd_of_dvd_pow ((hp'.dvd_mul.1 h3).resolve_left h6)
  have h5 : (p : ℤ) ∣ x := by
    rw [show x = x - y + y by ring, hv]
    exact dvd_add (dvd_mul_right _ _) h4
  exact hp'.not_isUnit (hxy.isUnit_of_dvd' h5 h4)

/-- **§§ 26 and 28**: four ratios of the list that are tried in vain. -/
@[euler "E427, 37, 38"]
theorem in_vain : ¬ Succeeds 20 1 ∧ ¬ Succeeds 24 5 ∧ ¬ Succeeds 27 20 ∧ ¬ Succeeds 28 25 := by
  refine ⟨vain (p := 13) (m := 37) (by norm_num) (by norm_num) (by norm_num) ?_,
    vain (p := 23) (m := 47) (by norm_num) (by norm_num) (by norm_num) ?_,
    vain (p := 13) (m := 253) (by norm_num) (by norm_num) (by norm_num) ?_,
    vain (p := 23) (m := 183) (by norm_num) (by norm_num) (by norm_num) ?_⟩
  all_goals decide +kernel

end Euler.E427
