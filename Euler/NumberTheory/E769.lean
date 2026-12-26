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
# Euler, E769: a series of values for t and u (§§ 7–11, pp. 5 and 6)

Leonhard Euler, « Solutio problematis Fermatiani de duobus numeris, quorum summa sit quadratum,
quadratorum vero summa biquadratum, ad mentem ill. Lagrange adornata », Mémoires de l'Académie
impériale des sciences de St.-Pétersbourg 10 (1826), pp. 3–6.

**What the pages state.** The values `t` and `u` go together by `t = (u ± √(2u⁴ − 1))/(1 − uu)`, and
each `u` has two values of `t`, each `t` two of `u`: `t' = 2u/(1 − uu) − t` and
`u' = 2t/(2 − tt) − u`. From `t = 3/2` come `u = −13`, `t = −113/84`, `u = 301993/1343`. P. 6: the
next values are `t'' = 2u'/(1 − u'u') − t'` and `u'' = 2t'/(2 − t't') − u'`.

**What this file proves.** The passage from `t` to `t'` and from `u` to `u'` is right (`next_t`,
`next_u`). The last value is wrong: `−239`, the root found just before, was taken for `−13`
(`last_false`); it is `−1525/1343` (`last_corrected`). The rule of p. 6 is wrong as printed
(`rule_false`): it has to be `t'' = 2u'/(1 − u'u') − t`, by `next_t`, since `t` goes with `u'` and
`t'` does not.
-/

namespace Euler.E769

/-- `t` and `u` go together: `(t(1 − uu) − u)² = 2u⁴ − 1`, freed from the factor `1 − uu`. -/
def Pair (t u : ℚ) : Prop := t ^ 2 * (1 - u ^ 2) - 2 * t * u + 1 + 2 * u ^ 2 = 0

/-- **p. 5**: what the pair does for the two formulas. -/
@[euler "E769, 5"]
theorem Pair.roots {t u : ℚ} (h : Pair t u) : (t * (1 - u ^ 2) - u) ^ 2 = 2 * u ^ 4 - 1 ∧
    (u * (2 - t ^ 2) - t) ^ 2 = t ^ 4 - 2 := by
  unfold Pair at h
  exact ⟨by linear_combination (1 - u ^ 2) * h, by linear_combination (2 - t ^ 2) * h⟩

/-- **p. 6, § 10**: the other value of `t`. -/
@[euler "E769, 6"]
theorem next_t {t u : ℚ} (h : Pair t u) (hu : 1 - u ^ 2 ≠ 0) :
    Pair (2 * u / (1 - u ^ 2) - t) u := by
  unfold Pair at *
  field_simp
  linear_combination (1 - u ^ 2) * h

/-- **p. 6, § 11**: the other value of `u`. -/
@[euler "E769, 6"]
theorem next_u {t u : ℚ} (h : Pair t u) (ht : 2 - t ^ 2 ≠ 0) :
    Pair t (2 * t / (2 - t ^ 2) - u) := by
  unfold Pair at *
  field_simp
  linear_combination (2 - t ^ 2) ^ 2 * h

/-- **p. 5, §§ 7–8**: the values up to `−113/84` are right, and `301993/1343` does not make
`2u⁴ − 1` a square. -/
@[euler "E769, 5"]
theorem last_false : Pair (3 / 2) (-13) ∧ Pair (-113 / 84) (-13) ∧
    ¬ IsSquare (2 * (301993 / 1343 : ℚ) ^ 4 - 1) := by
  refine ⟨by norm_num [Pair], by norm_num [Pair], ?_⟩
  rintro ⟨r, hr⟩
  have h : IsSquare ((2 * 301993 ^ 4 - 1343 ^ 4 : ℤ) : ℚ) := by
    refine ⟨r * 1343 ^ 2, ?_⟩
    push_cast
    linear_combination (1343 ^ 4 : ℚ) * hr
  rw [Rat.isSquare_intCast_iff] at h
  obtain ⟨k, hk⟩ := h
  have h1 : (128975954503 : ℤ) < |k| :=
    lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rw [sq_abs]; nlinarith)
  have h2 : |k| < 128975954505 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [sq_abs]; nlinarith)
  have h3 : |k| = 128975954504 := by omega
  rw [← abs_mul_abs_self, h3] at hk
  norm_num at hk

/-- **p. 5, § 8**, corrected. -/
@[euler "E769, 5"]
theorem last_corrected : Pair (-113 / 84) (-1525 / 1343) ∧
    2 * (-113 / 84 : ℚ) / (2 - (-113 / 84) ^ 2) - -13 = -1525 / 1343 := by
  constructor <;> norm_num [Pair]

/-- **p. 6, § 11**: from `t = −113/84`, `u = −13` come `t' = 3/2`, `u' = −1525/1343`. The rule as
printed gives a number that does not go with `u'`; with `t` in place of `t'` it is right. -/
@[euler "E769, 6"]
theorem rule_false :
    2 * (-13 : ℚ) / (1 - (-13) ^ 2) - -113 / 84 = 3 / 2 ∧
    ¬ Pair (2 * (-1525 / 1343) / (1 - (-1525 / 1343) ^ 2) - 3 / 2) (-1525 / 1343) ∧
    Pair (2 * (-1525 / 1343) / (1 - (-1525 / 1343) ^ 2) - -113 / 84) (-1525 / 1343) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Pair]

end Euler.E769
