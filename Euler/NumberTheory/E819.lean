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
# Euler, E819: when are the three roots of a cubic rational? (pp. 504–505)

« Continuatio fragmentorum ex adversariis mathematicis depromtorum », Opera postuma 1 (1862),
fragment 105, headed with the name of Lexell.

**What the pages state.** For the equation `x³ = 3fx + 2g`, all three roots are rational whenever
`(f³ − gg)/3` is a square; the general equation `z³ + Pz² + Qz + R = 0` is brought to this form.
No factor `5`, `11`, `17`, … can enter `f` then.

**What this file proves.** The condition is necessary (`necessary`), as the page shows. It is not
sufficient (`not_sufficient`): for `x³ = 3x − 1`, `(f³ − gg)/3 = 1/4` and there is no rational root.
What holds is that, when the condition is met, one rational root brings the two others with it
(`all_or_none`). The remark on the factors of `f` fails as well (`factor_5`): `x³ = 975x − 8750` has
`f = 325 = 5·5·13` and the roots `10`, `25`, `−35`.

**Limits.** The words may be those of the pupil who kept the notebook.
-/

namespace Euler.E819

/-- **p. 505**: if `a`, `b` and `−a − b` are the roots, `(f³ − gg)/3` is a square. -/
@[euler "E819, 505"]
theorem necessary {f g a b : ℚ}
    (h : ∀ x : ℚ, x ^ 3 - 3 * f * x - 2 * g = (x - a) * (x - b) * (x + a + b)) :
    (f ^ 3 - g ^ 2) / 3 = ((a - b) * (2 * a + b) * (a + 2 * b) / 18) ^ 2 := by
  have h0 := h 0
  have h1 := h 1
  have hg : g = -(a * b * (a + b)) / 2 := by linear_combination -h0 / 2
  have hf : f = (a ^ 2 + a * b + b ^ 2) / 3 := by linear_combination (h0 - h1) / 3
  rw [hf, hg]
  ring

/-- **p. 504** does not hold: for `x³ = 3x − 1` the condition is met, and no root is rational. -/
@[euler "E819, 504"]
theorem not_sufficient : ((1 : ℚ) ^ 3 - (-1 / 2) ^ 2) / 3 = (1 / 2) ^ 2 ∧
    ∀ x : ℚ, x ^ 3 ≠ 3 * 1 * x + 2 * (-1 / 2) := by
  refine ⟨by norm_num, fun x h ↦ ?_⟩
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have e : (x.num : ℚ) ^ 3 = 3 * x.num * x.den ^ 2 - x.den ^ 3 := by
    have : x = x.num / x.den := (Rat.num_div_den x).symm
    rw [this] at h
    field_simp at h
    linear_combination h
  have e' : x.num ^ 3 = 3 * x.num * (x.den : ℤ) ^ 2 - (x.den : ℤ) ^ 3 := by exact_mod_cast e
  have key : ∀ a b : ZMod 2, a ^ 3 = 3 * a * b ^ 2 - b ^ 3 → a = 0 ∧ b = 0 := by decide
  have h1 := congrArg (Int.cast : ℤ → ZMod 2) e'
  push_cast at h1
  obtain ⟨h2, h3⟩ := key _ _ h1
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  have h5 := (ZMod.natCast_eq_zero_iff _ 2).1 h3
  have h6 := x.reduced
  have h7 : 2 ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd (by omega) h5
  rw [h6] at h7
  omega

/-- **p. 504, put right**: if `(f³ − gg)/3` is a square and one root is rational, all are. -/
@[euler "E819, 504"]
theorem all_or_none {f g v a : ℚ} (h : (f ^ 3 - g ^ 2) / 3 = v ^ 2)
    (ha : a ^ 3 = 3 * f * a + 2 * g) :
    ∃ b c, ∀ x : ℚ, x ^ 3 - 3 * f * x - 2 * g = (x - a) * (x - b) * (x - c) := by
  have hg : g = (a ^ 3 - 3 * f * a) / 2 := by linear_combination -ha / 2
  subst hg
  by_cases h0 : a ^ 2 = f
  · subst h0
    exact ⟨a, -2 * a, fun x ↦ by ring⟩
  have h1 : a ^ 2 - f ≠ 0 := sub_ne_zero.2 h0
  obtain ⟨w, hw⟩ : ∃ w, w = 6 * v / (a ^ 2 - f) := ⟨_, rfl⟩
  have h2 : w * (a ^ 2 - f) = 6 * v := by rw [hw]; field_simp
  have h3 : w ^ 2 = 3 * (4 * f - a ^ 2) := by
    refine mul_right_cancel₀ (pow_ne_zero 2 h1) ?_
    linear_combination (w * (a ^ 2 - f) + 6 * v) * h2 - 36 * h
  exact ⟨(-a + w) / 2, (-a - w) / 2, fun x ↦ by linear_combination (x - a) / 4 * h3⟩

/-- **p. 505, Observatio I** does not hold: `5` divides `f = 325`, and the roots are rational. -/
@[euler "E819, 505"]
theorem factor_5 (x : ℚ) : x ^ 3 - 3 * 325 * x - 2 * (-4375) = (x - 10) * (x - 25) * (x + 35) := by
  ring

end Euler.E819
