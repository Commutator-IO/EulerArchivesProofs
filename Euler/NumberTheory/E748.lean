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
# Euler, E748: a product of four formulas made a square, and a Diophantine problem (§§ 18–41)

Leonhard Euler, « Investigatio quadrilateri in quo singulorum angulorum sinus datam inter se teneant
rationem », Mémoires de l'académie des sciences de St.-Pétersbourg 5 (1815), pp. 73–95.

**What the pages state.** `P`, `Q`, `R` are the sums of the squares `aa, bb, cc, dd`, of their
products two by two and three by three, and `S = abcd`. To make `z⁴ − Pz³v + Qzzvv − Rzv³ + SSv⁴` a
square, its root is put `zz − ½Pzv + Svv`, whence `(Q − ¼PP)z = (R − PS)v`; and `4Q − PP` is said to
have four simple factors. Then (§§ 20–41, pp. 84–95) four numbers, `a` the greatest and `d` the
least, `b + c > a + d`, are sought with `ab − cd`, `ac − bd`, `bc − ad` squares: two solutions, by
`v` and by `u`, with the bounds on them, examples, and the proof that the solutions agree.

**What this file proves.** In the square of the root the product `2Szzvv` was left out: the
condition is `(Q − ¼PP − 2S)z = (R − PS)v` (`condition`). With this term the splitting into four
factors of p. 84 is right (`factors`), and without it it is not (`printed_false`). `R − PS` has the
factors `ad − bc`, `ac − bd`, `ab − cd` (`denominator`). Both solutions of §§ 21–32
(`first_solution`, `second_solution`, with `section_30`), the bounds of § 25 (`section_25`), the
numbers of all the examples (`examples`), and their agreement by `v = 3(a + 1) − 2u` (`same`).
In § 38 the numerator of `b` has `2vv` for the printed `vv` (`section_38`).

**Limits.** None for these sections. From `v : z` nothing follows but that the product is a
square, as Euler says himself at the end of § 19; the quadrilateral of §§ 1–17 is not treated.
-/

namespace Euler.E748

/-- **p. 83, § 18**, corrected, after division by `zzv²`-terms that agree. -/
@[euler "E748, 83"]
theorem condition {P Q R S v z : ℚ} (hv : v ≠ 0) (hz : z ≠ 0) :
    z ^ 4 - P * z ^ 3 * v + Q * z ^ 2 * v ^ 2 - R * z * v ^ 3 + S ^ 2 * v ^ 4 =
      (z ^ 2 - 1 / 2 * P * z * v + S * v ^ 2) ^ 2 ↔
    (Q - 1 / 4 * P ^ 2 - 2 * S) * z = (R - P * S) * v := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := (Q - 1 / 4 * P ^ 2 - 2 * S) * z)]
  rw [show z ^ 4 - P * z ^ 3 * v + Q * z ^ 2 * v ^ 2 - R * z * v ^ 3 + S ^ 2 * v ^ 4 -
      (z ^ 2 - 1 / 2 * P * z * v + S * v ^ 2) ^ 2 =
      z * v ^ 2 * ((Q - 1 / 4 * P ^ 2 - 2 * S) * z - (R - P * S) * v) by ring]
  simp [hv, hz]

/-- **p. 84, § 19**: the four factors, with the term that was left out. -/
@[euler "E748, 83"]
theorem factors (a b c d : ℚ) :
    4 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 +
      c ^ 2 * d ^ 2) - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 8 * (a * b * c * d) =
    (a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d) := by
  ring

/-- **p. 84, § 19**: `a = b = c = d = 1`, where the factors are `0` and `4Q − PP` is `8`. -/
@[euler "E748, 83"]
theorem printed_false : (4 * (1 + 1 + 1 + 1 + 1 + 1) - (1 + 1 + 1 + 1) ^ 2 : ℚ) = 8 ∧
    ((1 + 1 + 1 + 1) * (1 + 1 - 1 - 1) * (1 + 1 - 1 - 1) * (1 + 1 - 1 - 1) : ℚ) = 0 := by
  norm_num

/-- **p. 84, § 19**: the factors of `R − PS`. -/
@[euler "E748, 83"]
theorem denominator (a b c d : ℚ) :
    a ^ 2 * b ^ 2 * c ^ 2 + a ^ 2 * b ^ 2 * d ^ 2 + a ^ 2 * c ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 * d ^ 2 -
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (a * b * c * d) =
    -((a * b - c * d) * (a * c - b * d) * (a * d - b * c)) := by
  ring

/-! ### §§ 20–41: `ab − cd`, `ac − bd`, `bc − ad` made squares -/

/-- `b` of the first solution (§ 23). -/
def b₁ (a d v : ℚ) : ℚ := ((a + d) ^ 2 + 2 * (a - d) * v + v ^ 2) / (4 * (a - d))
/-- `c` of the first solution (§ 23). -/
def c₁ (a d v : ℚ) : ℚ := ((a + d) ^ 2 - 2 * (a - d) * v + v ^ 2) / (4 * (a - d))

/-- **pp. 84–86, §§ 21–24**: with `b`, `c` from `v`, the three formulas are the squares of
`x = (a + d + v)/2`, `y = (a + d − v)/2` and `(aa − 6ad + dd − vv)/4(a − d)`. -/
@[euler "E748, 85"]
theorem first_solution {a d : ℚ} (h : a ≠ d) (v : ℚ) :
    a * b₁ a d v - c₁ a d v * d = ((a + d + v) / 2) ^ 2 ∧
    a * c₁ a d v - b₁ a d v * d = ((a + d - v) / 2) ^ 2 ∧
    b₁ a d v * c₁ a d v - a * d = ((a ^ 2 - 6 * a * d + d ^ 2 - v ^ 2) / (4 * (a - d))) ^ 2 := by
  have h' : a - d ≠ 0 := sub_ne_zero.2 h
  unfold b₁ c₁
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **p. 86, § 25**: the conditions `b + c > a + d` and `b < a`, `c < a`, for `a > d`. -/
@[euler "E748, 86"]
theorem section_25 {a d : ℚ} (h : d < a) (v : ℚ) :
    (a + d < b₁ a d v + c₁ a d v ↔ a ^ 2 - 2 * a * d - 3 * d ^ 2 < v ^ 2) ∧
    (b₁ a d v < a ↔ (a - d + v) ^ 2 < 4 * a * (a - 2 * d)) ∧
    (c₁ a d v < a ↔ (a - d - v) ^ 2 < 4 * a * (a - 2 * d)) := by
  have h' : 0 < 4 * (a - d) := by linarith
  unfold b₁ c₁
  refine ⟨?_, ?_, ?_⟩
  · rw [← add_div, lt_div_iff₀ h']
    constructor <;> intro k <;> nlinarith
  · rw [div_lt_iff₀ h']
    constructor <;> intro k <;> nlinarith
  · rw [div_lt_iff₀ h']
    constructor <;> intro k <;> nlinarith

/-- The three formulas are squares and the order of the page holds: `a` greatest, `d` least,
`b + c > a + d`. -/
def Good (a b c d : ℕ) : Prop :=
  IsSquare (a * b - c * d) ∧ IsSquare (a * c - b * d) ∧ IsSquare (b * c - a * d) ∧
    b < a ∧ c < a ∧ d < b ∧ d < c ∧ a + d < b + c

instance (a b c d : ℕ) : Decidable (Good a b c d) := by unfold Good; infer_instance

/-- **pp. 87–88, §§ 26–28, and pp. 93–94, §§ 37–39**: the numbers of the examples. -/
@[euler "E748, 87"]
theorem examples : Good 24 21 13 8 ∧ Good 96 73 57 32 ∧ Good 15 14 11 6 ∧ Good 240 209 185 96 ∧
    Good 192 185 65 48 ∧ Good 24 13 21 8 := by
  decide +kernel

/-- **p. 89, § 30**: `(a + 1)⁴(4aa + 17a + 4) − a(aa − 1)²` is the square of
`2(a + 1)(aa + 3a + 1)`. -/
@[euler "E748, 89"]
theorem section_30 (a : ℚ) :
    (a + 1) ^ 4 * (4 * a ^ 2 + 17 * a + 4) - a * (a ^ 2 - 1) ^ 2 =
      (2 * (a + 1) * (a ^ 2 + 3 * a + 1)) ^ 2 := by
  ring

/-- `b` of the second solution (§ 32), `d = 1`. -/
def b₂ (a u : ℚ) : ℚ := ((4 * a + 1) * (a + 1) - (4 * a + 2) * u + u ^ 2) / (a - 1)
/-- `c` of the second solution (§ 32), `d = 1`. -/
def c₂ (a u : ℚ) : ℚ := ((a + 4) * (a + 1) - (2 * a + 4) * u + u ^ 2) / (a - 1)

/-- **pp. 89–90, §§ 31–32**: with `x = 2(a + 1) − u`, `y = a + 1 − u`, the formula `bc − a` is of
itself the square of `(2(aa + 3a + 1) − 3(a + 1)u + uu)/(a − 1)`. -/
@[euler "E748, 90"]
theorem second_solution {a : ℚ} (h : a ≠ 1) (u : ℚ) :
    a * b₂ a u - c₂ a u = (2 * (a + 1) - u) ^ 2 ∧ a * c₂ a u - b₂ a u = (a + 1 - u) ^ 2 ∧
    b₂ a u * c₂ a u - a = ((2 * (a ^ 2 + 3 * a + 1) - 3 * (a + 1) * u + u ^ 2) / (a - 1)) ^ 2 := by
  have h' : a - 1 ≠ 0 := sub_ne_zero.2 h
  unfold b₂ c₂
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **pp. 94–95, §§ 40–41**: the two solutions are one, by `v = 3(a + 1) − 2u`. -/
@[euler "E748, 95"]
theorem same {a : ℚ} (h : a ≠ 1) (u : ℚ) :
    b₁ a 1 (3 * (a + 1) - 2 * u) = b₂ a u ∧ c₁ a 1 (3 * (a + 1) - 2 * u) = c₂ a u := by
  have h' : a - 1 ≠ 0 := sub_ne_zero.2 h
  unfold b₁ c₁ b₂ c₂
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- **p. 93, § 38**: for `a = 5/2` the numerator of `b` has `2vv`, not the printed `vv`; with `vv`
the value `v = 5` would give `b = −6`, not the `7/3` of the page. -/
@[euler "E748, 93"]
theorem section_38 (u : ℚ) :
    b₂ (5 / 2) u = (77 - 24 * u + 2 * u ^ 2) / 3 ∧ b₂ (5 / 2) 5 = 7 / 3 ∧
      (77 - 24 * 5 + 5 ^ 2 : ℚ) / 3 = -6 := by
  unfold b₂
  refine ⟨?_, by norm_num, by norm_num⟩
  field_simp
  ring

end Euler.E748
