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
# Euler, E748: a quadrilateral whose sines are in a given ratio (§§ 1–41, pp. 73–95)

Leonhard Euler, « Investigatio quadrilateri in quo singulorum angulorum sinus datam inter se teneant
rationem », Mémoires de l'académie des sciences de St.-Pétersbourg 5 (1815), pp. 73–95.

**What the pages state.** (§§ 1–17, pp. 73–83) The angles of a quadrilateral have their sines as
`a : b : c : d`. Put `sin p = ax`, …; the cosines are found as `α : β : γ : δ`, with
`α = a³ − a(bb + cc + dd) + 2bcd`, …, and
`xx = (a + b + c + d)(a + b − c − d)(a + c − b − d)(b + c − a − d)/4(ab − cd)(ac − bd)(bc − ad)`,
`yy = 1/4(ab − cd)(ac − bd)(bc − ad)`, with examples; whence `z − aav`, … are squares.
(§§ 18–19) `P`, `Q`, `R` are the sums of the squares `aa, bb, cc, dd`, of their
products two by two and three by three, and `S = abcd`. To make `z⁴ − Pz³v + Qzzvv − Rzv³ + SSv⁴` a
square, its root is put `zz − ½Pzv + Svv`, whence `(Q − ¼PP)z = (R − PS)v`; and `4Q − PP` is said to
have four simple factors. Then (§§ 20–41, pp. 84–95) four numbers, `a` the greatest and `d` the
least, `b + c > a + d`, are sought with `ab − cd`, `ac − bd`, `bc − ad` squares: two solutions, by
`v` and by `u`, with the bounds on them, examples, and the proof that the solutions agree.

**What this file proves.** The solution of §§ 1–11 is right: `A : B = α : β` (`section_5`), the
factors of §§ 8–9, every sine and cosine making `1` and the three equations of § 3 holding
(`solution`), and no other values (`section_7`). In § 7 the right side is `αα − ββ` for the printed
`ββ − αα`; the `ad − bc` of § 9 puts the sign right again (`section_7_sign`). The values of the
examples of §§ 12–14 (`section_12`, `section_13`, `section_14`), the signs of § 15, the squares of
§ 16, and the factor `4` that § 17 leaves out (`section_16`, `section_17_printed`).
In the square of the root the product `2Szzvv` was left out: the condition is `(Q − ¼PP − 2S)z = (R − PS)v` (`condition`). With this term the splitting into four
factors of p. 84 is right (`factors`), and without it it is not (`printed_false`). `R − PS` has the
factors `ad − bc`, `ac − bd`, `ab − cd` (`denominator`). Both solutions of §§ 21–32
(`first_solution`, `second_solution`, with `section_30`), the bounds of § 25 (`section_25`), the
numbers of all the examples (`examples`), and their agreement by `v = 3(a + 1) − 2u` (`same`).
In § 38 the numerator of `b` has `2vv` for the printed `vv` (`section_38`).

**Limits.** The angles in degrees of the tables of §§ 12–14 are not checked, nor that the four
angles then make four right angles. From `v : z` nothing follows but that the product is a square,
as Euler says himself at the end of § 19.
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

/-! ### §§ 1–12: the sines and cosines of the angles -/

/-- `α` of § 6. -/
def α (a b c d : ℚ) : ℚ := a ^ 3 - a * (b ^ 2 + c ^ 2 + d ^ 2) + 2 * b * c * d

/-- **pp. 75–76, §§ 4–5**: the equations I, II, III, taken with the factors `aa − bb`, `bd − ac`,
`bc − ad`, leave `αB − βA`; so `A : B = α : β`. -/
@[euler "E748, 75"]
theorem section_5 (a b c d A B C D : ℚ) :
    (a ^ 2 - b ^ 2) * (a * B + b * A + c * D + d * C) +
        (b * d - a * c) * (b * C + c * B + d * A + a * D) +
        (b * c - a * d) * (d * B + b * D + c * A + a * C) =
      α a b c d * B - α b a c d * A := by
  unfold α
  ring

/-- **p. 77, § 8**: `αb + βa = 2(ac − bd)(ad − bc)` and `αb − βa = 2(ab − cd)(aa − bb)`; the
print has `+` in the second. -/
@[euler "E748, 77"]
theorem section_8 (a b c d : ℚ) :
    α a b c d * b + α b a c d * a = 2 * (a * c - b * d) * (a * d - b * c) ∧
    α a b c d * b - α b a c d * a = 2 * (a * b - c * d) * (a ^ 2 - b ^ 2) := by
  unfold α
  constructor <;> ring

/-- **pp. 77–78, § 9**: the factors of `β + α` and `β − α`. -/
@[euler "E748, 77"]
theorem section_9 (a b c d : ℚ) :
    α b a c d + α a b c d = (b + a) * (b - a + c - d) * (b - a - c + d) ∧
    α b a c d - α a b c d = (b - a) * (b + a + c + d) * (b + a - c - d) := by
  unfold α
  constructor <;> ring

/-- The denominator `4(ab − cd)(ac − bd)(bc − ad)` of § 10. -/
def den (a b c d : ℚ) : ℚ := 4 * (a * b - c * d) * (a * c - b * d) * (b * c - a * d)

/-- **pp. 78–79, §§ 10–11**: with `xx` and `yy` of the solution and the cosines `αy, βy, γy, δy`,
every sine and cosine make `1`, and the three equations of § 3 hold. -/
@[euler "E748, 78"]
theorem solution {a b c d x y : ℚ} (h : den a b c d ≠ 0)
    (hx : x ^ 2 = (a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d) /
      den a b c d)
    (hy : y ^ 2 = 1 / den a b c d) :
    (a * x) ^ 2 + (α a b c d * y) ^ 2 = 1 ∧ (b * x) ^ 2 + (α b a c d * y) ^ 2 = 1 ∧
    (c * x) ^ 2 + (α c a b d * y) ^ 2 = 1 ∧ (d * x) ^ 2 + (α d a b c * y) ^ 2 = 1 ∧
    a * (α b a c d * y) + b * (α a b c d * y) + c * (α d a b c * y) + d * (α c a b d * y) = 0 ∧
    b * (α c a b d * y) + c * (α b a c d * y) + d * (α a b c d * y) + a * (α d a b c * y) = 0 ∧
    d * (α b a c d * y) + b * (α d a b c * y) + c * (α a b c d * y) + a * (α c a b d * y) = 0 := by
  have e : ∀ k K : ℚ, k ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) *
      (b + c - a - d)) + K ^ 2 = den a b c d → (k * x) ^ 2 + (K * y) ^ 2 = 1 := by
    intro k K hk
    rw [mul_pow, mul_pow, hx, hy, ← mul_div_assoc, mul_one_div, ← add_div, hk,
      div_self h]
  refine ⟨e _ _ ?_, e _ _ ?_, e _ _ ?_, e _ _ ?_, ?_, ?_, ?_⟩ <;> unfold α <;> try unfold den
  all_goals ring

/-- **p. 77, § 7**: and these are the only values, when `αα bb − ββ aa`, that is
`4(bb − aa)(bc − ad)(ac − bd)(ab − cd)`, is not zero. -/
@[euler "E748, 77"]
theorem section_7 {a b c d x y : ℚ} (h : den a b c d ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (h1 : (a * x) ^ 2 + (α a b c d * y) ^ 2 = 1) (h2 : (b * x) ^ 2 + (α b a c d * y) ^ 2 = 1) :
    x ^ 2 = (a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d) /
      den a b c d ∧ y ^ 2 = 1 / den a b c d := by
  have hk : α a b c d ^ 2 * b ^ 2 - α b a c d ^ 2 * a ^ 2 = (b ^ 2 - a ^ 2) * den a b c d := by
    unfold α den
    ring
  have hk0 : (b ^ 2 - a ^ 2) * den a b c d ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm hab)) h
  have ex : (α a b c d ^ 2 * b ^ 2 - α b a c d ^ 2 * a ^ 2) * x ^ 2 =
      α a b c d ^ 2 - α b a c d ^ 2 := by
    linear_combination α a b c d ^ 2 * h2 - α b a c d ^ 2 * h1
  have ey : (α a b c d ^ 2 * b ^ 2 - α b a c d ^ 2 * a ^ 2) * y ^ 2 = b ^ 2 - a ^ 2 := by
    linear_combination b ^ 2 * h1 - a ^ 2 * h2
  have hN : α a b c d ^ 2 - α b a c d ^ 2 = (b ^ 2 - a ^ 2) *
      ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) := by
    unfold α
    ring
  rw [hk] at ex ey
  constructor
  · rw [eq_div_iff h]
    refine mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hab)) ?_
    linear_combination ex + hN
  · rw [eq_div_iff h]
    refine mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hab)) ?_
    linear_combination ey

/-- **p. 77, § 7**: the right side of the equation for `xx` is `αα − ββ`, not the printed
`ββ − αα`; for `4, 3, 3, 1` the left side is `−693`. In § 9 the factor `ad − bc` of the
denominator, for the `bc − ad` that the calculation gives, puts the sign right again. -/
@[euler "E748, 77"]
theorem section_7_sign :
    (α 4 3 3 1 ^ 2 * 3 ^ 2 - α 3 4 3 1 ^ 2 * 4 ^ 2) * (11 / 180) = α 4 3 3 1 ^ 2 - α 3 4 3 1 ^ 2 ∧
    α 4 3 3 1 ^ 2 - α 3 4 3 1 ^ 2 = -693 := by
  norm_num [α]

/-- **p. 79, § 12**: for `4, 3, 3, 1`, `α, β, γ, δ = 6, −27, −27, 39`, `xx = 11/180` and
`yy = 1/1620`, that is `x = √11/6√5` and `y = ±1/18√5`. -/
@[euler "E748, 79"]
theorem section_12 : α 4 3 3 1 = 6 ∧ α 3 4 3 1 = -27 ∧ α 3 4 3 1 = -27 ∧ α 1 4 3 3 = 39 ∧
    (4 + 3 + 3 + 1) * (4 + 3 - 3 - 1) * (4 + 3 - 3 - 1) * (3 + 3 - 4 - 1) / den 4 3 3 1 = 11 / 180 ∧
    1 / den 4 3 3 1 = 1 / 1620 := by
  norm_num [α, den]

/-- **p. 80, § 13**: for `8, 7, 6, 1`, `α, β, γ, δ = −92, −268, −356, 524`,
`xx = 12·22/25·41·17` and `yy = 1/4·50·41·34`. -/
@[euler "E748, 80"]
theorem section_13 : α 8 7 6 1 = -92 ∧ α 7 8 6 1 = -268 ∧ α 6 8 7 1 = -356 ∧ α 1 8 7 6 = 524 ∧
    (8 + 7 + 6 + 1) * (8 + 7 - 6 - 1) * (8 + 6 - 7 - 1) * (7 + 6 - 8 - 1) / den 8 7 6 1 =
      12 * 22 / (25 * 41 * 17) ∧ 1 / den 8 7 6 1 = 1 / (4 * 50 * 41 * 34) := by
  norm_num [α, den]

/-- **pp. 80–81, § 14**: for `15, 14, 11, 6`, `α, β, γ, δ = −72, −624, −1176, 1584`,
`xx = 23/72²`, `yy = 1/1728²`, and the cosines `−1/24`, `−13/36`, `−49/72`, `11/12` are rational. -/
@[euler "E748, 80"]
theorem section_14 : α 15 14 11 6 = -72 ∧ α 14 15 11 6 = -624 ∧ α 11 15 14 6 = -1176 ∧
    α 6 15 14 11 = 1584 ∧
    (15 + 14 + 11 + 6) * (15 + 14 - 11 - 6) * (15 + 11 - 14 - 6) * (14 + 11 - 15 - 6) /
      den 15 14 11 6 = 23 / 72 ^ 2 ∧ 1 / den 15 14 11 6 = 1 / 1728 ^ 2 ∧
    α 15 14 11 6 / 1728 = -1 / 24 ∧ α 14 15 11 6 / 1728 = -13 / 36 ∧
    α 11 15 14 6 / 1728 = -49 / 72 ∧ α 6 15 14 11 / 1728 = 11 / 12 := by
  norm_num [α, den]

/-- **p. 82, § 15**: if `a` is the greatest, `d` the least, and `b + c > a + d`, the factors
`ab − cd`, `ac − bd`, `bc − ad` are positive, and so `yy`. -/
@[euler "E748, 81"]
theorem section_15 {a b c d : ℚ} (hb : b ≤ a) (hc : c ≤ a) (hdb : d ≤ b) (hdc : d ≤ c)
    (hd : 0 < d) (h : a + d < b + c) :
    0 < a * b - c * d ∧ 0 < a * c - b * d ∧ 0 < b * c - a * d := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **pp. 82–83, §§ 16–17**: `z − aav = αα`, and likewise for `b`, `c`, `d`; so the four
`z − aav`, … are squares. Without the factor `4` of § 16, which § 17 leaves out, they are not:
for `4, 3, 3, 1`, `z/4 − 16v = −1179`. -/
@[euler "E748, 82"]
theorem section_16 (a b c d : ℚ) :
    den a b c d - a ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) =
      α a b c d ^ 2 ∧
    den a b c d - b ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) =
      α b a c d ^ 2 ∧
    den a b c d - c ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) =
      α c a b d ^ 2 ∧
    den a b c d - d ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) =
      α d a b c ^ 2 := by
  unfold α den
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **p. 82, § 17**: the printed `z` lacks the factor `4`. -/
@[euler "E748, 82"]
theorem section_17_printed :
    den 4 3 3 1 / 4 -
      4 ^ 2 * ((4 + 3 + 3 + 1) * (4 + 3 - 3 - 1) * (4 + 3 - 3 - 1) * (3 + 3 - 4 - 1)) = -1179 := by
  norm_num [den]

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
