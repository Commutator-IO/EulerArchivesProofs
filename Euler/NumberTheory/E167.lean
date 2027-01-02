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
# Euler, E167: the right triangle of Fermat (§§ 11 and 16, pp. 54 and 57)

Leonhard Euler, « Solutio problematis difficillimi a Fermatio propositi », Novi Commentarii
academiae scientiarum Petropolitanae 2 (1751), pp. 49–67.

**What the pages state.** A right triangle is wanted, each of whose legs less the area is a square.
P. 53: with `q = cc + dd`, `r = 2cd`, `p = (cc + dd)(cc − dd)/(2cd)` and `x = pp`, `y = 2qq − rr`,
`z = x + y(p − q)²/rr`, the legs `2x/z`, `y/z` give the triangle; `c = 2`, `d = 1` give `144/89` and
`4352/(25·89)`. P. 54: with `d = 1`, `r = (cc + 1)²`, `q = 2c(cc + 1)`, the number `y = 2qq − rr` is
positive as soon as `c > 1`. P. 57: `x = 576`, `y = 2·7·41·17²`, `z = 90983/2` give the triangle
`2x/z`, `y/z`.

**What this file proves.** For `c > 1`, `y` is positive exactly when `c < 1 + √2` (`page_54`); for
`c = 3` it is negative (`three`). P. 57: `313` has not been squared; the right `z` is `28118255/2`,
which does give a triangle, and `90983/2` does not (`page_57`). The first solution of § 8, with
`d = 1` in whole numbers (`p = (cc + 1)(cc − 1)`, `q = 2c(cc + 1)`, `r = 4cc`), gives a triangle for
every rational `c > 1` (`section_8`): the hypotenuse is `(2pp + rr)/z`, the first leg less the area
is `((2qx − py)/(rz))²` and the second `(y(p − q)/(rz))²`; `c = 2` is the example of § 9
(`section_9`). The second leg is at most `16/c`, so the triangles are all different as `c` grows and
the problem has infinitely many solutions (`infinite_triangle`).

**Limits.** The second and third solutions (§§ 11–16) and the general method of §§ 17 ff. are not
shown to give infinitely many triangles; infinitely many come already from the first solution.
-/

namespace Euler.E167

/-- **p. 54, § 11**, corrected: for which `c` the number `y` is positive. -/
@[euler "E167, 54"]
theorem page_54 {c : ℝ} (hc : 1 < c) :
    0 < 2 * (2 * c * (c ^ 2 + 1)) ^ 2 - ((c ^ 2 + 1) ^ 2) ^ 2 ↔ c < 1 + √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have e : 2 * (2 * c * (c ^ 2 + 1)) ^ 2 - ((c ^ 2 + 1) ^ 2) ^ 2 =
      ((c ^ 2 + 1) ^ 2 * (2 * √2 * c + (c ^ 2 + 1)) * (c - √2 + 1)) * (1 + √2 - c) := by
    linear_combination ((c ^ 2 + 1) ^ 2 * (-4 * c ^ 2 + (2 * √2 * c + (c ^ 2 + 1)))) * h2
  have hp : 0 < (c ^ 2 + 1) ^ 2 * (2 * √2 * c + (c ^ 2 + 1)) * (c - √2 + 1) := by
    have : √2 < 2 := by nlinarith
    have : 0 < c - √2 + 1 := by linarith
    positivity
  rw [e, mul_pos_iff_of_pos_left hp, sub_pos]

/-- **p. 54, § 11**: `c = 3`, where after division by `4` one has `r = 25`, `q = 15`. -/
@[euler "E167, 54"]
theorem three : (2 * (2 * 3 * (3 ^ 2 + 1)) ^ 2 - ((3 ^ 2 + 1) ^ 2) ^ 2 : ℤ) = 4 ^ 2 * -175 ∧
    (2 * 15 ^ 2 - 25 ^ 2 : ℤ) = -175 := by
  norm_num

/-- **p. 57, § 16**: the two legs `2x/z`, `y/z`, the area `xy/zz` and the hypotenuse. With the `z`
of the page the first leg less the area is negative. -/
@[euler "E167, 57"]
theorem page_57 :
    let x : ℚ := 576
    let y : ℚ := 2 * 7 * 41 * 17 ^ 2
    let z : ℚ := x + y * (-24 - 289) ^ 2 / (-34) ^ 2
    z = 28118255 / 2 ∧ x + y * 313 / (-34) ^ 2 = 90983 / 2 ∧
    IsSquare ((2 * x / z) ^ 2 + (y / z) ^ 2) ∧
    IsSquare (2 * x / z - x * y / z ^ 2) ∧ IsSquare (y / z - x * y / z ^ 2) ∧
    2 * x / (90983 / 2) - x * y / (90983 / 2) ^ 2 < 0 := by
  refine ⟨by norm_num, by norm_num, ⟨165890 / (28118255 / 2), by norm_num⟩,
    ⟨253776 / 28118255, by norm_num⟩, ⟨3054254 / 28118255, by norm_num⟩, by norm_num⟩

/-! ### Infinitely many triangles: the first solution, § 8, with `d = 1` -/

/-- **§ 3**: the two legs `a`, `b` of a right triangle in rational numbers, with the area
`ab/2`: the legs are positive, the hypotenuse is rational and each leg less the area is a
square. -/
def Triangle (a b : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ IsSquare (a ^ 2 + b ^ 2) ∧ IsSquare (a - a * b / 2) ∧ IsSquare (b - a * b / 2)

/-- § 8 with `d = 1`: `p = (cc + 1)(cc − 1)`. -/
def pOf (c : ℚ) : ℚ := (c ^ 2 + 1) * (c ^ 2 - 1)

/-- § 8 with `d = 1`: `q = 2c(cc + 1)`. -/
def qOf (c : ℚ) : ℚ := 2 * c * (c ^ 2 + 1)

/-- § 8 with `d = 1`: `r = 4cc`. -/
def rOf (c : ℚ) : ℚ := 4 * c ^ 2

/-- § 6: `x = pp`. -/
def xOf (c : ℚ) : ℚ := pOf c ^ 2

/-- § 6: `y = 2qq − rr`. -/
def yOf (c : ℚ) : ℚ := 2 * qOf c ^ 2 - rOf c ^ 2

/-- § 6: `z = pp + (2qq − rr)(p − q)²/rr`. -/
def zOf (c : ℚ) : ℚ := xOf c + yOf c * (pOf c - qOf c) ^ 2 / rOf c ^ 2

lemma yOf_eq (c : ℚ) : yOf c = 8 * c ^ 2 * (c ^ 4 + 1) := by
  simp only [yOf, qOf, rOf]; ring

lemma xOf_pos {c : ℚ} (hc : 1 < c) : 0 < xOf c := by
  have : 0 < pOf c := by
    have : 0 < c ^ 2 - 1 := by nlinarith
    unfold pOf; positivity
  unfold xOf; positivity

lemma yOf_pos {c : ℚ} (hc : 1 < c) : 0 < yOf c := by
  rw [yOf_eq]; have : 0 < c := by linarith
  positivity

lemma x_le_zOf {c : ℚ} (hc : 1 < c) : xOf c ≤ zOf c := by
  unfold zOf
  have := (yOf_pos hc).le
  have : 0 ≤ yOf c * (pOf c - qOf c) ^ 2 / rOf c ^ 2 := by positivity
  linarith

/-- **§§ 8–9**: for every `c > 1` (and `d = 1`) the first solution gives a triangle: the legs
`2x/z`, `y/z`, the hypotenuse `(2pp + rr)/z`, the first leg less the area `((2qx − py)/(rz))²`,
the second `(y(p − q)/(rz))²`. -/
@[euler "E167, 53"]
theorem section_8 {c : ℚ} (hc : 1 < c) : Triangle (2 * xOf c / zOf c) (yOf c / zOf c) := by
  have hz : 0 < zOf c := lt_of_lt_of_le (xOf_pos hc) (x_le_zOf hc)
  have hr : rOf c ≠ 0 := by
    have : 0 < c := by linarith
    unfold rOf; positivity
  refine ⟨div_pos (by linarith [xOf_pos hc]) hz, div_pos (yOf_pos hc) hz,
    ⟨(2 * pOf c ^ 2 + rOf c ^ 2) / zOf c, ?_⟩,
    ⟨(2 * qOf c * xOf c - pOf c * yOf c) / (rOf c * zOf c), ?_⟩,
    ⟨yOf c * (pOf c - qOf c) / (rOf c * zOf c), ?_⟩⟩
  · field_simp
    simp only [xOf, yOf, pOf, qOf, rOf]; ring
  · field_simp
    simp only [zOf, xOf, yOf, pOf, qOf, rOf]
    field_simp
    ring
  · field_simp
    simp only [zOf, xOf, yOf, pOf, qOf, rOf]
    field_simp
    ring

/-- **§ 9**: with `c = 2` these are the legs `144/89` and `4352/(25·89)` of the example. -/
@[euler "E167, 53"]
theorem section_9 : 2 * xOf 2 / zOf 2 = 144 / 89 ∧ yOf 2 / zOf 2 = 4352 / (25 * 89) := by
  simp only [xOf, yOf, zOf, pOf, qOf, rOf]; norm_num

/-- The second leg is at most `16/c`: its inverse `z/y` is at least `x/y ≥ c/16`. -/
lemma le_inv_leg {c : ℚ} (hc : 2 ≤ c) : c / 16 ≤ 1 / (yOf c / zOf c) := by
  have hx := xOf_pos (by linarith : (1 : ℚ) < c)
  have hy := yOf_pos (by linarith : (1 : ℚ) < c)
  have hxz := x_le_zOf (by linarith : (1 : ℚ) < c)
  rw [one_div_div, div_le_div_iff₀ (by norm_num) hy]
  have : c * yOf c ≤ 16 * xOf c := by
    rw [yOf_eq, xOf, pOf]
    have h2 : 4 ≤ c ^ 2 := by nlinarith
    have h4 : 16 ≤ c ^ 4 := by nlinarith
    have h7 : 2 * c ^ 7 ≤ c ^ 8 := by
      have : 0 ≤ c ^ 7 := by positivity
      nlinarith
    nlinarith
  nlinarith

/-- **§§ 8–9**: the problem has infinitely many solutions; the first solution already gives
infinitely many triangles, one for each `c > 1`. -/
@[euler "E167, 53"]
theorem infinite_triangle : Set.Infinite {t : ℚ × ℚ | Triangle t.1 t.2} := by
  intro hfin
  obtain ⟨M, hM⟩ := (hfin.image fun t : ℚ × ℚ => 1 / t.2).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * M)
  have hc : (2 : ℚ) ≤ n + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
  have h1 := hM ⟨(2 * xOf (n + 2) / zOf (n + 2), yOf (n + 2) / zOf (n + 2)),
    section_8 (by linarith), rfl⟩
  have h2 := le_inv_leg hc
  simp only at h1
  linarith

end Euler.E167
