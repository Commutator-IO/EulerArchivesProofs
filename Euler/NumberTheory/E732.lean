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
# Euler, E732: triangles with three rational medians (§§ 3–10, pp. 11–14)

Leonhard Euler, « Solutio facilior problematis Diophantei circa triangulum, in quo rectae ex angulis
latera opposita bisecantes rationaliter exprimantur », Mémoires de l'Académie impériale des
sciences de St.-Pétersbourg 2 (1810), pp. 10–16.

**What the pages state.** The sides being `2a`, `2b`, `2c`, one asks for `2bb + 2cc − aa`,
`2cc + 2aa − bb`, `2aa + 2bb − cc` to be squares. The letters `f` and `g` are entirely
arbitrary; from them come `m = (5gg − ff)/4gg`, `n = (5ff − 9gg)/4ff`, `p = 4(m + n)`,
`q = (m − n)² − 4`, the sides and the medians.

**What this file proves.** The formulas always give the three squares (`squares`). But `f` and `g`
are not arbitrary: for `f = 2`, `g = 3` the sides are as `6101`, `3985`, `1926`, signs apart,
and two sides are together less than the third (`no_triangle`).

Which ratios `f : g` give a triangle: those with
`(ff − 9gg)(ff − gg)((ff − 3gg)² − 16ffgg) > 0` (`triangle_iff`, by Heron's product `heron`),
that is `|f/g|` below `√7 − 2`, between `1` and `3`, or above `√7 + 2`; `f = 1`, `g = 2` is one
(`triangle_one_two`).

**Limits.** None for these sections.
-/

namespace Euler.E732

/-- The letter `m` of § 7. -/
def m (f g : ℚ) : ℚ := (5 * g ^ 2 - f ^ 2) / (4 * g ^ 2)
/-- The letter `n` of § 7. -/
def n (f g : ℚ) : ℚ := (5 * f ^ 2 - 9 * g ^ 2) / (4 * f ^ 2)
/-- The letter `p` of § 10. -/
def p (f g : ℚ) : ℚ := 4 * (m f g + n f g)
/-- The letter `q` of § 10. -/
def q (f g : ℚ) : ℚ := (m f g - n f g) ^ 2 - 4
/-- Half the first side. -/
def a (f g : ℚ) : ℚ := (f - g) * p f g + (f + g) * q f g
/-- Half the second side. -/
def b (f g : ℚ) : ℚ := (f + g) * p f g + (f - g) * q f g
/-- Half the third side. -/
def c (f g : ℚ) : ℚ := g * (m f g - n f g) * p f g + 2 * g * q f g

/-- **p. 14, § 10**: the three numbers are squares, of the medians given on the page. -/
@[euler "E732, 14"]
theorem squares {f g : ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    2 * b f g ^ 2 + 2 * c f g ^ 2 - a f g ^ 2 =
      ((3 * g + f) * p f g + (3 * g - f) * q f g) ^ 2 ∧
    2 * c f g ^ 2 + 2 * a f g ^ 2 - b f g ^ 2 =
      ((3 * g - f) * p f g + (3 * g + f) * q f g) ^ 2 ∧
    2 * a f g ^ 2 + 2 * b f g ^ 2 - c f g ^ 2 =
      (f * (m f g - n f g) * p f g - 2 * f * q f g) ^ 2 := by
  have hm : 4 * g ^ 2 * m f g = 5 * g ^ 2 - f ^ 2 := by unfold m; field_simp
  have hn : 4 * f ^ 2 * n f g = 5 * f ^ 2 - 9 * g ^ 2 := by unfold n; field_simp
  unfold a b c p q
  generalize m f g = M at *
  generalize n f g = N at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 16 * (M + N) * ((M - N) ^ 2 - 4) * hm
  · linear_combination 16 * (M + N) * ((M - N) ^ 2 - 4) * hm
  · linear_combination (-8) * (M + N) * ((M - N) ^ 2 - 4) * hm -
      8 * (M + N) * ((M - N) ^ 2 - 4) * hn

/-- **p. 13, § 10**: `f = 2`, `g = 3`, where the sides are as `6101`, `3985`, `1926`. -/
@[euler "E732, 13"]
theorem no_triangle : ∃ k : ℚ, k ≠ 0 ∧ a 2 3 = k * 6101 ∧ b 2 3 = -(k * 3985) ∧
    c 2 3 = -(k * 1926) ∧ |b 2 3| + |c 2 3| < |a 2 3| := by
  have ha : a 2 3 = 385 / 20736 * 6101 := by norm_num [a, p, q, m, n]
  have hb : b 2 3 = -(385 / 20736 * 3985) := by norm_num [b, p, q, m, n]
  have hc : c 2 3 = -(385 / 20736 * 1926) := by norm_num [c, p, q, m, n]
  refine ⟨385 / 20736, by norm_num, ha, hb, hc, ?_⟩
  rw [ha, hb, hc, abs_neg, abs_neg, abs_of_pos, abs_of_pos, abs_of_pos] <;> norm_num

/-- Three numbers are, signs apart, the sides of a triangle exactly when Heron's product is
positive. -/
theorem heron (x y z : ℚ) :
    (|x| < |y| + |z| ∧ |y| < |z| + |x| ∧ |z| < |x| + |y|) ↔
      0 < (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) := by
  have e : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) =
      (|x| + |y| + |z|) * (-|x| + |y| + |z|) * (|x| - |y| + |z|) * (|x| + |y| - |z|) := by
    have h : ∀ u v w : ℚ, (u + v + w) * (-u + v + w) * (u - v + w) * (u + v - w) =
        2 * u ^ 2 * v ^ 2 + 2 * v ^ 2 * w ^ 2 + 2 * w ^ 2 * u ^ 2 - (u ^ 2) ^ 2 - (v ^ 2) ^ 2 -
          (w ^ 2) ^ 2 := fun u v w ↦ by ring
    rw [h, h, sq_abs, sq_abs, sq_abs]
  rw [e]
  have hX := abs_nonneg x
  have hY := abs_nonneg y
  have hZ := abs_nonneg z
  generalize |x| = X at *
  generalize |y| = Y at *
  generalize |z| = Z at *
  constructor
  · rintro ⟨h1, h2, h3⟩
    have : 0 < X + Y + Z := by linarith
    have h4 : 0 < -X + Y + Z := by linarith
    have h5 : 0 < X - Y + Z := by linarith
    have h6 : 0 < X + Y - Z := by linarith
    positivity
  · intro h
    have hs : 0 < X + Y + Z := by
      rcases (add_nonneg (add_nonneg hX hY) hZ).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h; simp at h
    have hp : 0 < (-X + Y + Z) * (X - Y + Z) * (X + Y - Z) := by
      have := (mul_pos_iff_of_pos_left hs).1 (by simpa only [mul_assoc] using h)
      simpa only [mul_assoc] using this
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc
    · have : (-X + Y + Z) * (X - Y + Z) * (X + Y - Z) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith)) (by linarith)
      linarith
    · have : (-X + Y + Z) * (X - Y + Z) * (X + Y - Z) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (by linarith)) (by linarith)
      linarith
    · have : (-X + Y + Z) * (X - Y + Z) * (X + Y - Z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith

/-- Heron's product for the sides of the page, over a positive denominator. -/
theorem heron_sides {f g : ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    (a f g + b f g + c f g) * (-a f g + b f g + c f g) * (a f g - b f g + c f g) *
        (a f g + b f g - c f g) * (512 * f ^ 14 * g ^ 14) =
      ((f ^ 2 - 9 * g ^ 2) * (f ^ 2 - g ^ 2) * ((f ^ 2 - 3 * g ^ 2) ^ 2 - 16 * f ^ 2 * g ^ 2)) *
        (((f ^ 2 - 9 * g ^ 2) * (f ^ 2 - g ^ 2)) ^ 4 * ((f ^ 2 + g ^ 2) * (f ^ 2 + 9 * g ^ 2) *
          (f ^ 2 - 2 * f * g + 3 * g ^ 2) * (f ^ 2 + 2 * f * g + 3 * g ^ 2))) := by
  unfold a b c p q m n
  field_simp
  ring

/-- **§ 10, what the page leaves open**: the sides `2a`, `2b`, `2c` make a triangle, signs apart,
exactly when `(ff − 9gg)(ff − gg)((ff − 3gg)² − 16ffgg) > 0`, that is when `|f/g|` lies below
`√7 − 2`, between `1` and `3`, or above `√7 + 2`. Euler's `f = 2`, `g = 3` is between `√7 − 2` and
`1`. -/
@[euler "E732, 14"]
theorem triangle_iff {f g : ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    (|a f g| < |b f g| + |c f g| ∧ |b f g| < |c f g| + |a f g| ∧ |c f g| < |a f g| + |b f g|) ↔
      0 < (f ^ 2 - 9 * g ^ 2) * (f ^ 2 - g ^ 2) *
        ((f ^ 2 - 3 * g ^ 2) ^ 2 - 16 * f ^ 2 * g ^ 2) := by
  rw [heron]
  have hd : 0 < 512 * f ^ 14 * g ^ 14 := by positivity
  have hR : 0 < (f ^ 2 + g ^ 2) * (f ^ 2 + 9 * g ^ 2) * (f ^ 2 - 2 * f * g + 3 * g ^ 2) *
      (f ^ 2 + 2 * f * g + 3 * g ^ 2) := by
    have h1 : 0 < f ^ 2 - 2 * f * g + 3 * g ^ 2 := by
      nlinarith [sq_nonneg (f - g), sq_pos_of_ne_zero hg]
    have h2 : 0 < f ^ 2 + 2 * f * g + 3 * g ^ 2 := by
      nlinarith [sq_nonneg (f + g), sq_pos_of_ne_zero hg]
    positivity
  rw [← mul_pos_iff_of_pos_right hd, heron_sides hf hg]
  generalize (f ^ 2 - 9 * g ^ 2) * (f ^ 2 - g ^ 2) = S
  generalize (f ^ 2 + g ^ 2) * (f ^ 2 + 9 * g ^ 2) * (f ^ 2 - 2 * f * g + 3 * g ^ 2) *
      (f ^ 2 + 2 * f * g + 3 * g ^ 2) = R at *
  generalize (f ^ 2 - 3 * g ^ 2) ^ 2 - 16 * f ^ 2 * g ^ 2 = T
  constructor
  · intro h
    have h4 : 0 ≤ S ^ 4 * R := by positivity
    exact pos_of_mul_pos_left h h4
  · intro h
    have hS : S ≠ 0 := by rintro rfl; simp at h
    have : 0 < S ^ 4 * R := by positivity
    exact mul_pos h this

/-- `f = 1`, `g = 2` gives a triangle. -/
@[euler "E732, 14"]
theorem triangle_one_two :
    |a 1 2| < |b 1 2| + |c 1 2| ∧ |b 1 2| < |c 1 2| + |a 1 2| ∧ |c 1 2| < |a 1 2| + |b 1 2| :=
  (triangle_iff one_ne_zero two_ne_zero).2 (by norm_num)

end Euler.E732
