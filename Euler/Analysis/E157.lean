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
# Euler, E157: the seventh roots of unity (§§ 46–47, pp. 57–59)

Leonhard Euler, « De extractione radicum ex quantitatibus irrationalibus », Commentarii academiae
scientiarum Petropolitanae 13 (1751), pp. 16–60.

**What the pages state.** On p. 59 six expressions are given, in square and cube roots, whose
seventh powers are said to be `1`. With `w = √−3`, `v = √−7` and the cube roots `r`, `s` of
`7 · (−(1 + 3w)/2)` and `7 · (−(1 − 3w)/2)`, the pair II, III is
`−(1 ± v)/6 − (v ± (−2 + w)) r/(6v) − (v ± (−2 − w)) s/(6v)` (the minus before the last term is
wanting in the print). The pairs IV, V and VI, VII have `r (−1 ± w)/2` and `s (−1 ∓ w)/2` in the
place of `r` and `s`.

**What this file proves.** With `−w` for `w` outside the cube roots, and `∓` for the first `±`, the
expressions are seventh roots of unity (`corrected`), for all three choices of `r`, with `s` such
that `rs = 7`; these give the three pairs (`three_choices`). As printed none is, whether the first
sign is `±` or `∓` (`printed`).

**Limits.** The cube roots are taken so that `rs = 7`, as the calculation of p. 57 requires. The
`3` in IV and V, one too many, is left out of account. -/

namespace Euler.E157

open Complex

/-- What is known of the four roots. -/
structure Roots (w v r s : ℂ) : Prop where
  hw : w ^ 2 = -3
  hv : v ^ 2 = -7
  hr : r ^ 3 = 7 * (-(1 + 3 * w) / 2)
  hs : s ^ 3 = 7 * (-(1 - 3 * w) / 2)
  hrs : r * s = 7

variable {w v r s : ℂ}

/-- The other two choices of the cube roots are again of this kind. -/
@[euler "E157, 58–59"]
theorem three_choices (h : Roots w v r s) :
    Roots w v (r * ((-1 + w) / 2)) (s * ((-1 - w) / 2)) := by
  obtain ⟨hw, hv, hr, hs, hrs⟩ := h
  refine ⟨hw, hv, ?_, ?_, ?_⟩
  · linear_combination hr + r ^ 3 * ((w - 3) / 8) * hw
  · linear_combination hs + s ^ 3 * ((-w - 3) / 8) * hw
  · linear_combination hrs - r * s / 4 * hw

theorem Roots.v_ne (h : Roots w v r s) : v ≠ 0 := by
  rintro rfl
  have := h.hv
  norm_num at this

theorem Roots.r_ne (h : Roots w v r s) : r ≠ 0 := by
  rintro rfl
  have := h.hrs
  norm_num at this

theorem Roots.s_ne (h : Roots w v r s) : s ≠ 0 := by
  rintro rfl
  have := h.hrs
  norm_num at this

/-- The first relation of § 47. -/
theorem Roots.r_sq (h : Roots w v r s) : r ^ 2 = -(1 + 3 * w) / 2 * s :=
  mul_left_cancel₀ h.r_ne (by linear_combination h.hr - (-(1 + 3 * w) / 2) * h.hrs)

/-- The second relation of § 47. -/
theorem Roots.s_sq (h : Roots w v r s) : s ^ 2 = -(1 - 3 * w) / 2 * r :=
  mul_left_cancel₀ h.s_ne (by linear_combination h.hs - (-(1 - 3 * w) / 2) * h.hrs)

/-- The sum of a root and its inverse, and its cubic equation. -/
theorem Roots.cubic (h : Roots w v r s) : (-(1 + r + s) / 3) ^ 3 + (-(1 + r + s) / 3) ^ 2 -
    2 * (-(1 + r + s) / 3) - 1 = 0 := by
  linear_combination (-1 / 27) * h.hr - 1 / 27 * h.hs - (r + s) / 9 * h.hrs

/-- From `x + 1/x = p` and the cubic equation of `p` to the seventh power of `x`. -/
theorem seventh {x p : ℂ} (hx : x ^ 2 - p * x + 1 = 0) (hp : p ^ 3 + p ^ 2 - 2 * p - 1 = 0) :
    x ^ 7 = 1 := by
  have h6 : x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = 0 := by
    linear_combination (x ^ 4 + (p + 1) * x ^ 3 + (p ^ 2 + p) * x ^ 2 + (p + 1) * x + 1) * hx +
      x ^ 3 * hp
  linear_combination (x - 1) * h6

/-- p. 59, put right: the pair II, III, with `e = ±1`. -/
@[euler "E157, 59"]
theorem corrected (h : Roots w v r s) {e : ℂ} (he : e ^ 2 = 1) :
    (-(1 - e * v) / 6 - (v + e * (-2 - w)) * r / (6 * v) - (v + e * (-2 + w)) * s / (6 * v)) ^ 7 =
      1 := by
  have hv := h.v_ne
  refine seventh (p := -(1 + r + s) / 3) ?_ h.cubic
  have hx : -(1 - e * v) / 6 - (v + e * (-2 - w)) * r / (6 * v) -
      (v + e * (-2 + w)) * s / (6 * v) = -(1 + r + s) / 6 +
        e * (v ^ 2 + (2 + w) * r + (2 - w) * s) / (6 * v) := by
    field_simp
    ring
  rw [hx]
  have hd : (e * (v ^ 2 + (2 + w) * r + (2 - w) * s) / (6 * v)) ^ 2 =
      (-(1 + r + s) / 6) ^ 2 - 1 := by
    rw [div_pow, mul_pow, he, mul_pow, h.hv, div_eq_iff (by norm_num)]
    have h1 := h.r_sq
    have h2 := h.s_sq
    have h3 := h.hrs
    have h4 := h.hw
    linear_combination ((2 + w) ^ 2 + 7) * h1 + ((2 - w) ^ 2 + 7) * h2 +
      (2 * (4 - w ^ 2) + 14) * h3 + (-3 * w * s / 2 + 3 * w * r / 2 - 14 - 13 / 2 * (r + s)) * h4
  linear_combination hd

/-- A square root of a negative number is minus its conjugate. -/
theorem conj_of_sq {z : ℂ} {a : ℝ} (ha : a < 0) (h : z ^ 2 = a) : (starRingEnd ℂ) z = -z := by
  have h1 : (starRingEnd ℂ) z ^ 2 = z ^ 2 := by rw [← map_pow, h, conj_ofReal]
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_left fun h2 ↦ ?_
  obtain ⟨x, rfl⟩ := conj_eq_iff_real.1 h2
  have h3 : x ^ 2 = a := by exact_mod_cast h
  nlinarith [sq_nonneg x]

theorem Roots.conj_w (h : Roots w v r s) : (starRingEnd ℂ) w = -w :=
  conj_of_sq (a := -3) (by norm_num) (by rw [h.hw]; norm_num)

theorem Roots.conj_v (h : Roots w v r s) : (starRingEnd ℂ) v = -v :=
  conj_of_sq (a := -7) (by norm_num) (by rw [h.hv]; norm_num)

/-- If the cube roots agree, they are conjugate. -/
theorem Roots.conj (h : Roots w v r s) : (starRingEnd ℂ) r = s := by
  have h1 : (r * (starRingEnd ℂ) r) ^ 3 = 7 ^ 3 := by
    have h2 := congrArg (starRingEnd ℂ) h.hr
    simp only [map_pow, map_mul, map_div₀, map_neg, map_add, map_one, h.conj_w,
      Complex.conj_ofNat] at h2
    rw [mul_pow, h2, h.hr]
    linear_combination (-441 / 4) * h.hw
  have h2 : normSq r = 7 := by
    rw [mul_conj] at h1
    have h3 : normSq r ^ 3 = 7 ^ 3 := by exact_mod_cast h1
    exact (pow_left_inj₀ (normSq_nonneg r) (by norm_num) (by norm_num)).1 h3
  refine mul_left_cancel₀ h.r_ne ?_
  rw [mul_conj, h2, h.hrs]
  norm_num

theorem conj_sign {e : ℂ} (he : e ^ 2 = 1) : (starRingEnd ℂ) e = e := by
  rcases mul_self_eq_one_iff.1 ((sq e).symm.trans he) with rfl | rfl <;> simp

/-- p. 59, as printed, with `e = ±1`, and with either sign `e'` before the first `v`: not a seventh
root of unity. -/
@[euler "E157, 59"]
theorem printed (h : Roots w v r s) {e e' : ℂ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1) :
    (-(1 + e' * v) / 6 - (v + e * (-2 + w)) * r / (6 * v) - (v + e * (-2 - w)) * s / (6 * v)) ^ 7 ≠
      1 := by
  intro hx
  have hv := h.v_ne
  have hrc := h.conj
  have hsc : (starRingEnd ℂ) s = r := by rw [← hrc, conj_conj]
  have e1 : -(1 + e' * v) / 6 - (v + e * (-2 + w)) * r / (6 * v) -
      (v + e * (-2 - w)) * s / (6 * v) = -(1 + r + s) / 6 -
        (-7 * e' + e * ((w - 2) * r - (w + 2) * s)) / (6 * v) := by
    field_simp
    linear_combination (-e') * h.hv
  rw [e1] at hx
  -- `x` has absolute value 1, so its product with its conjugate is 1
  have h1 := normSq_eq_norm_sq (-(1 + r + s) / 6 -
    (-7 * e' + e * ((w - 2) * r - (w + 2) * s)) / (6 * v))
  rw [norm_eq_one_of_pow_eq_one hx (by norm_num)] at h1
  have h2 := mul_conj (-(1 + r + s) / 6 -
    (-7 * e' + e * ((w - 2) * r - (w + 2) * s)) / (6 * v))
  rw [h1] at h2
  simp only [map_sub, map_div₀, map_neg, map_add, map_one, map_mul, hrc, hsc, h.conj_w, h.conj_v,
    conj_sign he, conj_sign he', Complex.conj_ofNat] at h2
  have h3 : (-7 * e' + e * ((w - 2) * r - (w + 2) * s)) ^ 2 =
      -252 * ((-(1 + r + s) / 6) ^ 2 - 1) := by
    have h4 : (-(1 + r + s) / 6) ^ 2 -
        (-7 * e' + e * ((w - 2) * r - (w + 2) * s)) ^ 2 / (36 * v ^ 2) = 1 := by
      refine Eq.trans ?_ (h2.trans (by norm_num))
      field_simp
      ring
    rw [h.hv] at h4
    linear_combination 252 * h4
  -- the sum and the difference of the cube roots
  have ht : (r + s) ^ 3 = 21 * (r + s) - 7 := by
    linear_combination h.hr + h.hs + 3 * (r + s) * h.hrs
  have hq : (w * (r - s)) ^ 2 = -3 * ((r + s) ^ 2 - 28) := by
    linear_combination (r - s) ^ 2 * h.hw + 12 * h.hrs
  have h5 : (-7 + w * (r - s) + 2 * (r + s)) ^ 2 = -252 * ((-(1 + r + s) / 6) ^ 2 - 1) := by
    have h6 := h.r_sq
    have h7 := h.s_sq
    linear_combination ((2 + w) ^ 2 + 7) * h6 + ((2 - w) ^ 2 + 7) * h7 +
      (2 * (4 - w ^ 2) + 14) * h.hrs +
        (-3 * w * s / 2 + 3 * w * r / 2 - 14 - 13 / 2 * (r + s)) * h.hw
  rw [← h5] at h3
  have hee : (e * e') ^ 2 = 1 := by rw [mul_pow, he, he', one_mul]
  have h8 : (-7 + e * e' * (w * (r - s) - 2 * (r + s))) ^ 2 =
      (-7 + w * (r - s) + 2 * (r + s)) ^ 2 := by
    rw [← h3]
    linear_combination (e ^ 2 * ((w - 2) * r - (w + 2) * s) ^ 2 - 49) * he'
  generalize w * (r - s) = q at *
  generalize r + s = t at *
  rcases mul_self_eq_one_iff.1 ((sq (e * e')).symm.trans hee) with h9 | h9 <;> rw [h9] at h8
  · have h10 : t * (q - 7) = 0 := by linear_combination (-1 / 8) * h8
    rcases mul_eq_zero.1 h10 with h11 | h11
    · rw [h11] at ht
      norm_num at ht
    · have h12 : q = 7 := by linear_combination h11
      rw [h12] at hq
      have h13 : t ^ 2 = 35 / 3 := by linear_combination (1 / 3) * hq
      have h14 : t = 3 / 4 := by linear_combination (-3 / 28) * ht + 3 / 28 * t * h13
      rw [h14] at h13
      norm_num at h13
  · have h10 : q * (7 - 2 * t) = 0 := by linear_combination (1 / 4) * h8
    rcases mul_eq_zero.1 h10 with h11 | h11
    · rw [h11] at hq
      have h13 : t ^ 2 = 28 := by linear_combination (1 / 3) * hq
      have h14 : t = -1 := by linear_combination (1 / 7) * ht - 1 / 7 * t * h13
      rw [h14] at h13
      norm_num at h13
    · have h12 : t = 7 / 2 := by linear_combination (-1 / 2) * h11
      rw [h12] at ht
      norm_num at ht

end Euler.E157
