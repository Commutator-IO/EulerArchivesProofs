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
# Euler, E138: two signs in the inclination of the orbit of the Moon (§§ 33–34, pp. 425–427)

Leonhard Euler, « De motu nodorum lunae eiusque inclinationis ad eclipticam variatione », Novi
commentarii academiae scientiarum Petropolitanae 1 (1750), pp. 387–427.

**What the pages state.** `q`, `r`, `Φ` are the longitudes of the Moon, the Sun and the node, and
`λ = 13,3685` the ratio of the first two motions. For the logarithm of the tangent of the
inclination, Euler corrects a first formula for the motion of the node (§ 33) and finds the
coefficients `3/(8λ) (1 + 3/(4λ) + 3/(8λλ))` of `cos 2(r − Φ)` and
`3/(8λλ) (1 + 3/(8λ) + 3/(4λλ))` of `cos 2(q − Φ)`. The least and the greatest inclination then
differ by almost two minutes more than in the tables, `4° 59′ 35″` and `5° 17′ 20″`.

**What this file proves.** § 33 takes `dΦ = 3dω/(4λ) (1 + cos 2(q−r) + cos 2(q−Φ) + cos 2(r−Φ))`,
while § 22 (p. 414) had found `dΦ = −3dω/(4λ) (1 + cos 2(q−r) − cos 2(r−Φ) − cos 2(q−Φ))`
(`node`). With the value of § 22 both brackets have the sign `−` where Euler has `+` (`product`,
`page_426`). The range of the inclination becomes about `17′ 29″` (`range_right`), within a third
of a minute of the `17′ 45″` of the tables; with the signs of the page it is `19′ 32″`
(`range_printed`).

**Limits.** As on the page, the node is held fixed in the integration of the correction, and the
terms with other angles are left out. `k = 5° 8′ 45″` is Euler's mean inclination.
-/

namespace Euler.E138

open Real

/-- **p. 414, § 22**: the motion of the node, `−3/λ cos (q−r) sin (r−Φ) sin (q−Φ)`, in simple
cosines. The last two have the sign `−`. -/
@[euler "E138, 414"]
theorem node (l q r Φ : ℝ) : -3 / l * (cos (q - r) * sin (r - Φ) * sin (q - Φ)) =
    -3 / (4 * l) * (1 + cos (2 * (q - r)) - cos (2 * (r - Φ)) - cos (2 * (q - Φ))) := by
  have e : q - r = (q - Φ) - (r - Φ) := by ring
  rw [e]
  generalize q - Φ = x
  generalize r - Φ = y
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  have : 1 + cos (2 * (x - y)) - cos (2 * y) - cos (2 * x) = 4 * (cos (x - y) * sin y * sin x) := by
    rw [cos_two_mul, cos_two_mul, cos_two_mul, cos_sub]
    linear_combination (-2 * sin y ^ 2) * hx + (2 * cos x ^ 2 - 2) * hy
  rw [this]
  ring

/-- **p. 425, § 33**: what the motion of the node adds, for the value of § 22. The first formula,
differentiated for `Φ` alone, is `3/(4λ) (sin 2(q−Φ)/λ + sin 2(r−Φ)) dΦ`. The terms with
`sin 2(r−Φ)` and `sin 2(q−Φ)` have the sign `−`; Euler has `+`. -/
@[euler "E138, 425"]
theorem product (l q r Φ : ℝ) (hl : l ≠ 0) :
    3 / (4 * l) * (sin (2 * (q - Φ)) / l + sin (2 * (r - Φ))) *
      (-3 / (4 * l) * (1 + cos (2 * (q - r)) - cos (2 * (r - Φ)) - cos (2 * (q - Φ)))) =
    -9 / (16 * l ^ 2) * ((1 + 1 / (2 * l)) * sin (2 * (r - Φ)) +
      (1 / l + 1 / 2) * sin (2 * (q - Φ)) + (1 / 2 - 1 / (2 * l)) * sin (2 * (q - r)) +
      sin (2 * (2 * q - r - Φ)) / (2 * l) - sin (2 * (q - 2 * r + Φ)) / 2 -
      sin (4 * (q - Φ)) / (2 * l) - sin (4 * (r - Φ)) / 2 -
      (1 / 2 + 1 / (2 * l)) * sin (2 * (q + r - 2 * Φ))) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * (q - Φ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * (r - Φ) := ⟨_, rfl⟩
  rw [show 2 * (q - r) = x - y by rw [hx, hy]; ring,
    show 2 * (2 * q - r - Φ) = x + (x - y) by rw [hx, hy]; ring,
    show 2 * (q - 2 * r + Φ) = (x - y) - y by rw [hx, hy]; ring,
    show 4 * (q - Φ) = 2 * x by rw [hx]; ring, show 4 * (r - Φ) = 2 * y by rw [hy]; ring,
    show 2 * (q + r - 2 * Φ) = x + y by rw [hx, hy]; ring, ← hx, ← hy]
  have h1 := sin_sq_add_cos_sq x
  have h2 := sin_sq_add_cos_sq y
  rw [sin_add x (x - y), sin_sub (x - y) y, sin_two_mul, sin_two_mul, sin_add, sin_sub, cos_sub]
  field_simp
  linear_combination (-144 * sin y) * h1 - 144 * l * sin x * h2

/-- The coefficient of `cos 2(r − Φ)` in the logarithm of the tangent; `s` is the sign of the
correction, `+1` on the page. -/
noncomputable def cr (s l : ℝ) : ℝ := 3 / (8 * l) * (1 + s * (3 / (4 * l) + 3 / (8 * l ^ 2)))

/-- The coefficient of `cos 2(q − Φ)`. -/
noncomputable def cq (s l : ℝ) : ℝ := 3 / (8 * l ^ 2) * (1 + s * (3 / (8 * l) + 3 / (4 * l ^ 2)))

/-- **p. 426, § 33**: the first formula less the integral of the terms of `product`, for
`q = λω + c`, `r = ω + d` and `Φ` held fixed. The brackets have the sign `−`. -/
@[euler "E138, 426"]
theorem page_426 (l c d Φ ω : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun ω => cr (-1) l * cos (2 * (ω + d - Φ)) + cq (-1) l * cos (2 * (l * ω + c - Φ)))
      (-3 / (4 * l) * (sin (2 * (l * ω + c - Φ)) + sin (2 * (ω + d - Φ))) -
        -9 / (16 * l ^ 2) * ((1 + 1 / (2 * l)) * sin (2 * (ω + d - Φ)) +
          (1 / l + 1 / 2) * sin (2 * (l * ω + c - Φ)))) ω := by
  have h1 : HasDerivAt (fun ω => 2 * (ω + d - Φ)) 2 ω := by
    simpa using (((hasDerivAt_id' ω).add_const d).sub_const Φ).const_mul 2
  have h2 : HasDerivAt (fun ω => 2 * (l * ω + c - Φ)) (2 * l) ω := by
    simpa using ((((hasDerivAt_id' ω).const_mul l).add_const c).sub_const Φ).const_mul 2
  refine ((h1.cos.const_mul _).add (h2.cos.const_mul _)).congr_deriv ?_
  rw [cr, cq]
  field_simp
  ring

/-- The difference of the greatest and the least inclination, in seconds, for `λ = 13,3685` and
`k = 5° 8′ 45″`: from both luminaries in the line of the nodes to both at right angles to it. -/
noncomputable def range (s : ℝ) : ℝ :=
  (cr s 13.3685 + cq s 13.3685) * sin (2 * ((5 + 8 / 60 + 45 / 3600) * (π / 180))) *
    (180 * 3600 / π)

/-- The arc `2k` is `37050″`, and its sine a little less. -/
theorem range_bounds {s : ℝ} (h : 0 ≤ cr s 13.3685 + cq s 13.3685) :
    (cr s 13.3685 + cq s 13.3685) * 36740 ≤ range s ∧
      range s ≤ (cr s 13.3685 + cq s 13.3685) * 37050 := by
  have h0 := pi_pos
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * ((5 + 8 / 60 + 45 / 3600) * (π / 180)) := ⟨_, rfl⟩
  have e : 180 * 3600 / π = 37050 / x := by
    rw [hx]
    field_simp
    norm_num
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x < 0.18 := by rw [hx]; linarith [pi_lt_d4]
  rw [range, ← hx, e, mul_assoc]
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ h
  · rw [mul_div_assoc', le_div_iff₀ x0]
    have h2 := sin_gt_sub_cube x0
    have h3 : x ^ 2 ≤ 0.18 ^ 2 := by gcongr
    nlinarith
  · rw [mul_div_assoc', div_le_iff₀ x0]
    linarith [sin_le x0.le]

/-- **p. 427, § 34**: with the signs of § 22 the range is `17′ 29″`, within ten seconds; the tables
have `17′ 45″`. -/
@[euler "E138, 426"]
theorem range_right : 1039 < range (-1) ∧ range (-1) < 1059 := by
  have h : 0.028448 < cr (-1) 13.3685 + cq (-1) 13.3685 ∧
      cr (-1) 13.3685 + cq (-1) 13.3685 < 0.02845 := by norm_num [cr, cq]
  have h1 := range_bounds (s := -1) (by linarith [h.1])
  constructor <;> linarith [h1.1, h1.2, h.1, h.2]

/-- **p. 427, § 34**: with the signs of the page it is `19′ 32″`, within twelve seconds. -/
@[euler "E138, 426"]
theorem range_printed : 1160 < range 1 ∧ range 1 < 1184 := by
  have h : 0.031849 < cr 1 13.3685 + cq 1 13.3685 ∧
      cr 1 13.3685 + cq 1 13.3685 < 0.03185 := by norm_num [cr, cq]
  have h1 := range_bounds (s := 1) (by linarith [h.1])
  constructor <;> linarith [h1.1, h1.2, h.1, h.2]

end Euler.E138
