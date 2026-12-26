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
# Euler, E441: strings made of parts of different thickness (p. 430)

Leonhard Euler, « De motu vibratorio chordarum ex partibus quotcunque diversae crassitiei
compositarum », Novi Commentarii academiae scientiarum Petropolitanae 17 (1773), pp. 422–431.

**What the page states.** The parts have the lengths `a`, `b`, … and the motion runs through them
with the speeds `α`, `β`, … Then a vibration takes a time proportional to `a/α + b/β + …`.

**What this file proves.** For two parts: a vibration without nodes that has this time, and in which
the parts meet with one height and one tangent, is possible only if the speeds are equal, or if the
motion runs through both parts in equal times (`page_430`).

**Limits.** That each part has the form of a sine is taken as given. The right time is not
determined.
-/

open Real

namespace Euler.E441

/-- **p. 430**: the parts have the shapes `A sin(ωx/α)` and `B sin(ω(a + b − x)/β)`, and `ω` is the
one that Euler's rule gives. -/
@[euler "E441, 430"]
theorem page_430 {a b α β ω A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    (hω : ω * (a / α + b / β) = π) (hval : A * sin (ω * (a / α)) = B * sin (ω * (b / β)))
    (hslope : A * (ω / α) * cos (ω * (a / α)) = -(B * (ω / β) * cos (ω * (b / β))))
    (hAB : A ≠ 0 ∨ B ≠ 0) : α = β ∨ a / α = b / β := by
  have h1 : 0 < a / α := by positivity
  have h2 : 0 < b / β := by positivity
  have w : 0 < ω := by
    by_contra h
    nlinarith [pi_pos, mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (add_pos h1 h2).le]
  have e : ω * (b / β) = π - ω * (a / α) := by linarith
  have p1 : 0 < ω * (a / α) := by positivity
  have p2 : 0 < ω * (b / β) := by positivity
  rw [e, sin_pi_sub] at hval
  rw [e, cos_pi_sub] at hslope
  have s := sin_pos_of_pos_of_lt_pi p1 (by linarith)
  have hA : A = B := mul_right_cancel₀ s.ne' hval
  subst hA
  have hA0 : A ≠ 0 := by simpa using hAB
  have k : A * ω * cos (ω * (a / α)) * (β - α) = 0 := by
    have x1 : ω / α * (α * β) = ω * β := by field_simp
    have x2 : ω / β * (α * β) = ω * α := by field_simp
    linear_combination (α * β) * hslope - A * cos (ω * (a / α)) * x1 +
      A * cos (ω * (a / α)) * x2
  rcases mul_eq_zero.1 k with k | k
  · right
    have c : cos (ω * (a / α)) = 0 :=
      (mul_eq_zero.1 k).resolve_left (mul_ne_zero hA0 w.ne')
    have c' : ω * (a / α) = π / 2 := by
      refine injOn_cos ⟨p1.le, by linarith⟩ ⟨by positivity, by linarith [pi_pos]⟩ ?_
      rw [c, cos_pi_div_two]
    exact mul_left_cancel₀ w.ne' (by linarith)
  · left
    linarith

end Euler.E441
