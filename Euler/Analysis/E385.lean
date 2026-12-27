/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua

**Two more slips.** In the solution of `q = A·pⁿx^λy^μz^ν` (§ 215, p. 174) the terms with `x` have
the wrong sign; for `n = 3`, `λ = ν = 1`, `μ = 0` and the simplest `f` the printed formula solves
the equation with `−A` (`eliminate`, `page_174`). On p. 566 (§ 141) the variation of `p = dz/dx`
lacks the term `−p'·dδy/dx` (`page_566`).
-/
module

public import Mathlib
import Euler.Attr

@[expose] public section

/-!
# Euler, E385: two forms in three variables (§ 493, p. 444)

Leonhard Euler, « Institutionum calculi integralis volumen tertium », St. Petersburg 1770.

**What the page states.** For a function of two linear forms `t`, `u` in `x`, `y`, `z` it is enough
to take `t = αx + βz` and `u = γy + δz`: a combination of any two is free of `y`, another free of
`x`.

**What this file proves.** One case escapes, `t = x + y` and `u = z`: when `αx + βz` and `γy + δz`
are functions of `x + y` and `z`, they are both functions of `z` alone, and `x + y` is not a
function of them (`page_444`).
-/

namespace Euler.E385

/-- **p. 444, § 493**: the case `t = x + y`, `u = z`. -/
@[euler "E385, 444"]
theorem page_444 : ¬ ∃ (α β γ δ : ℝ) (F G H : ℝ → ℝ → ℝ),
    (∀ x y z, α * x + β * z = F (x + y) z) ∧ (∀ x y z, γ * y + δ * z = G (x + y) z) ∧
      ∀ x y z, x + y = H (α * x + β * z) (γ * y + δ * z) := by
  rintro ⟨α, β, γ, δ, F, G, H, hF, hG, hH⟩
  have a1 := hF 1 0 0
  have a2 := hF 0 1 0
  have b1 := hG 1 0 0
  have b2 := hG 0 1 0
  norm_num at a1 a2 b1 b2
  have hα : α = 0 := by rw [a1, ← a2]
  have hγ : γ = 0 := by rw [b2, ← b1]
  have h1 := hH 1 0 0
  have h0 := hH 0 0 0
  rw [hα, hγ] at h1 h0
  norm_num at h1 h0
  linarith

/-- **p. 174**: from the two equations of the solution with `f = 0`, for `n = 3`, `λ = ν = 1`,
`μ = 0`. Here `s` is `√u`, `w` is `z^(3/2)`, `X` is `x^(2/3)`; the sign `ε` is `+1` in the print. -/
@[euler "E385, 174"]
theorem eliminate {A y s w X ε : ℝ} (hε : ε ^ 2 = 1) (h1 : s * w / 3 + ε * X / 2 = 0)
    (h2 : A * y = 2 / 3 * s ^ 3 * w + ε * (3 / 2 * s ^ 2 * X)) :
    8 * A * y * w ^ 2 = ε * (9 * X ^ 3) := by
  have e1 : s * w = -(3 / 2) * ε * X := by linarith
  have e2 : 8 * A * y * w ^ 2 = 16 / 3 * (s * w) ^ 3 + 12 * ε * X * (s * w) ^ 2 := by
    linear_combination 8 * w ^ 2 * h2
  rw [e2, e1]
  linear_combination (-18 * X ^ 3 * ε + 27 * X ^ 3 * ε) * hε

/-- **p. 174**: the surface `8Ayz³ = ε·9xx` satisfies `q = −εA·p³xz`. So the right sign is `−`, and
the printed one solves the equation with `−A`. -/
@[euler "E385, 174"]
theorem page_174 {A ε : ℝ} (hε : ε ^ 2 = 1) {z : ℝ → ℝ → ℝ} {x y p q : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hz : ∀ x y, 0 < x → 0 < y → 8 * A * y * z x y ^ 3 = ε * (9 * x ^ 2))
    (hp : HasDerivAt (fun x ↦ z x y) p x) (hq : HasDerivAt (fun y ↦ z x y) q y) :
    q = -ε * A * p ^ 3 * x * z x y := by
  have h0 := hz x y hx hy
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
  have hz0 : z x y ≠ 0 := by
    intro h
    rw [h] at h0
    have : ε * (9 * x ^ 2) ≠ 0 := by positivity
    exact this (by linarith)
  have hA : A ≠ 0 := by
    rintro rfl
    have : ε * (9 * x ^ 2) ≠ 0 := by positivity
    exact this (by linarith)
  have e1 : 8 * A * y * (3 * z x y ^ 2 * p) = ε * (18 * x) := by
    have d1 := (hp.pow 3).const_mul (8 * A * y)
    have d2 := ((hasDerivAt_pow 2 x).const_mul 9).const_mul ε
    have := d1.unique (d2.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hx] with t ht using hz t y ht hy))
    norm_num at this
    linarith
  have e2 : 8 * A * (z x y ^ 3 + y * (3 * z x y ^ 2 * q)) = 0 := by
    have d1 := ((hasDerivAt_id y).const_mul (8 * A)).mul (hq.pow 3)
    have d2 := hasDerivAt_const y (ε * (9 * x ^ 2))
    have := d1.unique (d2.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hy] with t ht using hz x t hx ht))
    simp only [id, Pi.pow_apply] at this
    norm_num at this
    linarith
  generalize z x y = w at *
  have hx0 := hx.ne'
  have hy0 := hy.ne'
  have f1 : p = 2 * w / (3 * x) := by
    have : 8 * A * y * w ^ 2 * (3 * p * x - 2 * w) = 0 := by linear_combination x * e1 - 2 * h0
    have h3 := (mul_eq_zero.1 this).resolve_left (by positivity)
    field_simp
    linarith
  have f2 : q = -w / (3 * y) := by
    have : 8 * A * w ^ 2 * (w + 3 * y * q) = 0 := by linear_combination e2
    have h3 := (mul_eq_zero.1 this).resolve_left (by positivity)
    field_simp
    linarith
  rw [f1, f2]
  field_simp
  linear_combination (9 * x ^ 2) * hε + ε * h0

/-- **p. 566**: the slopes `P`, `P'` of the surface whose point `(x, y, z)` has gone to
`(x + εξ, y + εη, z + εζ)`; `a`, `b`, `c` are the derivatives of `ξ`, `η`, `ζ` for `x`, and `a'`,
`b'`, `c'` those for `y`. The variation of the slope for `x` contains `−p'·dη/dx`. -/
@[euler "E385, 566"]
theorem page_566 {P P' : ℝ → ℝ} {a b c a' b' c' p p' δp δp' : ℝ}
    (hx : ∀ ε, P ε * (1 + ε * a) + P' ε * (ε * b) = p + ε * c)
    (hy : ∀ ε, P ε * (ε * a') + P' ε * (1 + ε * b') = p' + ε * c')
    (h : HasDerivAt P δp 0) (h' : HasDerivAt P' δp' 0) :
    δp = c - p * a - p' * b ∧ δp' = c' - p * a' - p' * b' := by
  have p0 : P 0 = p := by simpa using hx 0
  have p1 : P' 0 = p' := by simpa using hy 0
  have l : ∀ k : ℝ, HasDerivAt (fun ε : ℝ ↦ ε * k) k 0 := fun k ↦ by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const k
  have d1 := (h.mul ((l a).const_add 1)).add (h'.mul (l b))
  have d2 := (h.mul (l a')).add (h'.mul ((l b').const_add 1))
  have e1 := d1.unique (((l c).const_add p).congr_of_eventuallyEq (Filter.Eventually.of_forall hx))
  have e2 := d2.unique
    (((l c').const_add p').congr_of_eventuallyEq (Filter.Eventually.of_forall hy))
  simp only [zero_mul, add_zero, mul_one, mul_zero, zero_add, p0, p1] at e1 e2
  constructor <;> linarith

end Euler.E385
