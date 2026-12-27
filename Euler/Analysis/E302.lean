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
# Euler, E302: the rectangular drum (§§ 6–10, pp. 247–250)

Leonhard Euler, « De motu vibratorio tympanorum », Novi commentarii academiae scientiarum
Petropolitanae 10 (1764, printed 1766), pp. 243–260.

**What the pages state.** The drum obeys `∂²z/∂t² = e²(∂²z/∂x² + ∂²z/∂y²)` with `z = 0` on the
edges `x = 0`, `x = a`, `y = 0`, `y = b` (§ 6). Euler takes the solutions
`cos αt · sin(2mπx/a) · sin(2nπy/b)` (§§ 9–10). His principal and gravest sound, `m = n = 1`,
makes `2e√(a² + b²)/(ab)` vibrations a second, a vibration lasting `π/α`.

**What this file proves.** For all `p`, `q` the function `cos αt · sin(pπx/a) · sin(qπy/b)`
satisfies the equation (`wave`), and for integers `p`, `q`, odd ones included, it is zero on the
edges (`edges`). Euler's sounds are those with `p = 2m`, `q = 2n` (`euler_mode`), and his principal
sound has exactly twice the vibrations of the sound `p = q = 1` (`octave`): it is an octave too
high. No product of sines that is zero on the edges has fewer vibrations than that one
(`gravest`).

**Limits.** `gravest` compares products of sines, the solutions Euler considers; that no motion of
another kind is graver is not proved here. The equation itself is taken from the page. I have not
seen the notes of the Opera Omnia (II.10) on this work.
-/

namespace Euler.E302

open Real

/-- The number of vibrations a second, `α/π`, of `cos αt · sin(pπx/a) · sin(qπy/b)`. -/
noncomputable def rate (e a b p q : ℝ) : ℝ := e * √((p / a) ^ 2 + (q / b) ^ 2)

/-- The motion `A cos αt · sin(pπx/a) · sin(qπy/b)`, with `α = π · rate`. -/
noncomputable def mode (e a b A p q t x y : ℝ) : ℝ :=
  A * cos (π * rate e a b p q * t) * sin (p * π / a * x) * sin (q * π / b * y)

private theorem second_sin (c w x : ℝ) :
    iteratedDeriv 2 (fun s ↦ c * sin (w * s)) x = -w ^ 2 * (c * sin (w * x)) := by
  have h1 : deriv (fun s ↦ c * sin (w * s)) = fun s ↦ c * (cos (w * s) * w) := by
    ext s
    simpa using ((((hasDerivAt_id s).const_mul w).sin).const_mul c).deriv
  have h2 := (((((hasDerivAt_id x).const_mul w).cos).mul_const w).const_mul c).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  simp only [id, mul_one] at h2
  rw [h2]
  ring

private theorem second_cos (c w x : ℝ) :
    iteratedDeriv 2 (fun s ↦ c * cos (w * s)) x = -w ^ 2 * (c * cos (w * x)) := by
  have h1 : deriv (fun s ↦ c * cos (w * s)) = fun s ↦ c * (-sin (w * s) * w) := by
    ext s
    simpa using ((((hasDerivAt_id s).const_mul w).cos).const_mul c).deriv
  have h2 := ((((((hasDerivAt_id x).const_mul w).sin).neg).mul_const w).const_mul c).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  simp only [id, mul_one] at h2
  refine Eq.trans ?_ (h2.trans (by ring))
  rfl

/-- **Every mode satisfies Euler's equation** (§ 6), whatever `p` and `q`. -/
@[euler "E302, 247-248"]
theorem wave (e a b A p q t x y : ℝ) :
    iteratedDeriv 2 (fun s ↦ mode e a b A p q s x y) t =
      e ^ 2 * (iteratedDeriv 2 (fun s ↦ mode e a b A p q t s y) x +
        iteratedDeriv 2 (fun s ↦ mode e a b A p q t x s) y) := by
  have ht : (fun s ↦ mode e a b A p q s x y) = fun s ↦
      (A * sin (p * π / a * x) * sin (q * π / b * y)) * cos (π * rate e a b p q * s) := by
    ext s; unfold mode; ring
  have hx : (fun s ↦ mode e a b A p q t s y) = fun s ↦
      (A * cos (π * rate e a b p q * t) * sin (q * π / b * y)) * sin (p * π / a * s) := by
    ext s; unfold mode; ring
  have hy : (fun s ↦ mode e a b A p q t x s) = fun s ↦
      (A * cos (π * rate e a b p q * t) * sin (p * π / a * x)) * sin (q * π / b * s) := by
    ext s; unfold mode; ring
  have hr : rate e a b p q ^ 2 = e ^ 2 * ((p / a) ^ 2 + (q / b) ^ 2) := by
    unfold rate
    rw [mul_pow, sq_sqrt (by positivity)]
  rw [ht, hx, hy, second_cos, second_sin, second_sin, mul_pow, hr]
  ring

/-- **For integers `p` and `q`, odd or even, the mode is zero on the four edges.** -/
@[euler "E302, 249-250"]
theorem edges {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (e A t : ℝ) (p q : ℤ) :
    (∀ y, mode e a b A p q t 0 y = 0) ∧ (∀ y, mode e a b A p q t a y = 0) ∧
      (∀ x, mode e a b A p q t x 0 = 0) ∧ ∀ x, mode e a b A p q t x b = 0 := by
  unfold mode
  refine ⟨fun y ↦ by simp, fun y ↦ ?_, fun x ↦ by simp, fun x ↦ ?_⟩
  · rw [div_mul_cancel₀ _ ha, sin_int_mul_pi]; simp
  · rw [div_mul_cancel₀ _ hb, sin_int_mul_pi]; simp

/-- Euler's sounds (§ 10) have `p = 2m`, `q = 2n`: `2e√(n²a² + m²b²)/(ab)` vibrations. -/
@[euler "E302, 250"]
theorem euler_mode {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e m n : ℝ) :
    rate e a b (2 * m) (2 * n) = 2 * e * √(n ^ 2 * a ^ 2 + m ^ 2 * b ^ 2) / (a * b) := by
  have h : (2 * m / a) ^ 2 + (2 * n / b) ^ 2 =
      (n ^ 2 * a ^ 2 + m ^ 2 * b ^ 2) * (2 / (a * b)) ^ 2 := by
    field_simp
    ring
  unfold rate
  rw [h, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  ring

/-- **An octave too high**: the number of § 9, `2e√(a² + b²)/(ab)`, is twice that of `p = q = 1`. -/
@[euler "E302, 249"]
theorem octave {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e : ℝ) :
    2 * e * √(a ^ 2 + b ^ 2) / (a * b) = 2 * rate e a b 1 1 := by
  have h := euler_mode ha hb e 1 1
  have h' := euler_mode ha hb e (1 / 2) (1 / 2)
  have h4 : (1 / 2 : ℝ) ^ 2 * a ^ 2 + (1 / 2) ^ 2 * b ^ 2 = (a ^ 2 + b ^ 2) * (1 / 2) ^ 2 := by ring
  rw [h4, sqrt_mul (by positivity), sqrt_sq (by norm_num)] at h'
  norm_num at h'
  rw [h']
  ring

/-- If `sin (μa) = 0` with `μ` and `a` positive, then `μ ≥ π/a`. -/
private theorem pi_div_le {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (h : sin (μ * a) = 0) :
    π / a ≤ μ := by
  rw [div_le_iff₀ ha]
  by_contra hlt
  exact (sin_pos_of_pos_of_lt_pi (mul_pos hμ ha) (not_le.1 hlt)).ne' h

/-- **The sound `p = q = 1` is the gravest** among the products `sin μx · sin νy` that are zero on
the edges: these make `e√(μ² + ν²)/π` vibrations a second. -/
@[euler "E302, 249"]
theorem gravest {e a b μ ν : ℝ} (he : 0 ≤ e) (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hν : 0 < ν)
    (h1 : sin (μ * a) = 0) (h2 : sin (ν * b) = 0) :
    rate e a b 1 1 ≤ e * √(μ ^ 2 + ν ^ 2) / π := by
  have hp := pi_pos
  have e1 : 1 / a ≤ μ / π := by
    rw [le_div_iff₀ hp]; simpa [div_eq_inv_mul] using pi_div_le ha hμ h1
  have e2 : 1 / b ≤ ν / π := by
    rw [le_div_iff₀ hp]; simpa [div_eq_inv_mul] using pi_div_le hb hν h2
  have e3 : √(μ ^ 2 + ν ^ 2) / π = √((μ / π) ^ 2 + (ν / π) ^ 2) := by
    rw [div_pow, div_pow, ← add_div, sqrt_div (by positivity), sqrt_sq hp.le]
  unfold rate
  rw [mul_div_assoc, e3]
  gcongr

end Euler.E302
