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
# Euler, E609: ellipses cut at right angles by algebraic curves (pp. 32–36, 45)

Leonhard Euler, « Considerationes super traiectoriis tam rectangulis quam obliquangulis », Nova
Acta academiae scientiarum Petropolitanae 1 (1787).

**What the pages state.** To find families of algebraic curves `P = a` with algebraic trajectories,
Euler asks that `dP = p dx + q dy` and `q dx − p dy` be integrable each by itself (§ 52), and calls
the solution he draws from this « maxime generalem » (§ 57). Having found only parabolas among the
conics he tries, he concludes that no ellipses satisfy the problem (§ 71).

**What this file proves.** Ellipses do: `xx + 2yy = a` are cut at right angles by the parabolas
`y = bxx`, one of each through every point outside `x = 0` (`ellipses`, `one_of_each`). They
escape Euler's solution. Its two conditions make `P` satisfy `∂²P/∂x² + ∂²P/∂y² = 0`, and no
function of `xx + 2yy` does so but the constants, in whatever way the parameter is chosen
(`not_general`).

**The solution itself (§§ 52–54).** When `dP = p dx + q dy` and `dQ = q dx − p dy`, the curves
`P = a` are cut by the curves `P − δQ = b` at the angle of tangent `δ` (`section_52`). The two
conditions say that `P − Q√−1` is a differentiable function of `x + y√−1` (`section_54`), and so
`∂²P/∂x² + ∂²P/∂y² = 0` (`section_53`).
-/

namespace Euler.E609

/-- **§ 71** does not hold: where an ellipse `xx + 2yy = a` and a parabola `y = bxx` meet, outside
the axis `x = 0`, the product of their slopes is `−1`. -/
@[euler "E609, 45"]
theorem ellipses {a b x₀ m n : ℝ} {y w : ℝ → ℝ} (hy : HasDerivAt y m x₀) (hw : HasDerivAt w n x₀)
    (h1 : ∀ x, x ^ 2 + 2 * y x ^ 2 = a) (h2 : ∀ x, w x = b * x ^ 2) (h : y x₀ = w x₀)
    (hx : x₀ ≠ 0) : m * n = -1 := by
  have e1 : 2 * x₀ + 4 * y x₀ * m = 0 := by
    have d : HasDerivAt (fun x ↦ x ^ 2 + 2 * y x ^ 2) (2 * x₀ + 4 * y x₀ * m) x₀ := by
      convert (hasDerivAt_pow 2 x₀).add ((hy.pow 2).const_mul 2) using 1
      push_cast
      ring
    rw [funext h1] at d
    exact d.unique (hasDerivAt_const x₀ a)
  have e2 : n = 2 * b * x₀ := by
    have d : HasDerivAt w (2 * b * x₀) x₀ := by
      rw [funext h2]
      convert (hasDerivAt_pow 2 x₀).const_mul b using 1
      push_cast
      ring
    exact hw.unique d
  have e3 : n * x₀ = 2 * y x₀ := by rw [h, h2, e2]; ring
  have : x₀ * (m * n + 1) = 0 := by linear_combination m * e3 + e1 / 2
  linarith [(mul_eq_zero.1 this).resolve_left hx]

/-- One ellipse and one parabola pass through each point outside the axis `x = 0`. -/
@[euler "E609, 45"]
theorem one_of_each {x y : ℝ} (hx : x ≠ 0) :
    (∃! a, x ^ 2 + 2 * y ^ 2 = a) ∧ ∃! b, y = b * x ^ 2 :=
  ⟨⟨_, rfl, fun _ h ↦ h.symm⟩, y / x ^ 2, by field_simp, fun b h ↦ by rw [h]; field_simp⟩

/-- The second derivative of `φ (c s² + k)` in `s`. -/
theorem second_deriv {φ φ₁ φ₂ : ℝ → ℝ} (h1 : ∀ t, 0 < t → HasDerivAt φ (φ₁ t) t)
    (h2 : ∀ t, 0 < t → HasDerivAt φ₁ (φ₂ t) t) {c k s : ℝ} (hs : 0 < c * s ^ 2 + k) :
    deriv (deriv fun u ↦ φ (c * u ^ 2 + k)) s =
      2 * c * φ₁ (c * s ^ 2 + k) + 4 * c ^ 2 * s ^ 2 * φ₂ (c * s ^ 2 + k) := by
  have i : ∀ u : ℝ, HasDerivAt (fun u ↦ c * u ^ 2 + k) (2 * c * u) u := fun u ↦ by
    convert ((hasDerivAt_pow 2 u).const_mul c).add_const k using 1
    push_cast
    ring
  have ev : ∀ᶠ u in nhds s, 0 < c * u ^ 2 + k :=
    (i s).continuousAt.eventually (lt_mem_nhds hs)
  have e : deriv (fun u ↦ φ (c * u ^ 2 + k)) =ᶠ[nhds s]
      fun u ↦ φ₁ (c * u ^ 2 + k) * (2 * c * u) :=
    ev.mono fun u hu ↦ ((h1 _ hu).comp u (i u)).deriv
  rw [e.deriv_eq]
  have j : HasDerivAt (fun u : ℝ ↦ 2 * c * u) (2 * c) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * c)
  have d := ((h2 _ hs).comp s (i s)).mul j
  refine (d.deriv).trans ?_
  simp only [Function.comp_apply]
  ring

/-- **§ 57** is not « maxime generalis »: a function `P` of `xx + 2yy` that satisfies
`∂²P/∂x² + ∂²P/∂y² = 0`, as § 53 requires, is constant. -/
@[euler "E609, 35"]
theorem not_general {φ φ₁ φ₂ : ℝ → ℝ} (h1 : ∀ t, 0 < t → HasDerivAt φ (φ₁ t) t)
    (h2 : ∀ t, 0 < t → HasDerivAt φ₁ (φ₂ t) t)
    (h : ∀ x y : ℝ, 0 < x ^ 2 + 2 * y ^ 2 →
      deriv (deriv fun u ↦ φ (u ^ 2 + 2 * y ^ 2)) x +
        deriv (deriv fun u ↦ φ (x ^ 2 + 2 * u ^ 2)) y = 0) :
    ∀ s t, 0 < s → 0 < t → φ s = φ t := by
  have key : ∀ x y : ℝ, 0 < x ^ 2 + 2 * y ^ 2 →
      6 * φ₁ (x ^ 2 + 2 * y ^ 2) + (4 * x ^ 2 + 16 * y ^ 2) * φ₂ (x ^ 2 + 2 * y ^ 2) = 0 := by
    intro x y hxy
    have e1 := second_deriv h1 h2 (c := 1) (k := 2 * y ^ 2) (s := x) (by linarith)
    have e2 := second_deriv h1 h2 (c := 2) (k := x ^ 2) (s := y) (by linarith)
    simp only [one_mul] at e1
    have e3 := h x y hxy
    simp only [add_comm (x ^ 2)] at e3 ⊢
    simp only [add_comm _ (2 * y ^ 2)] at e1 e3
    rw [e1] at e3
    rw [add_comm (x ^ 2)] at *
    rw [e2] at e3
    linarith
  have zero : ∀ t, 0 < t → φ₁ t = 0 := by
    intro t ht
    have a := key (√t) 0 (by rw [Real.sq_sqrt ht.le]; linarith)
    have b := key 0 (√(t / 2)) (by rw [Real.sq_sqrt (by linarith)]; linarith)
    rw [Real.sq_sqrt ht.le] at a
    rw [Real.sq_sqrt (by linarith)] at b
    rw [show t + 2 * (0 : ℝ) ^ 2 = t by ring] at a
    rw [show (0 : ℝ) ^ 2 + 2 * (t / 2) = t by ring] at b
    linarith
  intro s t hs ht
  refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun u hu ↦ (h1 u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ ?_) hs ht
  have := (h1 u hu).hasFDerivAt.hasFDerivWithinAt (s := Set.Ioi 0)
  rw [this.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hu), zero u hu]
  ext
  simp

open Complex in
/-- **§ 54**: the two conditions of § 53 say that `P − Q√−1` is a function of `x + y√−1`. -/
@[euler "E609, 34"]
theorem section_54 {P Q p q : ℂ → ℝ} :
    ((∀ z, HasFDerivAt P (p z • reCLM + q z • imCLM) z) ∧
      ∀ z, HasFDerivAt Q (q z • reCLM - p z • imCLM) z) ↔
    ∀ z, HasDerivAt (fun z ↦ (P z : ℂ) - Q z * I) (p z - q z * I) z := by
  constructor
  · rintro ⟨h1, h2⟩ z
    have h3 := ((ofRealCLM.hasFDerivAt.comp z (h1 z)).sub
      ((ofRealCLM.hasFDerivAt.comp z (h2 z)).mul_const I))
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hasFDerivAt_of_restrictScalars ℝ h3 ?_)
    ext w
    have e := re_add_im w
    simp
    linear_combination (-(p z - q z * I)) * e - (w.im * q z : ℂ) * I_sq
  · intro h
    have key (z : ℂ) := (h z).hasFDerivAt.restrictScalars ℝ
    constructor
    · intro z
      have h3 := reCLM.hasFDerivAt.comp z (key z)
      refine (h3.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)).congr_fderiv ?_
      · simp
      · ext w
        simp
        ring
    · intro z
      have h3 := (imCLM.hasFDerivAt.comp z (key z)).neg
      refine (h3.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)).congr_fderiv ?_
      · simp
      · ext w
        simp
        ring

open Complex in
/-- **§ 53**: the two conditions give `∂p/∂x + ∂q/∂y = 0`, that is
`∂²P/∂x² + ∂²P/∂y² = 0`. -/
@[euler "E609, 33"]
theorem section_53 {P Q p q : ℂ → ℝ} (h1 : ∀ z, HasFDerivAt P (p z • reCLM + q z • imCLM) z)
    (h2 : ∀ z, HasFDerivAt Q (q z • reCLM - p z • imCLM) z) (x y : ℝ) :
    ∃ r : ℝ, HasDerivAt (fun x : ℝ ↦ p (x + y * I)) r x ∧
      HasDerivAt (fun y : ℝ ↦ q (x + y * I)) (-r) y := by
  have h := section_54.1 ⟨h1, h2⟩
  have hd : Differentiable ℂ fun z ↦ (P z : ℂ) - Q z * I := fun z ↦ (h z).differentiableAt
  have hd' : Differentiable ℂ fun z ↦ (p z : ℂ) - q z * I := by
    have h3 : (fun z ↦ (p z : ℂ) - q z * I) = deriv fun z ↦ (P z : ℂ) - Q z * I :=
      funext fun z ↦ (h z).deriv.symm
    rw [h3]
    exact fun z ↦ (hd.analyticAt z).deriv.differentiableAt
  have h4 := (hd' (x + y * I)).hasDerivAt
  set D := deriv (fun z ↦ (p z : ℂ) - q z * I) (x + y * I)
  refine ⟨D.re, ?_, ?_⟩
  · have h5 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + y * I) 1 x :=
      (ofRealCLM.hasDerivAt (x := x)).add_const _
    have h6 := reCLM.hasFDerivAt.comp_hasDerivAt x (h4.comp x h5)
    refine (h6.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)).congr_deriv ?_ <;> simp
  · have h5 : HasDerivAt (fun y : ℝ ↦ (x : ℂ) + y * I) I y := by
      simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    have h6 := (imCLM.hasFDerivAt.comp_hasDerivAt y (h4.comp y h5)).neg
    refine (h6.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)).congr_deriv ?_ <;> simp

/-- **§ 52**: `(v₁, v₂)` is the direction of the curve `P = a`, and `(w₁, w₂)` that of the curve
`P − δQ = b`. The tangent of the angle from the one to the other is `δ`. -/
@[euler "E609, 32, 33"]
theorem section_52 {p q δ v₁ v₂ w₁ w₂ : ℝ} (h0 : p ≠ 0 ∨ q ≠ 0) (hv : p * v₁ + q * v₂ = 0)
    (hw : (p * w₁ + q * w₂) - δ * (q * w₁ - p * w₂) = 0) :
    v₁ * w₂ - v₂ * w₁ = δ * (v₁ * w₁ + v₂ * w₂) := by
  have hs : p ^ 2 + q ^ 2 ≠ 0 := by
    rcases h0 with h | h <;> positivity
  refine mul_left_cancel₀ hs ?_
  linear_combination (p * w₂ - q * w₁ - δ * (p * w₁ + q * w₂)) * hv +
    (q * v₁ - p * v₂) * hw

end Euler.E609
