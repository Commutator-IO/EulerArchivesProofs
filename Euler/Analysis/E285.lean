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
# Euler, E285: a converse that does not hold (§§ 22–25, pp. 181–182)

Leonhard Euler, « Investigatio functionum ex data differentialium conditione », Novi Commentarii
academiae scientiarum Petropolitanae 9 (1764), pp. 170–212.

**What the pages state.** If `dV/dx` is a function of `y` alone, then `V = Px + Y` with `P` and `Y`
functions of `y`, and `dV/dy = x ddV/dxdy + f(y)`. Conversely, Euler says in § 24, this last
equation makes `dV/dx` a function of `y` alone; § 25 says the same with `x` and `y` exchanged.

**What this file proves.** The first statement is true (`direct`). The converses are false, for
`V = xx` and for `V = yy` (`section_24`, `section_25`).

What the equation of § 24 does give is `V = xY + F(y) + X`, with a function `X` of `x` added
(`section_24_right`).
-/

namespace Euler.E285

/-- **§§ 22 and 23**: if `dV/dx = P(y)`, then `V = P(y)x + Y(y)`; and if `P` and `Y` have the
derivatives `P'` and `Y'`, then `dV/dy = xP' + Y'`. -/
@[euler "E285, 181"]
theorem direct {V : ℝ → ℝ → ℝ} {P : ℝ → ℝ} (h : ∀ x y, HasDerivAt (fun x ↦ V x y) (P y) x) :
    ∃ Y : ℝ → ℝ, (∀ x y, V x y = P y * x + Y y) ∧ ∀ x y P' Y', HasDerivAt P P' y →
      HasDerivAt Y Y' y → HasDerivAt (fun y ↦ V x y) (x * P' + Y') y := by
  have e (x y : ℝ) : V x y = P y * x + V 0 y := by
    have hd (x : ℝ) := (h x y).sub ((hasDerivAt_id x).const_mul (P y))
    have := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ (hd x).deriv.trans (by ring)) x 0
    simp only [Pi.sub_apply, id, mul_zero, sub_zero] at this
    linarith
  refine ⟨fun y ↦ V 0 y, e, fun x y P' Y' hP hY ↦ ?_⟩
  refine (((hP.mul_const x).add hY).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact .of_forall fun y ↦ e x y

/-- **§ 24** is false: for `V = xx` the equation `dV/dy = x ddV/dxdy + f(y)` holds with `f = 0`, but
`dV/dx = 2x` is not a function of `y` alone. -/
@[euler "E285, 182"]
theorem section_24 : ∃ V : ℝ → ℝ → ℝ, ∃ f : ℝ → ℝ,
    (∀ x y, deriv (fun y ↦ V x y) y = x * deriv (fun x ↦ deriv (fun y ↦ V x y) y) x + f y) ∧
      ¬ ∃ P : ℝ → ℝ, ∀ x y, deriv (fun x ↦ V x y) x = P y := by
  refine ⟨fun x _ ↦ x ^ 2, fun _ ↦ 0, by simp, ?_⟩
  rintro ⟨P, h⟩
  have h0 := h 0 0
  have h1 := h 1 0
  norm_num at h0 h1
  linarith

/-- **§ 25** is false, for `V = yy`. -/
@[euler "E285, 182"]
theorem section_25 : ∃ V : ℝ → ℝ → ℝ, ∃ f : ℝ → ℝ,
    (∀ x y, deriv (fun x ↦ V x y) x = y * deriv (fun y ↦ deriv (fun x ↦ V x y) x) y + f x) ∧
      ¬ ∃ Q : ℝ → ℝ, ∀ x y, deriv (fun y ↦ V x y) y = Q x := by
  refine ⟨fun _ y ↦ y ^ 2, fun _ ↦ 0, by simp, ?_⟩
  rintro ⟨Q, h⟩
  have h0 := h 0 0
  have h1 := h 0 1
  norm_num at h0 h1
  linarith

/-- **§ 24**, put right: `W` is `dV/dy`. If `W = x dW/dx + f(y)`, then `V = xY(y) + F(y) + X(x)`. -/
@[euler "E285, 182"]
theorem section_24_right {V W W' : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hV : ∀ x y, HasDerivAt (fun y ↦ V x y) (W x y) y)
    (hW : ∀ x y, HasDerivAt (fun x ↦ W x y) (W' x y) x) (h : ∀ x y, W x y = x * W' x y + f y) :
    ∃ Y F X : ℝ → ℝ, ∀ x y, V x y = x * Y y + F y + X x := by
  -- `W − f` is `x` times its derivative at `0`
  have lin (x y : ℝ) : W x y = x * W' 0 y + f y := by
    have hd (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun x ↦ (W x y - f y) / x) 0 x :=
      (((hW x y).sub_const (f y)).div (hasDerivAt_id' x) hx).congr_deriv (by
        rw [h x y]
        field_simp
        ring)
    have h0 : W 0 y = f y := by simpa using h 0 y
    have ht : Filter.Tendsto (fun x ↦ (W x y - f y) / x) (nhdsWithin 0 {0}ᶜ) (nhds (W' 0 y)) := by
      have := hasDerivAt_iff_tendsto_slope.1 (hW 0 y)
      refine this.congr fun x ↦ ?_
      rw [slope_def_field, h0, sub_zero]
    have side (s : Set ℝ) (hs : Convex ℝ s) (ho : IsOpen s) (h0s : (0 : ℝ) ∉ s)
        (hne : (nhdsWithin (0 : ℝ) s).NeBot) (hx : x ∈ s) : (W x y - f y) / x = W' 0 y := by
      have hc : ∀ z ∈ s, (W z y - f y) / z = (W x y - f y) / x := fun z hz ↦
        hs.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun x ↦ (W x y - f y) / x)
          (fun z hz ↦ (hd z (ne_of_mem_of_not_mem hz h0s)).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by
            rw [fderivWithin_of_isOpen ho hz]
            ext
            simp [(hd z (ne_of_mem_of_not_mem hz h0s)).deriv]) hz hx
      have h1 := ht.mono_left (nhdsWithin_mono (0 : ℝ) (fun z hz ↦ ne_of_mem_of_not_mem hz h0s :
        s ⊆ {0}ᶜ))
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
      filter_upwards [self_mem_nhdsWithin] with z hz using (hc z hz).symm
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have := side (Set.Iio 0) (convex_Iio 0) isOpen_Iio (by simp) inferInstance hx
      rw [div_eq_iff hx.ne] at this
      linear_combination this
    · simpa using h0
    · have := side (Set.Ioi 0) (convex_Ioi 0) isOpen_Ioi (by simp) inferInstance hx
      rw [div_eq_iff hx.ne'] at this
      linear_combination this
  refine ⟨fun y ↦ V 1 y - V 0 y, fun y ↦ V 0 y, fun x ↦ V x 0 - x * (V 1 0 - V 0 0) - V 0 0,
    fun x y ↦ ?_⟩
  have hd (y : ℝ) : HasDerivAt (fun y ↦ V x y - x * (V 1 y - V 0 y) - V 0 y) 0 y :=
    (((hV x y).sub (((hV 1 y).sub (hV 0 y)).const_mul x)).sub (hV 0 y)).congr_deriv (by
      rw [lin x y, lin 1 y, lin 0 y]
      ring)
  have := is_const_of_deriv_eq_zero (fun y ↦ (hd y).differentiableAt) (fun y ↦ (hd y).deriv) y 0
  linear_combination this

end Euler.E285
