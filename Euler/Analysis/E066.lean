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
# Euler, E066: an orbit close to a parabola (§ 30, p. 27)

Leonhard Euler, « Theoria motuum planetarum et cometarum », Berlin 1744.

**What the page states.** With `t = tang ½v` and `δ = 2a − b` the area is
`∫aabb dt(1 + tt)/(b + δtt)²`. For a small `δ` Euler finds the series `aa(t + ⅓t³ − …)`, the other
terms being of the fifth order and higher in `t`.

**What this file proves.** The coefficient of `t³` is `1/3 − 2δ/(3b)` (`page_27`). It is `1/3` only
for the parabola (`printed`).
-/

open Filter Topology

namespace Euler.E066

/-- The element of the area divided by `aa`, that is `bb(1 + tt)/(b + δtt)²`. -/
noncomputable def element (b δ t : ℝ) : ℝ := b ^ 2 * (1 + t ^ 2) / (b + δ * t ^ 2) ^ 2

/-- **§ 30, p. 27**: `F` is the area from the perihelion divided by `aa`. -/
@[euler "E066, 27"]
theorem page_27 {b δ : ℝ} (hb : 0 < b) {F : ℝ → ℝ} (h0 : F 0 = 0)
    (hF : ∀ᶠ t in 𝓝 0, HasDerivAt F (element b δ t) t) :
    Tendsto (fun t ↦ (F t - t) / t ^ 3) (𝓝[≠] 0) (𝓝 (1 / 3 - 2 * δ / (3 * b))) := by
  have hc : ContinuousAt (fun t : ℝ ↦ b + δ * t ^ 2) 0 := by fun_prop
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), b + δ * t ^ 2 ≠ 0 := hc.eventually_ne (by simpa using hb.ne')
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun t ↦ element b δ t - 1)
    (g' := fun t ↦ 3 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hF.filter_mono nhdsWithin_le_nhds] with t ht
    exact ht.sub (hasDerivAt_id' t)
  · exact Eventually.of_forall fun t ↦ by simpa using hasDerivAt_pow 3 t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ 0 := ht
    positivity
  · have := (hF.self_of_nhds.continuousAt.sub continuousAt_id).tendsto
    simp only [Pi.sub_apply, id, h0, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have : ContinuousAt (fun t : ℝ ↦ t ^ 3) 0 := by fun_prop
    have := this.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have c : ContinuousAt
        (fun t : ℝ ↦ (b ^ 2 - 2 * b * δ - δ ^ 2 * t ^ 2) / (3 * (b + δ * t ^ 2) ^ 2)) 0 := by
      fun_prop (disch := simp [hb.ne'])
    have l := c.tendsto
    have e : (b ^ 2 - 2 * b * δ - δ ^ 2 * 0 ^ 2) / (3 * (b + δ * 0 ^ 2) ^ 2) =
        1 / 3 - 2 * δ / (3 * b) := by
      rw [zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, sub_zero]
      field_simp
    rw [e] at l
    refine (l.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hne.filter_mono nhdsWithin_le_nhds] with t ht h1
    have : t ≠ 0 := ht
    unfold element
    field_simp
    ring

/-- **§ 30, p. 27**: the printed coefficient `1/3`. -/
@[euler "E066, 27"]
theorem printed {b δ : ℝ} (hb : 0 < b) : 1 / 3 - 2 * δ / (3 * b) = 1 / 3 ↔ δ = 0 := by
  constructor
  · intro h
    have : 2 * δ / (3 * b) = 0 := by linarith
    simpa [hb.ne'] using this
  · rintro rfl
    simp

end Euler.E066
