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
# Euler, E440: two strings joined end to end (§ V, p. 413)

Leonhard Euler, « Animadversiones in solutionem Bernoullianam de motu chordarum ex duabus partibus
diversae crassitiei compositarum », Novi Commentarii academiae scientiarum Petropolitanae 17 (1773),
pp. 410–421.

**What the page states.** Daniel Bernoulli asks that the two parts have a common tangent at the
point where they are joined. Euler sees no reason for it.

**What this file proves.** The part of the string within the distance `h` of the joint is drawn by
the tension `T` with the force `T(z'(h) − y'(−h))`, which is its mass, less than `mh`, times an
acceleration which is less than some number `K`. When this holds for all small `h` the two tangents
at the joint are the same (`page_413`).

**Limits.** The law of motion of the small part is a hypothesis, for the tension `T` and small
vibrations, as in Euler's own equations. The accelerations are supposed to have a bound.
-/

open Filter Topology

namespace Euler.E440

/-- **§ V, p. 413**: `s h` is the slope at the distance `h` before the joint and `r h` that after
it. -/
@[euler "E440, 413"]
theorem page_413 {T m K a b : ℝ} (hT : 0 < T) {s r : ℝ → ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 a))
    (hr : Tendsto r (𝓝[>] 0) (𝓝 b))
    (h : ∀ᶠ h in 𝓝[>] (0 : ℝ), |T * (r h - s h)| ≤ m * h * K) : a = b := by
  have h1 : Tendsto (fun h ↦ T * (r h - s h)) (𝓝[>] 0) (𝓝 (T * (b - a))) :=
    (hr.sub hs).const_mul T
  have h2 : Tendsto (fun h : ℝ ↦ m * h * K) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ ↦ m * h * K) (𝓝 0) (𝓝 (m * 0 * K)) :=
      (by fun_prop : Continuous fun h : ℝ ↦ m * h * K).tendsto 0
    simp only [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := tendsto_nhds_unique h1 (squeeze_zero_norm' h h2)
  have := (mul_eq_zero.1 h3).resolve_left hT.ne'
  linarith

end Euler.E440
