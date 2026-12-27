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
# Euler, E590: every imaginary quantity is `a + b√−1` (Theorem I, § 8, pp. 81–82)

Leonhard Euler, « Theoremata quaedam analytica, quorum demonstratio adhuc desideratur », Opuscula
analytica 2 (1785), pp. 76–90.

**What the page states.** « Omnes plane quantitates imaginariae, quaecunque in calculo analytico
occurrere possunt, ad hanc formam simplicissimam `a + b√−1` ita reuocari possunt », with `a` and `b`
real.

**What this file proves.** For the quantities of algebra. Let a field contain the real numbers and a
square root `i` of `−1`. Each of its elements that is the root of an equation with real coefficients
is `a + bi` (`theorem_one`). This is applied from Mathlib, where the complex numbers are
algebraically closed.

**Limits.** « Quaecunque in calculo analytico occurrere possunt » has no exact sense. The
logarithms, the arcs and the powers that Euler also has in mind are not treated.-/

open Polynomial

namespace Euler.E590

/-- **Theorem I**, for the roots of equations with real coefficients. -/
@[euler "E590, 81–82"]
theorem theorem_one {K : Type*} [Field K] [Algebra ℝ K] {i : K} (hi : i ^ 2 = -1) {z : K}
    (hz : IsAlgebraic ℝ z) : ∃ a b : ℝ, z = algebraMap ℝ K a + algebraMap ℝ K b * i := by
  obtain ⟨f, hf0, hf⟩ := hz
  let φ : ℂ →ₐ[ℝ] K := Complex.lift ⟨i, by rw [← pow_two, hi]⟩
  -- the equation splits into linear factors over the complex numbers
  have hs := (IsAlgClosed.splits (f.map (algebraMap ℝ ℂ))).map φ.toRingHom
  have hm : (f.map (algebraMap ℝ ℂ)).map φ.toRingHom = f.map (algebraMap ℝ K) := by
    rw [Polynomial.map_map]
    congr 1
    exact φ.comp_algebraMap
  obtain ⟨w, hw⟩ : ∃ w : ℂ, φ w = z := by
    have h0 : f.map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hf0
    have hr := (IsAlgClosed.splits (f.map (algebraMap ℝ ℂ))).roots_map φ.toRingHom
    have hz : z ∈ ((f.map (algebraMap ℝ ℂ)).map φ.toRingHom).roots := by
      rw [mem_roots (by rwa [Ne, Polynomial.map_eq_zero]), hm, IsRoot, eval_map_algebraMap, hf]
    rw [hr, Multiset.mem_map] at hz
    obtain ⟨w, -, hw⟩ := hz
    exact ⟨w, hw⟩
  refine ⟨w.re, w.im, ?_⟩
  rw [← hw]
  simp [φ, Complex.lift_apply, Algebra.smul_def]

end Euler.E590
