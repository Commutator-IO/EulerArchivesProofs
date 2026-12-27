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
# Euler, E101: logarithms are neither rational nor irrational (§ 105, pp. 74–75)

Leonhard Euler, *Introductio in analysin infinitorum*, tomus primus, Lausanne 1748, chapter VI,
« De quantitatibus exponentialibus ac logarithmis ».

**What the page states.** The logarithm of a number `b` that is not a power of the base `a` is no
rational number; nor is it an irrational number such as `√n`, for `a^√n = b` is impossible when `a`
and `b` are rational. Such logarithms are rightly called transcendental.

**What this file proves.** Both statements follow from the theorem of Gelfond and Schneider (1934):
for `b` no power of `a` with a rational exponent, the logarithm is transcendental
(`logb_transcendental`), and `a^√n ≠ b` when `n` is not a square (`rpow_sqrt_ne`).

**Limits.** The theorem of Gelfond and Schneider is a hypothesis here (`GelfondSchneider`), not
proved. It is not in Mathlib. « Power » has to be taken with rational exponents: `2` is no whole
power of `4`, and its logarithm is `1/2`.
-/

namespace Euler.E101

/-- The theorem of Gelfond and Schneider for real numbers, a hypothesis of this file. -/
def GelfondSchneider : Prop :=
  ∀ α β : ℝ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → 0 < α → α ≠ 1 → Irrational β →
    Transcendental ℚ (α ^ β)

/-- **§ 105**: if the rational number `b` is not a power of the rational number `a`, its logarithm
is transcendental. -/
@[euler "E101, 74–75"]
theorem logb_transcendental (hGS : GelfondSchneider) {a b : ℚ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hb : 0 < b) (h : ∀ q : ℚ, (a : ℝ) ^ (q : ℝ) ≠ b) : Transcendental ℚ (Real.logb a b) := by
  intro halg
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1' : (a : ℝ) ≠ 1 := by exact_mod_cast ha1
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e : (a : ℝ) ^ Real.logb a b = b := Real.rpow_logb ha' ha1' hb'
  have hirr : Irrational (Real.logb a b) := by
    rintro ⟨q, hq⟩
    exact h q (by rw [hq, e])
  have ht := hGS a _ (isAlgebraic_algebraMap a) halg ha' ha1' hirr
  rw [e] at ht
  exact ht (isAlgebraic_algebraMap b)

/-- **§ 105**: `a^√n = b` is impossible for rational `a` and `b` when `n` is not a square. -/
@[euler "E101, 74–75"]
theorem rpow_sqrt_ne (hGS : GelfondSchneider) {a b : ℚ} {n : ℕ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hn : ¬ IsSquare n) : (a : ℝ) ^ √(n : ℝ) ≠ b := by
  intro e
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1' : (a : ℝ) ≠ 1 := by exact_mod_cast ha1
  have hs : IsAlgebraic ℚ √(n : ℝ) := by
    refine IsAlgebraic.of_pow two_pos ?_
    rw [Real.sq_sqrt n.cast_nonneg]
    exact isAlgebraic_natCast n
  have ht := hGS a _ (isAlgebraic_algebraMap a) hs ha' ha1' (irrational_sqrt_natCast_iff.2 hn)
  rw [e] at ht
  exact ht (isAlgebraic_algebraMap b)

end Euler.E101
