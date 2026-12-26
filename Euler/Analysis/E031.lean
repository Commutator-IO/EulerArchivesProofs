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
# Euler, E031: a factor `4` in the construction of Riccati's equation (§ 13, p. 241)

Leonhard Euler, « Constructio aequationis differentialis `ax^n dx = dy + y² dx` », Commentarii
academiae scientiarum Petropolitanae 6 (1738), pp. 231–246.

**What the page states.** With `c` for the number whose logarithm is `1`,
`S = ¼c^(q/2) ∫c^(−q) dq ∫c^(q/2) dq`, and the double integral is `−c^(−q/2) − ic^(−q) + k`.

**What this file proves.** The integral of `2c^(−q/2)` is `−4c^(−q/2)` and not `−c^(−q/2)`
(`page_241`). From the definition of `S` follows `4ddS − S dq² = dq²` (`definition`). The right
integral satisfies this, the printed one never does, whatever `i` and `k` are (`constant`).
-/

open Real

namespace Euler.E031

/-- **§ 13, p. 241**: the integral of `2c^(−q/2)`, and the differential of the printed one. -/
@[euler "E031, 241"]
theorem page_241 (q : ℝ) : HasDerivAt (fun q ↦ -4 * exp (-q / 2)) (2 * exp (-q / 2)) q ∧
    HasDerivAt (fun q ↦ -exp (-q / 2)) (1 / 2 * exp (-q / 2)) q := by
  have h : HasDerivAt (fun q : ℝ ↦ -q / 2) (-1 / 2) q := (hasDerivAt_id' q).fun_neg.div_const 2
  exact ⟨(h.exp.const_mul (-4)).congr_deriv (by ring), h.exp.fun_neg.congr_deriv (by ring)⟩

/-- **§ 13, p. 241**: what the definition of `S` requires; `U` is the inner integral, `V` the outer.
-/
@[euler "E031, 241"]
theorem definition {U V : ℝ → ℝ} (hU : ∀ q, HasDerivAt U (exp (q / 2)) q)
    (hV : ∀ q, HasDerivAt V (exp (-q) * U q) q) (q : ℝ) :
    let S := fun q ↦ 1 / 4 * exp (q / 2) * V q
    let S' := fun q ↦ 1 / 2 * S q + 1 / 4 * exp (-q / 2) * U q
    HasDerivAt S (S' q) q ∧ HasDerivAt S' (1 / 4 * (S q + 1)) q := by
  intro S S'
  have h : HasDerivAt (fun q : ℝ ↦ q / 2) (1 / 2) q := (hasDerivAt_id' q).div_const 2
  have h' : HasDerivAt (fun q : ℝ ↦ -q / 2) (-1 / 2) q := (hasDerivAt_id' q).fun_neg.div_const 2
  have e1 : exp (q / 2) * exp (-q) = exp (-q / 2) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (-q / 2) * exp (q / 2) = 1 := by rw [← exp_add, ← exp_zero]; congr 1; ring
  have d1 : HasDerivAt S (S' q) q := by
    refine ((h.exp.const_mul (1 / 4)).fun_mul (hV q)).congr_deriv ?_
    simp only [S, S']
    linear_combination 1 / 4 * U q * e1
  refine ⟨d1, ((d1.const_mul (1 / 2)).fun_add
    ((h'.exp.const_mul (1 / 4)).fun_mul (hU q))).congr_deriv ?_⟩
  simp only [S']
  linear_combination 1 / 4 * e2

/-- **§ 13, p. 241**: `S` with the double integral `−mc^(−q/2) − ic^(−q) + k` satisfies the
condition for `m = 4` only; the page has `m = 1`. -/
@[euler "E031, 241"]
theorem constant (m i k q : ℝ) :
    let S := fun q ↦ 1 / 4 * exp (q / 2) * (-m * exp (-q / 2) - i * exp (-q) + k)
    let S' := fun q ↦ 1 / 8 * (k * exp (q / 2) + i * exp (-q / 2))
    HasDerivAt S (S' q) q ∧ (HasDerivAt S' (1 / 4 * (S q + 1)) q ↔ m = 4) := by
  intro S S'
  have h : HasDerivAt (fun q : ℝ ↦ q / 2) (1 / 2) q := (hasDerivAt_id' q).div_const 2
  have h' : HasDerivAt (fun q : ℝ ↦ -q / 2) (-1 / 2) q := (hasDerivAt_id' q).fun_neg.div_const 2
  have e : ∀ q, S q = 1 / 4 * (k * exp (q / 2) - i * exp (-q / 2)) - m / 4 := by
    intro q
    have e1 : exp (q / 2) * exp (-q) = exp (-q / 2) := by rw [← exp_add]; congr 1; ring
    have e2 : exp (-q / 2) * exp (q / 2) = 1 := by rw [← exp_add, ← exp_zero]; congr 1; ring
    simp only [S]
    linear_combination -(1 / 4) * i * e1 - 1 / 4 * m * e2
  have d2 : HasDerivAt S' (1 / 16 * (k * exp (q / 2) - i * exp (-q / 2))) q :=
    (((h.exp.const_mul k).fun_add (h'.exp.const_mul i)).const_mul (1 / 8)).congr_deriv (by ring)
  constructor
  · rw [show S = fun q ↦ 1 / 4 * (k * exp (q / 2) - i * exp (-q / 2)) - m / 4 from funext e]
    exact ((((h.exp.const_mul k).fun_sub (h'.exp.const_mul i)).const_mul (1 / 4)).sub_const
      (m / 4)).congr_deriv (by simp only [S']; ring)
  · constructor
    · intro h1
      have := h1.unique d2
      rw [e] at this
      linarith
    · rintro rfl
      exact d2.congr_deriv (by rw [e]; ring)

end Euler.E031
