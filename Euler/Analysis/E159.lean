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
# Euler, E159: a thread with a small weight on it (§ 45, p. 159)

Leonhard Euler, « De motu oscillatorio corporum flexibilium », Commentarii academiae scientiarum
Petropolitanae 13 (1751), pp. 124–166.

**What the page states.** The length `f` of the simple pendulum satisfies
`6Pffk − 6Paf(b + k) + 3Fabf + Faa(b + k) = 0`. When `F` is very small against `P` it is, nearly,
`f = a(b + k)/k + Fa(3b + k)/6Pk`.

**What this file proves.** The correction must be subtracted. With the sign changed the equation is
satisfied up to a term with `FF` (`corrected`). With the printed one there remains the term
`2Faa(b + k)(3b + k)/k` of the first order (`page_159`).
-/

namespace Euler.E159

/-- The left side of the equation of § 45. -/
noncomputable def eqn (P F a b k f : ℝ) : ℝ :=
  6 * P * f ^ 2 * k - 6 * P * a * f * (b + k) + 3 * F * a * b * f + F * a ^ 2 * (b + k)

/-- **§ 45, p. 159**: with the sign `−` what remains is of the second order in `F`. -/
@[euler "E159, 159"]
theorem corrected {P F a b k : ℝ} (hP : P ≠ 0) (hk : k ≠ 0) :
    eqn P F a b k (a * (b + k) / k - F * a * (3 * b + k) / (6 * P * k)) =
      F ^ 2 * (a ^ 2 * (3 * b + k) / (6 * P)) := by
  unfold eqn
  field_simp
  ring

/-- **§ 45, p. 159**: with the printed sign a term of the first order remains. -/
@[euler "E159, 159"]
theorem page_159 {P F a b k : ℝ} (hP : P ≠ 0) (hk : k ≠ 0) :
    eqn P F a b k (a * (b + k) / k + F * a * (3 * b + k) / (6 * P * k)) =
      F * (2 * a ^ 2 * (b + k) * (3 * b + k) / k) +
      F ^ 2 * (a ^ 2 * (3 * b + k) * (6 * b + k) / (6 * P * k)) := by
  unfold eqn
  field_simp
  ring

end Euler.E159
