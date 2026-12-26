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
# Euler, E245: areas that are algebraic for given abscissas (§ 9, pp. 94–96)

Leonhard Euler, « De methodo Diophanteae analoga in analysi infinitorum », Novi Commentarii
academiae scientiarum Petropolitanae 5 (1760).

**What the pages state.** Given abscissas `a, b, c, …`, let `S` be a function of `x` with no other
real zeros, `z = x + S`, and `v` the same function of `z` as `u` is of `x`. The curve with the
ordinate `dP/dx + u − v dz/dx` has the area `P + ∫ u dx − ∫ v dz`, which is `P` for `x = a, b, c,
…`; in this way, Euler says, the curve has exactly as many such areas as one wishes, « neque
plures, neque pauciores ».

**What this file proves.** There may be more. For `u = 2x/(1 + xx)`, whose integral is
`log(1 + xx)`, and `S = x(a − x)`, the area is `P` for the abscissa `a + 2` as well, which is not a
zero of `S` (`section_9`).

**Limits.** That the construction gives the areas asked for is plain and is not repeated here.
-/

namespace Euler.E245

open Real intervalIntegral

/-- `u = 2x/(1 + xx)`. -/
noncomputable def u (x : ℝ) : ℝ := 2 * x / (1 + x ^ 2)

/-- `z = x + S`, with `S = x(a − x)`. -/
def z (a x : ℝ) : ℝ := x + x * (a - x)

/-- **§ 9** gives an area too many: the part `∫ u dx − ∫ v dz` vanishes for `x = a + 2`, where `S`
is not zero, as for `x = a`. -/
@[euler "E245, 96"]
theorem section_9 {a : ℝ} (ha : 0 < a) :
    (∀ X, ∫ x in (0 : ℝ)..X, (u x - u (z a x) * deriv (z a) x) =
      log (1 + X ^ 2) - log (1 + z a X ^ 2)) ∧
    ∫ x in (0 : ℝ)..a, (u x - u (z a x) * deriv (z a) x) = 0 ∧
    ∫ x in (0 : ℝ)..(a + 2), (u x - u (z a x) * deriv (z a) x) = 0 ∧
    (a + 2) * (a - (a + 2)) ≠ 0 := by
  have dz (x : ℝ) : HasDerivAt (z a) (1 + (a - 2 * x)) x := by
    refine ((hasDerivAt_id x).add ((hasDerivAt_id x).mul
      ((hasDerivAt_id x).const_sub a))).congr_deriv ?_
    simp only [id]
    ring
  have dl (x : ℝ) : HasDerivAt (fun x ↦ log (1 + x ^ 2)) (u x) x := by
    refine (((hasDerivAt_pow 2 x).const_add 1).log (by positivity)).congr_deriv ?_
    rw [u]
    norm_num
  have cz : Continuous (z a) := by unfold z; fun_prop
  have cu : Continuous u := by
    unfold u
    exact (by fun_prop : Continuous fun x : ℝ ↦ 2 * x).div (by fun_prop) fun x ↦ by positivity
  have key (X : ℝ) : ∫ x in (0 : ℝ)..X, (u x - u (z a x) * deriv (z a) x) =
      log (1 + X ^ 2) - log (1 + z a X ^ 2) := by
    simp_rw [fun x ↦ (dz x).deriv]
    rw [integral_eq_sub_of_hasDerivAt (f := fun x ↦ log (1 + x ^ 2) - log (1 + z a x ^ 2))
      (fun x _ ↦ (dl x).sub ((dl (z a x)).comp x (dz x)))
      ((cu.sub ((cu.comp cz).mul (by fun_prop))).intervalIntegrable _ _)]
    simp [z]
  refine ⟨key, ?_, ?_, ?_⟩
  · rw [key, z]
    simp
  · rw [key, z, show a + 2 + (a + 2) * (a - (a + 2)) = -(a + 2) by ring, neg_sq, sub_self]
  · rw [show (a + 2) * (a - (a + 2)) = -(2 * (a + 2)) by ring]
    exact neg_ne_zero.2 (by positivity)

end Euler.E245
