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
# Euler, E411: a bullet and a movable board (§ 34, pp. 434–435)

Leonhard Euler, « De ictu glandium contra tabulam explosarum », Novi Commentarii academiae
scientiarum Petropolitanae 15 (1771), pp. 414–436.

**What the pages state.** A bullet `M` of the speed `c` goes through a board `N` which is free to
move. The living force lost is given with `MM` for the product of the two masses.

**What this file proves.** Let `v` and `u` be the speeds at the end. Since `Mv + Nu = Mc`, the
living force lost is `MN(cc − (v − u)²)/(M + N)` (`page_435`). With `MM` it would be right only for
`N = M` or for no loss at all (`printed`).
-/

namespace Euler.E411

/-- **§ 34, p. 435**: the living force lost. -/
@[euler "E411, 435"]
theorem page_435 {M N c u v : ℝ} (hM : 0 < M) (hN : 0 < N) (h : M * v + N * u = M * c) :
    M * c ^ 2 - (M * v ^ 2 + N * u ^ 2) = M * N * (c ^ 2 - (v - u) ^ 2) / (M + N) := by
  rw [eq_div_iff (by positivity)]
  linear_combination -(M * v + N * u + M * c) * h

/-- **§ 34, p. 435**: when the printed `MM` is right. -/
@[euler "E411, 435"]
theorem printed {M N c u v : ℝ} (hM : 0 < M) (hN : 0 < N) :
    M * M * (c ^ 2 - (v - u) ^ 2) / (M + N) = M * N * (c ^ 2 - (v - u) ^ 2) / (M + N) ↔
      M = N ∨ c ^ 2 = (v - u) ^ 2 := by
  rw [div_left_inj₀ (by positivity), ← sub_eq_zero,
    show M * M * (c ^ 2 - (v - u) ^ 2) - M * N * (c ^ 2 - (v - u) ^ 2) =
      M * ((M - N) * (c ^ 2 - (v - u) ^ 2)) by ring, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]
  simp [hM.ne']

end Euler.E411
