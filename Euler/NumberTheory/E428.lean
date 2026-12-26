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
# Euler, E428: two sums of two fourth powers that are equal (§§ 7 and 8, p. 69)

Leonhard Euler, « Observationes circa bina biquadrata, quorum summam in duo alia biquadrata
resolvere liceat », Novi Commentarii academiae scientiarum Petropolitanae 17 (1773), pp. 64–69.

**What the page states.** `2219449⁴ + 555617⁴ = 1584749⁴ + 2061283⁴`. A second solution is `477069`,
`8497`, `310319`, `428397`, and these seem to be the least numbers that satisfy.

**What this file proves.** The first solution is right (`first`). The second is false
(`second_false`): in `8·169² + 200·2447` the last product was added twice (`slip`). The method gives
`12231⁴ + 2903⁴ = 10381⁴ + 10203⁴` (`second_corrected`). These are not the least either, for
`133⁴ + 134⁴ = 59⁴ + 158⁴` (`smaller`).

**Already known.** Euler corrected himself in E776, where the numbers `59`, `158`, `133`, `134`
appear.

**Limits.** That `59`, `133`, `134`, `158` are the least of all is not proved here.
-/

namespace Euler.E428

/-- **p. 69, § 7**: the first solution. -/
@[euler "E428, 69"]
theorem first : 2219449 ^ 4 + 555617 ^ 4 = 1584749 ^ 4 + 2061283 ^ 4 := by norm_num

/-- **p. 69, § 8**: the second is false. -/
@[euler "E428, 69"]
theorem second_false : 477069 ^ 4 + 8497 ^ 4 ≠ 310319 ^ 4 + 428397 ^ 4 := by norm_num

/-- **p. 69, § 8**: where the number `150911` comes from, and the right one, `89736`. -/
@[euler "E428, 69"]
theorem slip : 8 * 169 ^ 2 + 200 * 2447 = 8 * 89736 ∧
    8 * 169 ^ 2 + 2 * (200 * 2447) = 8 * 150911 := by norm_num

/-- **p. 69, § 8**, corrected. -/
@[euler "E428, 69"]
theorem second_corrected : 12231 ^ 4 + 2903 ^ 4 = 10381 ^ 4 + 10203 ^ 4 := by norm_num

/-- **p. 69, § 8**: much smaller numbers. -/
@[euler "E428, 69"]
theorem smaller : 133 ^ 4 + 134 ^ 4 = 59 ^ 4 + 158 ^ 4 := by norm_num

end Euler.E428
