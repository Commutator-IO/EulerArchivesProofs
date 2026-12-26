/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.NumberTheory.E798
import Euler.Attr

@[expose] public section

/-!
# Euler, E152: amicable numbers with different powers of a common prime (p. 38)

Leonhard Euler, « De numeris amicabilibus », Opuscula varii argumenti 2 (1750), pp. 23–107.

**What the page states.** It is not known whether there are amicable numbers without a common
factor, or whose common part has different powers of the same prime in the two numbers.

**What this file proves.** The second kind exists: `1184 = 2⁵·37` and `1210 = 2·5·11²` are amicable
(`different_powers`). Euler does not have this pair.

**Limits.** Whether two amicable numbers can be prime to each other is an open question.
-/

namespace Euler.E152

/-- **p. 38**: `1184` and `1210` are amicable, and `2` enters them with the exponents `5` and
`1`. -/
@[euler "E152, 38"]
theorem different_powers : E798.Amicable 1184 1210 ∧ 1184 = 2 ^ 5 * 37 ∧ 1210 = 2 * 5 * 11 ^ 2 := by
  refine ⟨⟨?_, ?_⟩, by norm_num, by norm_num⟩ <;> decide +kernel

end Euler.E152
