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
# Euler, E702: A² + B² and A² + NB² both squares (§§ 2, 21 and 32, pp. 78, 87 and 91)

Leonhard Euler, « De novo genere quaestionum arithmeticarum pro quibus solvendis certa methodus
adhuc desideratur », Nova Acta Academiae Scientiarum Imperialis Petropolitanae 11 (1798),
pp. 78–93.

**What the pages state.** The numbers `N` for which `AA + BB` and `AA + NBB` can both be squares,
with neither `A` nor `B` zero. § 32 lists those up to `100` and says that the others « exclusi sunt
putandi », are to be thought excluded; among these are `47`, `83` and `93`.

**What this file proves.** The three numbers `47`, `83` and `93` belong to the list
(`forty_seven`, `eighty_three`, `ninety_three`).

**Limits.** The list also has `64` and `81`, for which Euler's formulas give only `A = 0`
(`trivial_64_81`). That they have no other solution is not proved here. The identities for `47` and
`83` are in the literature (E. W. Weisstein, « Concordant form », MathWorld).
-/

namespace Euler.E702

/-- `N` is suitable: `AA + BB` and `AA + NBB` are both squares, with `A` and `B` not zero. -/
def Suitable (N : ℤ) : Prop :=
  ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ IsSquare (A ^ 2 + B ^ 2) ∧ IsSquare (A ^ 2 + N * B ^ 2)

/-- **p. 91, § 32**: `47` is missing from Euler's list. -/
@[euler "E702, 91"]
theorem forty_seven : Suitable 47 :=
  ⟨14663, 111384, by norm_num, by norm_num, ⟨112345, by norm_num⟩, ⟨763751, by norm_num⟩⟩

/-- **p. 91, § 32**: `83` is missing from Euler's list. -/
@[euler "E702, 91"]
theorem eighty_three : Suitable 83 :=
  ⟨2873161, 2401080, by norm_num, by norm_num, ⟨3744361, by norm_num⟩, ⟨22062761, by norm_num⟩⟩

/-- **p. 91, § 32**: `93` is missing from Euler's list. -/
@[euler "E702, 91"]
theorem ninety_three : Suitable 93 :=
  ⟨37961, 3120, by norm_num, by norm_num, ⟨38089, by norm_num⟩, ⟨48439, by norm_num⟩⟩

/-- **p. 87, § 21**: `64 = 2·6² − 8` and `81 = 2·6² + 9`. Both are squares, and for a square
`N = nn` there is always the solution `A = 0`, `B = 1`, which Euler excludes. -/
@[euler "E702, 87"]
theorem trivial_64_81 : (64 : ℤ) = 2 * 6 ^ 2 - 8 ∧ (81 : ℤ) = 2 * 6 ^ 2 + 9 ∧
    ∀ n : ℤ, IsSquare ((0 : ℤ) ^ 2 + 1 ^ 2) ∧ IsSquare ((0 : ℤ) ^ 2 + n ^ 2 * 1 ^ 2) :=
  ⟨by norm_num, by norm_num, fun n ↦ ⟨⟨1, by norm_num⟩, ⟨n, by ring⟩⟩⟩

end Euler.E702
