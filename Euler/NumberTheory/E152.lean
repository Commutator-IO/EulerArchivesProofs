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
# Euler, E152: pairs of amicable numbers, one missed and two wrong (pp. 38, 68, 83, 106)

Leonhard Euler, « De numeris amicabilibus », Opuscula varii argumenti 2 (1750), pp. 23–107.

**What the pages state.** Page 38: it is not known whether there are amicable numbers without a
common factor, or whose common part has different powers of the same prime in the two numbers.
Page 68: `2⁴·19·8563` and `2⁴·83·2039` are amicable. Page 83, § 103: nothing can be concluded from
the form `8gpq`, `8hr` with `g = k − 1`, `h = 3k − 1`. Page 106: in the catalogue, pair XXXIV is
`3²·7²·13·19·11·220499` and `3²·7²·13·19·89·29399`.

**What this file proves.** The second kind exists: `1184 = 2⁵·37` and `1210 = 2·5·11²` are amicable
(`different_powers`). Euler does not have this pair. The pair of p. 68 is not amicable, with `8563`
or with `8567`, which the equations require but which is not prime (`page_68`). Pair XXXIV is not
amicable, because `220499 = 311·709` was taken for a prime (`pair_34`). The search of § 103 does
give pairs, for `k = 18`, `24` and `234` (`section_103`).
P. 79, where the numbers are thought too large, and p. 80 lack three pairs (`page_79`, `page_80`).

**Limits.** Whether two amicable numbers can be prime to each other is an open question.
-/

namespace Euler.E152

/-- **p. 38**: `1184` and `1210` are amicable, and `2` enters them with the exponents `5` and
`1`. -/
@[euler "E152, 38"]
theorem different_powers : E798.Amicable 1184 1210 ∧ 1184 = 2 ^ 5 * 37 ∧ 1210 = 2 * 5 * 11 ^ 2 := by
  refine ⟨⟨?_, ?_⟩, by norm_num, by norm_num⟩ <;> decide +kernel

open scoped ArithmeticFunction.sigma

/-- **p. 68, § 72**: `2⁴·19·8563` and `2⁴·83·2039` are not amicable. The equations require `8567`
in place of `8563`; but `8567 = 13·659`, and that pair is not amicable either. -/
@[euler "E152, 68", euler "E100, 268"]
theorem page_68 : ¬ E798.Amicable (2 ^ 4 * 19 * 8563) (2 ^ 4 * 83 * 2039) ∧ 8567 = 13 * 659 ∧
    ¬ E798.Amicable (2 ^ 4 * 19 * 8567) (2 ^ 4 * 83 * 2039) := by
  refine ⟨fun h ↦ ?_, by norm_num, fun h ↦ ?_⟩
  · have h1 := (E798.amicable_iff.1 h).1
    rw [E798.sigma_of_factors [(2, 4), (19, 1), (8563, 1)] (s := 31 * 20 * 8564)
      (by norm_num [E798.AllPrime]) (by decide +kernel)] at h1
    norm_num at h1
  · have h1 := (E798.amicable_iff.1 h).1
    rw [E798.sigma_of_factors [(2, 4), (19, 1), (13, 1), (659, 1)] (s := 31 * 20 * 14 * 660)
      (by norm_num [E798.AllPrime]) (by decide +kernel)] at h1
    norm_num at h1

/-- **p. 106, XXXIV**: `220499 = 311·709` is not a prime, and the pair is not amicable. -/
@[euler "E152, 106"]
theorem pair_34 : 220499 = 311 * 709 ∧
    ¬ E798.Amicable (3 ^ 2 * 7 ^ 2 * 13 * 19 * 11 * 220499)
      (3 ^ 2 * 7 ^ 2 * 13 * 19 * 89 * 29399) := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have h1 := (E798.amicable_iff.1 h).1
  rw [E798.sigma_of_factors [(3, 2), (7, 2), (13, 1), (19, 1), (11, 1), (311, 1), (709, 1)]
    (s := 13 * 57 * 14 * 20 * 12 * 312 * 710)
    (by norm_num [E798.AllPrime]) (by decide +kernel)] at h1
  norm_num at h1

/-- **p. 83, § 103**: Euler concludes nothing here, but `k = 18`, `24` and `234` give amicable
pairs `8(k − 1)pq`, `8(3k − 1)r`. -/
@[euler "E152, 83"]
theorem section_103 : E798.Amicable (8 * 17 * 19 * 281) (8 * 53 * 1879) ∧
    E798.Amicable (8 * 23 * 13 * 1109) (8 * 71 * 5179) ∧
    E798.Amicable (8 * 233 * 11 * 31) (8 * 701 * 127) := by
  refine ⟨E798.amicable_iff.2 ⟨?_, ?_⟩, E798.amicable_iff.2 ⟨?_, ?_⟩,
    E798.amicable_iff.2 ⟨?_, ?_⟩⟩
  · exact E798.sigma_of_factors [(2, 3), (17, 1), (19, 1), (281, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 3), (53, 1), (1879, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 3), (23, 1), (13, 1), (1109, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 3), (71, 1), (5179, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 3), (233, 1), (11, 1), (31, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 3), (701, 1), (127, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)

/-- **p. 79, § 94**: Euler gives up this case, since `r` is always above `100000`. It has two
pairs. -/
@[euler "E152, 79"]
theorem page_79 : E798.Amicable (16 * 10103 * 735263) (16 * 17 * 137 * 2990783) ∧
    E798.Amicable (16 * 12959 * 50231) (16 * 17 * 137 * 262079) := by
  refine ⟨E798.amicable_iff.2 ⟨?_, ?_⟩, E798.amicable_iff.2 ⟨?_, ?_⟩⟩
  · exact E798.sigma_of_factors [(2, 4), (10103, 1), (735263, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 4), (17, 1), (137, 1), (2990783, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 4), (12959, 1), (50231, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 4), (17, 1), (137, 1), (262079, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)

/-- **p. 80, § 96**: the pair of the page, and a second one that was missed. -/
@[euler "E152, 80"]
theorem page_80 : E798.Amicable (16 * 809 * 51071) (16 * 17 * 167 * 13679) ∧
    E798.Amicable (16 * 761 * 453599) (16 * 17 * 167 * 114299) := by
  refine ⟨E798.amicable_iff.2 ⟨?_, ?_⟩, E798.amicable_iff.2 ⟨?_, ?_⟩⟩
  · exact E798.sigma_of_factors [(2, 4), (809, 1), (51071, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 4), (17, 1), (167, 1), (13679, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 4), (761, 1), (453599, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)
  · exact E798.sigma_of_factors [(2, 4), (17, 1), (167, 1), (114299, 1)]
      (by norm_num [E798.AllPrime]) (by decide +kernel)

end Euler.E152
