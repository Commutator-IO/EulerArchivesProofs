/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.NumberTheory.E715
import Euler.Attr

@[expose] public section

/-!
# Euler, E708: Theorem X on the suitable numbers (§§ 46–47, p. 45)

Leonhard Euler, « De formulis speciei mxx + nyy ad numeros primos explorandos idoneis earumque
mirabilibus proprietatibus », Nova Acta academiae scientiarum imperialis Petropolitanae 12 (1801),
pp. 22–46.

**What the page states.** If `i` is a suitable number and `i + aa = pp` with `p` prime, `4i` is not
in the table of the suitable numbers, provided `pp < 4i`. The proof takes `x = 2a − p`, which is
prime to `4i`, and finds `4i + xx = p(5p − 4a)`.

**What this file proves.** The theorem fails for `p = 2`. Here `3 + 1² = 2²` and `4 + 0² = 2²`, with
`2² < 12` and `2² < 16`; and `3`, `4`, `12`, `16` all pass Euler's trial (`fails`). In the proof
`x` is even when `p = 2`, and is not prime to `4i`. The identity is right (`identity`).


**Theorem VI (p. 42).** That the fourfold of a suitable number `4n + 1` is never suitable is drawn
from an argument of parity which holds for every such number. For `1` the theorem is false
(`page_42`).

**Limits.** « Suitable » is taken in the sense of the trial that Euler gives in E715, `Passes`. That
the theorem holds for an odd `p` is not proved.
-/

namespace Euler.E708

/-- **p. 45, § 46**: Theorem X fails for `i = 3` and for `i = 4`. -/
@[euler "E708, 45"]
theorem fails : (E715.Passes 3 ∧ 3 + 1 ^ 2 = 2 ^ 2 ∧ 2 ^ 2 < 4 * 3 ∧ E715.Passes (4 * 3)) ∧
    E715.Passes 4 ∧ 4 + 0 ^ 2 = 2 ^ 2 ∧ 2 ^ 2 < 4 * 4 ∧ E715.Passes (4 * 4) := by
  refine ⟨⟨?_, by norm_num, by norm_num, ?_⟩, ?_, by norm_num, by norm_num, ?_⟩
  all_goals
    intro y hy hlt
    have h : y < 7 := by nlinarith
    interval_cases y
    all_goals first
      | exact absurd hy (by decide)
      | (refine .inl ?_; norm_num; done)
      | (refine .inr (.inr (.inl ⟨2, ?_, ?_⟩)) <;> norm_num; done)
      | (refine .inr (.inr (.inl ⟨5, ?_, ?_⟩)) <;> norm_num; done)
      | (exfalso; omega)

/-- **p. 45, § 47**: the identity of the proof. -/
@[euler "E708, 45"]
theorem identity {i a p : ℤ} (h : i + a ^ 2 = p ^ 2) :
    4 * i + (2 * a - p) ^ 2 = p * (5 * p - 4 * a) := by
  linear_combination 4 * h

/-- **Theorem VI, § 39, p. 42**: `1`, of the form `4n + 1`, and its fourfold `4` are both suitable,
though the parity argument of § 39 applies to `1` as to any other. So it is no proof. -/
@[euler "E708, 42"]
theorem page_42 : 1 = 4 * 0 + 1 ∧ E715.Passes 1 ∧ E715.Passes (4 * 1) := by
  refine ⟨rfl, fun y _ h ↦ ?_, fun y hy h ↦ ?_⟩
  · have : y < 2 := by nlinarith
    interval_cases y
    · exact .inr (.inr (.inr ⟨0, rfl⟩))
    · exact .inl (by norm_num)
  · have : y < 4 := by nlinarith
    interval_cases y
    · exact absurd hy (by decide)
    · exact .inl (by norm_num)
    · exact absurd hy (by decide)
    · exact .inl (by norm_num)

end Euler.E708
