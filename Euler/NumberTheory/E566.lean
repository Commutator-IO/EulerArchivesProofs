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
# Euler, E566: two conjectures checked in tables (pp. 40–46)

Leonhard Euler, « De inductione ad plenam certitudinem evehenda », Acta academiae scientiarum
Petropolitanae 1780: II (printed 1784), pp. 38–48.

**What the pages state.** Counting `1` among the primes `4n + 1`: every number `4n + 2` is a sum of
two primes `4n + 1` (checked up to `110`), and every number `8n + 3` is the sum of an odd square and
of the double of a prime `4n + 1` (checked up to `187`). Euler declines to rely on either.

**What this file proves.** Euler's two tables (`table_two`, `table_eight`),
and that `67`, `99`, `139` and `163` have a single decomposition of the second kind, as he says
(`single`).


**The primes `4n + 1`.** In § 4 (p. 41) it is drawn from Euclid's proof of the infinity of the
primes that those of the form `4n + 1` are infinitely many. This is true (`infinite_one`), but does
not follow (`not_from_euclid`).

**Limits.** The two conjectures are open; a table proves nothing about them.
-/

namespace Euler.E566

/-- The unit or a prime of the form `4n + 1`. -/
def P (p : ℕ) : Prop := p = 1 ∨ p.Prime ∧ p % 4 = 1

instance : DecidablePred P := fun p ↦ by unfold P; infer_instance

/-- **pp. 40–41, §§ 3–4**: every number `4n + 2` up to `110` is a sum of two numbers of `P`. -/
@[euler "E566, 40–41"]
theorem table_two : ∀ n < 28, ∃ p < 111, P p ∧ p ≤ 4 * n + 2 ∧ P (4 * n + 2 - p) := by
  decide +kernel

/-- **pp. 45–46, §§ 7–8**: every number `8n + 3` up to `187` is the sum of an odd square and of the
double of a number of `P`. -/
@[euler "E566, 45–46"]
theorem table_eight : ∀ n < 24, ∃ s < 14, s % 2 = 1 ∧ s ^ 2 ≤ 8 * n + 3 ∧
    2 ∣ 8 * n + 3 - s ^ 2 ∧ P ((8 * n + 3 - s ^ 2) / 2) := by
  decide +kernel

/-- **p. 46, § 8**: the decompositions of `67`, `99`, `139` and `163` are single. -/
@[euler "E566, 46"]
theorem single : ∀ n ∈ [67, 99, 139, 163],
    ((Finset.range 14).filter fun s ↦
      s % 2 = 1 ∧ s ^ 2 ≤ n ∧ P ((n - s ^ 2) / 2)).card = 1 := by
  decide +kernel

/-- **§ 4, p. 41**: there are infinitely many primes `4n + 1`. -/
@[euler "E566, 41"]
theorem infinite_one : {p : ℕ | p.Prime ∧ p % 4 = 1}.Infinite :=
  Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num)

/-- **§ 4, p. 41**: that a set of primes is infinite does not give it: the primes `4n + 3` are
infinitely many, and none of them is of the form `4n + 1`. -/
@[euler "E566, 41"]
theorem not_from_euclid : ∃ S : Set ℕ, S.Infinite ∧ (∀ p ∈ S, p.Prime) ∧ ∀ p ∈ S, p % 4 ≠ 1 := by
  refine ⟨{p | p.Prime ∧ p % 4 = 3}, ?_, fun p hp ↦ hp.1, fun p hp h ↦ by simp_all⟩
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, hn, hp, h⟩ := Nat.forall_exists_prime_gt_and_modEq n (q := 4) (a := 3) (by norm_num)
    (by norm_num)
  exact ⟨p, ⟨hp, h⟩, hn⟩

end Euler.E566
