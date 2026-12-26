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
# Euler, E715: the trial of 1848, the greatest suitable number known (§§ 39–41, pp. 33–35)

Leonhard Euler, « De variis modis numeros praegrandes examinandi, utrum sint primi nec ne? », Nova
Acta Academiae Scientiarum Imperialis Petropolitanae 13 (1802), pp. 14–44.

**What the pages state.** To try whether a number `n` is « idoneus », take the numbers `n + yy`
below `4n` with `y` prime to `n`; each must be a prime, or the double or the square of a prime, or
a power of `2`. Euler makes the trial for `1848`, with `y` up to `61`, where he writes `7417`. In
§ 41 he says that no number from 4000 to 16000 divisible by 4 is suitable, since its quarter would
be in the table between 1000 and 4000.

**What this file proves.** `1848` passes the trial (`trial`). But `1848 + 61²` is `5569`, not
`7417`, and the trial in the paper stops too soon: `65`, `67`, `71` and `73` are left out
(`left_out`). The argument of § 41 leaves `5280`, `5460` and `7392`, whose quarters `1320`, `1365`
and `1848` are in the table; they do not pass (`section_41`).

**Limits.** What the trial has to do with the representation of numbers by `axx + byy` is not
treated.

**Already known.** The wrong `7417` is noted in the Open Math Heritage translation (2026).
-/

namespace Euler.E715

/-- A number of the kinds that are allowed in the trial. -/
@[euler "E715, 30, 31"]
def Allowed (N : ℕ) : Prop := N.Prime ∨ (∃ p, p.Prime ∧ N = 2 * p) ∨ (∃ p, p.Prime ∧ N = p ^ 2) ∨
  ∃ k, N = 2 ^ k

/-- The number `n` passes the trial. -/
@[euler "E715, 30, 31"]
def Passes (n : ℕ) : Prop := ∀ y, y.Coprime n → n + y ^ 2 < 4 * n → Allowed (n + y ^ 2)

/-- **p. 34**: `1848` passes the trial. -/
@[euler "E715, 33, 34"]
theorem trial : Passes 1848 := by
  intro y hy hlt
  have h : y < 75 := by nlinarith
  clear hlt
  interval_cases y
  all_goals first
    | exact absurd hy (by decide)
    | (refine .inl ?_; norm_num; done)
    | (refine .inr (.inr (.inl ⟨43, ?_, ?_⟩)) <;> norm_num; done)
    | (refine .inr (.inr (.inl ⟨47, ?_, ?_⟩)) <;> norm_num; done)
    | (refine .inr (.inr (.inl ⟨53, ?_, ?_⟩)) <;> norm_num; done)
    | (refine .inr (.inr (.inl ⟨73, ?_, ?_⟩)) <;> norm_num; done)
    | (refine .inr (.inr (.inl ⟨83, ?_, ?_⟩)) <;> norm_num)

/-- **p. 34**: the last number of the trial is wrong, and four numbers are left out of it, of which
one is the square of `83`. -/
@[euler "E715, 34"]
theorem left_out : 1848 + 61 ^ 2 = 5569 ∧ Nat.Prime 5569 ∧
    (∀ y ∈ [65, 67, 71, 73], y.Coprime 1848 ∧ 1848 + y ^ 2 < 4 * 1848) ∧
    [65, 67, 71, 73].map (fun y ↦ 1848 + y ^ 2) = [6073, 6337, 83 ^ 2, 7177] ∧
    Nat.Prime 6073 ∧ Nat.Prime 6337 ∧ Nat.Prime 83 ∧ Nat.Prime 7177 := by
  refine ⟨by norm_num, by norm_num, by decide, by norm_num, ?_⟩
  norm_num

/-- An odd product of two unequal numbers greater than `1` is not allowed. -/
theorem not_allowed {a b : ℕ} (ha : 1 < a) (hab : a < b) (h2 : ¬ 2 ∣ a * b) :
    ¬ Allowed (a * b) := by
  have hb : 1 < b := ha.trans hab
  rintro (h | ⟨p, -, h⟩ | ⟨p, hp, h⟩ | ⟨k, h⟩)
  · exact Nat.not_prime_mul ha.ne' hb.ne' h
  · exact h2 ⟨p, h⟩
  · obtain ⟨i, hi, e1⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ h)
    obtain ⟨j, hj, e2⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ h)
    have hi0 : i ≠ 0 := by rintro rfl; rw [e1] at ha; simp at ha
    have hj0 : j ≠ 0 := by rintro rfl; rw [e2] at hb; simp at hb
    rw [e1, e2, ← pow_add] at h
    have := Nat.pow_right_injective hp.two_le h
    obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := by omega
    omega
  · rcases k with _ | k
    · have := Nat.mul_lt_mul'' ha hb
      omega
    · exact h2 ⟨2 ^ k, by rw [h, pow_succ, mul_comm]⟩

/-- **§ 41**: `5280`, `5460` and `7392`, four times the numbers `1320`, `1365` and `1848` of the
table, do not pass the trial. -/
@[euler "E715, 35"]
theorem section_41 : ¬ Passes (4 * 1320) ∧ ¬ Passes (4 * 1365) ∧ ¬ Passes (4 * 1848) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · refine not_allowed (a := 37) (b := 157) (by norm_num) (by norm_num) (by norm_num) ?_
    exact h 23 (by norm_num) (by norm_num)
  · refine not_allowed (a := 43) (b := 127) (by norm_num) (by norm_num) (by norm_num) ?_
    exact h 1 (by norm_num) (by norm_num)
  · refine not_allowed (a := 43) (b := 211) (by norm_num) (by norm_num) (by norm_num) ?_
    exact h 41 (by norm_num) (by norm_num)

end Euler.E715
