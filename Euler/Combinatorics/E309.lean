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
# Euler, E309: a closed knight's tour on a board of 3 by 10 (§ 42, p. 336)

Leonhard Euler, « Solution d'une question curieuse qui ne paroit soumise à aucune analyse »,
Mémoires de l'académie des sciences de Berlin 15 (1766), pp. 310–337.

**What the page states.** On a board three squares wide and seven or more squares long the knight
can visit every square, « pourtant sans rentrer »: he can never come back to his starting point by
one more move.

**What this file proves.** This is false: the board of `3` by `10` has a closed tour
(`closed_tour`), which is checked move by move.

**Already known.** E. Bergholt found closed tours on boards of `3 × 10` and `3 × 12` in 1917, after
D. E. Knuth and G. P. Jelliss. A. J. Schwenk determined all the rectangular boards that have one
(1991).
-/

namespace Euler.E309

/-- The knight's move between two squares of a board of `m` rows and `n` columns. -/
def Move {m n : ℕ} (a b : Fin m × Fin n) : Prop :=
  ((a.1 : ℤ) - b.1) ^ 2 + ((a.2 : ℤ) - b.2) ^ 2 = 5

instance {m n : ℕ} (a b : Fin m × Fin n) : Decidable (Move a b) :=
  inferInstanceAs (Decidable (_ = _))

/-- The board: the number of each square in the tour, from `0`. -/
def board : Fin 3 → Fin 10 → Fin 30 := ![
  ![0, 27, 24, 17, 4, 19, 22, 13, 10, 7],
  ![25, 16, 29, 2, 23, 14, 5, 8, 21, 12],
  ![28, 1, 26, 15, 18, 3, 20, 11, 6, 9]]

/-- The squares in the order of the tour. -/
def tour : Fin 30 → Fin 3 × Fin 10 := ![
  (0, 0), (2, 1), (1, 3), (2, 5), (0, 4), (1, 6), (2, 8), (0, 9), (1, 7), (2, 9),
  (0, 8), (2, 7), (1, 9), (0, 7), (1, 5), (2, 3), (1, 1), (0, 3), (2, 4), (0, 5),
  (2, 6), (1, 8), (0, 6), (1, 4), (0, 2), (1, 0), (2, 2), (0, 1), (2, 0), (1, 2)]

/-- **p. 336, § 42** is false: on the board of `3` by `10` the knight visits every square once and
comes back to the first by a last move. -/
@[euler "E309, 336"]
theorem closed_tour : Function.Bijective tour ∧ ∀ i, Move (tour i) (tour (i + 1)) := by
  refine ⟨Function.bijective_iff_has_inverse.mpr
    ⟨fun s ↦ board s.1 s.2, by unfold Function.LeftInverse; decide +kernel, ?_⟩, by decide +kernel⟩
  unfold Function.RightInverse Function.LeftInverse
  decide +kernel

end Euler.E309
