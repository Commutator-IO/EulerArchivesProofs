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
# Euler, E230: a solid with a hole (p. 124)

Leonhard Euler, « Elementa doctrinae solidorum », Novi Commentarii academiae scientiarum
Petropolitanae 4 (1758), pp. 109–140.

**What the page states.** In every solid enclosed by plane faces the number of solid angles together
with the number of faces exceeds the number of edges by two.

**What this file proves.** A square frame, that is a square ring of square section with mitred
corners, has `16` corners, `16` faces with four sides and `32` edges. The excess is `0`
(`page_124`).

**Already known.** Euler's proof in E231 is noted as insufficient since Legendre, and solids with
holes since Lhuilier (1813).

**Limits.** The frame is described by its corners `(i, j)`, `i` around the ring and `j` around the
section, each from `0` to `3`, and by which of them are joined; that such a solid can be made with
plane faces is not proved here.
-/

namespace Euler.E230

/-- The number of the corner `(i, j)`, from `0` to `15`. -/
def corner (i j : ℕ) : ℕ := 4 * (i % 4) + j % 4

/-- The pairs `(i, j)`. -/
def pairs : Finset (ℕ × ℕ) := Finset.range 4 ×ˢ Finset.range 4

/-- The edges: each corner is joined to the next one around the ring and around the section. An edge
is written as a sum of powers of `2`, one for each of its ends. -/
def edges : Finset ℕ :=
  pairs.image (fun c ↦ 2 ^ corner c.1 c.2 + 2 ^ corner (c.1 + 1) c.2) ∪
    pairs.image (fun c ↦ 2 ^ corner c.1 c.2 + 2 ^ corner c.1 (c.2 + 1))

/-- The faces, written in the same way from their four corners. -/
def faces : Finset ℕ :=
  pairs.image fun c ↦ 2 ^ corner c.1 c.2 + 2 ^ corner (c.1 + 1) c.2 +
    2 ^ corner (c.1 + 1) (c.2 + 1) + 2 ^ corner c.1 (c.2 + 1)

set_option maxRecDepth 4000 in
/-- **p. 124**: `S + H = A` and not `A + 2`. Each edge belongs to two faces. -/
@[euler "E230, 124"]
theorem page_124 : (pairs.image fun c ↦ corner c.1 c.2).card = 16 ∧ faces.card = 16 ∧
    edges.card = 32 ∧ 16 + 16 = 32 ∧
    ∀ e ∈ edges, (faces.filter fun f ↦ e &&& f = e).card = 2 := by
  decide +kernel

end Euler.E230
