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

**Plane faces.** The frame is described by its corners `(i, j)`, `i` around the ring and `j` around
the section, each from `0` to `3`, and by which of them are joined. It can be made with plane
faces: `place` gives the 16 corners in space, and the four corners of each face are in a plane, no
three of them that follow each other in a line (`plane_faces`).

**Limits.** That the faces so placed meet only in their edges is not proved here.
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

/-- The place of the corner `(i, j)`: the ring lies between the squares with the corners `(±1, ±1)`
and `(±2, ±2)`, and between the heights `0` and `1`. -/
def place (i j : ℕ) : ℤ × ℤ × ℤ :=
  let r : ℤ := if j % 4 = 0 ∨ j % 4 = 3 then 1 else 2
  (if i % 4 = 0 ∨ i % 4 = 3 then r else -r, if i % 4 < 2 then r else -r,
    if j % 4 < 2 then 0 else 1)

/-- The product that is zero when the point `D` is in the plane of `A`, `B`, `C`. -/
def det (A B C D : ℤ × ℤ × ℤ) : ℤ :=
  let u := B - A
  let v := C - A
  let w := D - A
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
    u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

/-- The three points are not in a line. -/
def Spread (A B C : ℤ × ℤ × ℤ) : Prop :=
  let u := B - A
  let v := C - A
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1) ≠ (0, 0, 0)

instance (A B C : ℤ × ℤ × ℤ) : Decidable (Spread A B C) := inferInstanceAs (Decidable (_ ≠ _))

/-- **p. 124**: the frame can be made with plane faces. -/
@[euler "E230, 124"]
theorem plane_faces : (pairs.image fun c ↦ place c.1 c.2).card = 16 ∧
    ∀ i < 4, ∀ j < 4,
      det (place i j) (place (i + 1) j) (place (i + 1) (j + 1)) (place i (j + 1)) = 0 ∧
      Spread (place i j) (place (i + 1) j) (place (i + 1) (j + 1)) ∧
      Spread (place (i + 1) j) (place (i + 1) (j + 1)) (place i (j + 1)) ∧
      Spread (place (i + 1) (j + 1)) (place i (j + 1)) (place i j) ∧
      Spread (place i (j + 1)) (place i j) (place (i + 1) j) := by
  decide +kernel

end Euler.E230
