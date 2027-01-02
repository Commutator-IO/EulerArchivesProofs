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

**Faces meet in edges.** Each face, taken as the convex hull of its four corners (`face`), meets any
other face exactly in the convex hull of the corners they have in common (`faces_meet`), and these
common corners are at most the two ends of one side, so that two faces meet in nothing, in a corner
or in a whole side (`faces_meet_in_side`). For each pair of faces a plane from a list of 22
(`planes`: `±x`, `±y`, `±z`, `±x ± y ± z`, `±2x ± y`, `±x ± 2y`) leaves the first face on one side,
the second on the other, and touches the first only in common corners; the check over the 240
ordered pairs is done by `decide +kernel` in integers (`cuts_of_ne`), and the passage to real convex
hulls is the general lemma `hull_inter_subset`.

**Limits.** The faces are proved to meet only in their edges and corners, so the placed frame is a
polyhedral surface without self-intersection; that this surface bounds a solid (a torus-shaped
region), and the genus computation from it, are not proved here beyond the count `S + H = A`.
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


/-- A convex combination of points on which a linear form is at most `c`, lying also in the convex
hull of points on which it is at least `c`, is a convex combination of the points where the form is
`c`. -/
theorem hull_inter_subset {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (φ : E →ₗ[ℝ] ℝ) (c : ℝ) (s t : Finset E) (hs : ∀ x ∈ s, φ x ≤ c)
    (ht : ∀ y ∈ t, c ≤ φ y) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ (s.filter (φ · = c) : Set E) := by
  rintro x ⟨hx, hxt⟩
  have h1 : c ≤ φ x :=
    convexHull_min (fun y hy ↦ ht y hy) (convex_halfSpace_ge φ.isLinear c) hxt
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  have hnn : ∀ y ∈ s, 0 ≤ w y * (c - φ y) :=
    fun y hy ↦ mul_nonneg (hw0 y hy) (sub_nonneg.2 (hs y hy))
  have hsum : ∑ y ∈ s, w y * (c - φ y) = 0 := by
    have h2 : ∑ y ∈ s, w y * (c - φ y) = c - φ (∑ y ∈ s, w y • y) := by
      simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, map_sum]
    linarith [Finset.sum_nonneg hnn]
  have hz : ∀ y ∈ s, w y ≠ 0 → φ y = c := by
    intro y hy hne
    rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum y hy) with h | h
    · exact absurd h hne
    · linarith
  refine Finset.mem_convexHull'.2 ⟨w, fun y hy ↦ hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne hz]; exact hw1
  · rw [Finset.sum_filter_of_ne]
    intro y hy hne
    exact hz y hy fun h ↦ hne (by simp [h])

/-- The point of space with the given integer coordinates. -/
def point (v : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ := ((v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ))

/-- The four corners of the face `(i, j)`, in order around it. -/
def corners (i j : ℕ) : Fin 4 → ℤ × ℤ × ℤ :=
  ![place i j, place (i + 1) j, place (i + 1) (j + 1), place i (j + 1)]

/-- The face `(i, j)` placed in space: the convex hull of its four corners. -/
def face (i j : ℕ) : Set (ℝ × ℝ × ℝ) := convexHull ℝ (Set.range fun m ↦ point (corners i j m))

/-- The value of the linear form with coefficients `f` at the point `v`. -/
def value (f v : ℤ × ℤ × ℤ) : ℤ := f.1 * v.1 + f.2.1 * v.2.1 + f.2.2 * v.2.2

/-- The plane `f = c`, with `c` the least value of `f` on the corners `q`, leaves the corners `p`
on the side `f ≤ c`, and those of them on the plane are also among the corners `q`. -/
def Cuts (f : ℤ × ℤ × ℤ) (p q : Fin 4 → ℤ × ℤ × ℤ) : Prop :=
  ∀ m, value f (p m) ≤ min (min (value f (q 0)) (value f (q 1))) (min (value f (q 2))
    (value f (q 3))) ∧ (value f (p m) = min (min (value f (q 0)) (value f (q 1)))
      (min (value f (q 2)) (value f (q 3))) → ∃ m', q m' = p m)

instance (f : ℤ × ℤ × ℤ) (p q : Fin 4 → ℤ × ℤ × ℤ) : Decidable (Cuts f p q) :=
  inferInstanceAs (Decidable (∀ _m, _))

/-- The linear form with coefficients `f`, on space. -/
def form (f : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ :=
  (f.1 : ℝ) • LinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (f.2.1 : ℝ) • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    (f.2.2 : ℝ) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The form takes at a corner the value computed in integers. -/
theorem form_point (f v : ℤ × ℤ × ℤ) : form f (point v) = (value f v : ℝ) := by
  simp [form, point, value]

/-- A cutting plane shows that two quadrilaterals meet only in the hull of their common
corners. -/
theorem inter_subset_of_cuts {f : ℤ × ℤ × ℤ} {p q : Fin 4 → ℤ × ℤ × ℤ} (h : Cuts f p q) :
    convexHull ℝ (Set.range fun m ↦ point (p m)) ∩ convexHull ℝ (Set.range fun m ↦ point (q m)) ⊆
      convexHull ℝ ((Set.range fun m ↦ point (p m)) ∩ Set.range fun m ↦ point (q m)) := by
  classical
  set c : ℤ := min (min (value f (q 0)) (value f (q 1))) (min (value f (q 2)) (value f (q 3)))
  have hs : ((Finset.univ.image fun m ↦ point (p m) : Finset _) : Set (ℝ × ℝ × ℝ)) =
      Set.range fun m ↦ point (p m) := by simp
  have ht : ((Finset.univ.image fun m ↦ point (q m) : Finset _) : Set (ℝ × ℝ × ℝ)) =
      Set.range fun m ↦ point (q m) := by simp
  have hq : ∀ m, c ≤ value f (q m) := by
    intro m; fin_cases m <;> simp [c]
  have key := hull_inter_subset (form f) c (Finset.univ.image fun m ↦ point (p m))
    (Finset.univ.image fun m ↦ point (q m)) ?_ ?_
  · rw [hs, ht] at key
    refine key.trans (convexHull_mono ?_)
    intro y hy
    simp only [Finset.coe_filter, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨⟨m, rfl⟩, hy⟩ := hy
    rw [form_point] at hy
    obtain ⟨m', hm'⟩ := (h m).2 (by exact_mod_cast hy)
    exact ⟨⟨m, rfl⟩, ⟨m', by simp [hm']⟩⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨m, rfl⟩
    rw [form_point]
    exact_mod_cast (h m).1
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨m, rfl⟩
    rw [form_point]
    exact_mod_cast hq m

/-- The cutting planes used: `x`, `y`, `z` with both signs, `±x ± y ± z`, `±2x ± y` and
`±x ± 2y`. -/
def planes : List (ℤ × ℤ × ℤ) :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
    (1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
    (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1),
    (2, 1, 0), (2, -1, 0), (-2, 1, 0), (-2, -1, 0),
    (1, 2, 0), (1, -2, 0), (-1, 2, 0), (-1, -2, 0)]

/-- One of the `planes` cuts the face `(i, j)` from the face `(k, l)`. -/
def Separated (i j k l : ℕ) : Prop := ∃ f ∈ planes, Cuts f (corners i j) (corners k l)

instance (i j k l : ℕ) : Decidable (Separated i j k l) :=
  inferInstanceAs (Decidable (∃ f ∈ planes, _))

set_option synthInstance.maxSize 1000 in
/-- For any two faces one of the `planes` cuts them apart. -/
theorem cuts_of_ne : ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ l < 4, (i, j) ≠ (k, l) →
    Separated i j k l := by
  decide +kernel

/-- **p. 124**: the faces so placed meet only in their edges. Two different faces, each the convex
hull of its four corners, meet exactly in the convex hull of their common corners. -/
@[euler "E230, 124"]
theorem faces_meet : ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ l < 4, (i, j) ≠ (k, l) →
    face i j ∩ face k l = convexHull ℝ ((Set.range fun m ↦ point (corners i j m)) ∩
      Set.range fun m ↦ point (corners k l m)) := by
  intro i hi j hj k hk l hl hne
  obtain ⟨f, -, hf⟩ := cuts_of_ne i hi j hj k hk l hl hne
  exact (inter_subset_of_cuts hf).antisymm (Set.subset_inter
    (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right))

/-- The corners of the face `(i, j)` that are also corners of the face `(k, l)` are among the two
ends of one side of the first. -/
def InSide (i j k l : ℕ) : Prop :=
  ∃ n : Fin 4, ∀ m m', corners k l m' = corners i j m → m = n ∨ m = n + 1

instance (i j k l : ℕ) : Decidable (InSide i j k l) :=
  inferInstanceAs (Decidable (∃ _n : Fin 4, _))

set_option synthInstance.maxSize 1000 in
/-- The corners that two different faces have in common are among the two ends of one side of
the first. -/
theorem common_corners : ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ l < 4, (i, j) ≠ (k, l) →
    InSide i j k l := by
  decide +kernel

/-- **p. 124**: two different faces meet in nothing, in a corner, or in a part of one side,
namely in the convex hull of their common corners, which are the ends of a side or fewer. -/
@[euler "E230, 124"]
theorem faces_meet_in_side : ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ l < 4, (i, j) ≠ (k, l) →
    ∃ n : Fin 4, face i j ∩ face k l ⊆
      segment ℝ (point (corners i j n)) (point (corners i j (n + 1))) := by
  intro i hi j hj k hk l hl hne
  obtain ⟨n, hn⟩ := common_corners i hi j hj k hk l hl hne
  refine ⟨n, ?_⟩
  rw [faces_meet i hi j hj k hk l hl hne, ← convexHull_pair]
  refine convexHull_mono ?_
  rintro _ ⟨⟨m, rfl⟩, ⟨m', hm'⟩⟩
  have : corners k l m' = corners i j m := by
    simpa [point, Prod.ext_iff] using hm'
  rcases hn m m' this with rfl | rfl <;> simp

end Euler.E230
