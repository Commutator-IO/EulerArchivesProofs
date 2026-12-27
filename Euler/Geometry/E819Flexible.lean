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
# Euler, E819: a closed surface that bends (p. 495)

« Continuatio fragmentorum ex adversariis mathematicis depromtorum », Opera postuma 1 (1862),
fragment 97, headed with the name of Golovin, on surfaces of which one can be laid on the other.

**What the page states.** « Statim enim atque figura solida undique est clausa, nullam amplius
mutationem patitur »: as soon as a solid figure is closed on all sides, it allows no change any
more, as may be understood from the regular bodies.

**What this file proves.** There is a closed polyhedron that bends (`bends`). It has `9` corners and
`14` triangles, which are put together as a sphere (`closed`). In a continuous motion every triangle
keeps its size, the surface never cuts through itself, and the distance of two corners, `1` and `4`,
takes a different value at each instant.

**The polyhedron.** It is of the kind that K. Steffen gave in 1978, a year after R. Connelly found
the first example; the coordinates were found for this file. The corners `0, 1, 2, 3` do not move.
Corner `4` turns about the line `02`, which is not a side. The faces `2`–`7` make, with the corners
`5` and `6`, one of the octahedra of R. Bricard (1897) without two of its faces: a half-turn about
the line of direction `v` through the middle of `14` exchanges `1` and `4`, `0` and `5`, `2` and
`6`. The direction of that line comes from a quadratic equation (`root`). The faces `8`–`13` are the
same figure turned over. The faces `0` and `1` close the surface.

**How it is proved.** At the start all coordinates are whole numbers. For each two faces, `table`
has a plane through what they have in common, with the rest of the one face on one side and the
rest of the other on the other side; the kernel checks the `91` planes. The planes can be moved with
the corners, and so they still separate the faces for some time.

**Limits.** That a *convex* polyhedron does not bend (Cauchy, 1813), which covers the regular bodies
that Euler names, is not proved here. The motion is only shown to last a little while. The page
speaks of surfaces in general; one that bends is enough against it. The words may be those of the
pupil who kept the notebook.
-/

namespace Euler.E819

open Real Set Filter Topology

/-! ### The surface -/

/-- The `14` triangles, on the corners `0, …, 8`. -/
def faces : Fin 14 → Finset (Fin 9) :=
  ![{0, 1, 3}, {2, 1, 3}, {0, 6, 1}, {0, 6, 4}, {5, 2, 1}, {5, 2, 4}, {5, 6, 1}, {5, 6, 4},
    {0, 8, 3}, {0, 8, 4}, {7, 2, 3}, {7, 2, 4}, {7, 8, 3}, {7, 8, 4}]

/-- The faces around each corner, in their order. -/
def around : Fin 9 → List (Fin 14) :=
  ![[0, 2, 3, 9, 8], [0, 1, 4, 6, 2], [1, 4, 5, 11, 10], [0, 1, 10, 12, 8], [3, 7, 5, 11, 13,
    9], [4, 5, 7, 6], [2, 3, 7, 6], [10, 11, 13, 12], [8, 9, 13, 12]]

/-- The surface is closed on all sides: each side of a triangle belongs to exactly two triangles,
those around a corner make one ring, all hang together, and `9 - 21 + 14 = 2`, as for a sphere. -/
@[euler "E819, 495"]
theorem closed : (∀ i, (faces i).card = 3) ∧
    (∀ i, ∀ u ∈ faces i, ∀ v ∈ faces i, u ≠ v →
      (Finset.univ.filter fun j ↦ u ∈ faces j ∧ v ∈ faces j).card = 2) ∧
    (∀ v, (around v).Nodup ∧ (∀ i, i ∈ around v ↔ v ∈ faces i) ∧
      ∀ x ∈ (around v).zip ((around v).rotate 1), (faces x.1 ∩ faces x.2).card = 2) ∧
    (∀ i, i ≠ 0 → ∃ j < i, (faces i ∩ faces j).card = 2) ∧
    (Finset.univ.filter fun e : Fin 9 × Fin 9 ↦
      e.1 < e.2 ∧ ∃ i, e.1 ∈ faces i ∧ e.2 ∈ faces i).card = 21 := by
  refine ⟨?_, ?_, fun v ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · revert v
    decide +kernel
  · revert v
    decide +kernel
  · revert v
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- Space, with the usual distance. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The corners `p` make a polyhedron with these faces: each face is a true triangle, and two faces
meet only in the side or the corner they have in common, if any. -/
def IsPolyhedron (p : Fin 9 → Space) : Prop :=
  (∀ i, AffineIndependent ℝ fun k : faces i ↦ p k) ∧
  ∀ i j, convexHull ℝ (p '' faces i) ∩ convexHull ℝ (p '' faces j) =
    convexHull ℝ (p '' (faces i ∩ faces j : Finset (Fin 9)))

/-! ### Planes that separate the faces -/

/-- A plane: given by `n · x = c`, or by the direction `n` across it and a corner on it, or by the
two ends of a side on it and one more direction `n` in it. -/
inductive Plane
  | plane (a b c d : ℤ)
  | vertex (a b c : ℤ) (v : Fin 9)
  | edge (a b c : ℤ) (v w : Fin 9)
  deriving DecidableEq

/-- On which side of the plane the corner `k` lies, when the corners are at `q`. -/
def side {R : Type*} [CommRing R] (q : Fin 9 → Fin 3 → R) : Plane → Fin 9 → R
  | .plane a b c d, k => a * q k 0 + b * q k 1 + c * q k 2 - d
  | .vertex a b c v, k => a * (q k 0 - q v 0) + b * (q k 1 - q v 1) + c * (q k 2 - q v 2)
  | .edge a b c v w, k =>
    a * ((q w 1 - q v 1) * (q k 2 - q v 2) - (q w 2 - q v 2) * (q k 1 - q v 1)) +
    b * ((q w 2 - q v 2) * (q k 0 - q v 0) - (q w 0 - q v 0) * (q k 2 - q v 2)) +
    c * ((q w 0 - q v 0) * (q k 1 - q v 1) - (q w 1 - q v 1) * (q k 0 - q v 0))

/-- The corner is on the plane by its definition. -/
def Plane.Has : Plane → Fin 9 → Prop
  | .plane .., _ => False
  | .vertex _ _ _ v, k => k = v
  | .edge _ _ _ v w, k => k = v ∨ k = w

instance (t : Plane) (k : Fin 9) : Decidable (t.Has k) := by
  cases t <;> unfold Plane.Has <;> infer_instance

theorem side_eq_zero {R : Type*} [CommRing R] (q : Fin 9 → Fin 3 → R) {t : Plane} {k : Fin 9}
    (h : t.Has k) : side q t k = 0 := by
  cases t with
  | plane => exact h.elim
  | vertex a b c v =>
    obtain rfl : k = v := h
    simp [side]
  | edge a b c v w =>
    rcases (h : k = v ∨ k = w) with rfl | rfl
    · simp [side]
    · simp only [side]
      ring

theorem side_cast (q : Fin 9 → Fin 3 → ℤ) (t : Plane) (k : Fin 9) :
    side (fun k i ↦ (q k i : ℝ)) t k = (side q t k : ℤ) := by
  cases t <;> simp [side]

/-- The function whose sign tells the side, on the whole space. -/
def affine (n : Fin 3 → ℝ) (d : ℝ) (x : Space) : ℝ := n 0 * x 0 + n 1 * x 1 + n 2 * x 2 - d

theorem exists_affine (q : Fin 9 → Fin 3 → ℝ) (t : Plane) :
    ∃ n d, ∀ k, side q t k = affine n d (WithLp.toLp 2 (q k)) := by
  cases t with
  | plane a b c d => exact ⟨![a, b, c], d, fun k ↦ by simp [side, affine]⟩
  | vertex a b c v =>
    refine ⟨![a, b, c], a * q v 0 + b * q v 1 + c * q v 2, fun k ↦ ?_⟩
    simp [side, affine]
    ring
  | edge a b c v w =>
    refine ⟨![b * (q w 2 - q v 2) - c * (q w 1 - q v 1), c * (q w 0 - q v 0) - a * (q w 2 - q v 2),
      a * (q w 1 - q v 1) - b * (q w 0 - q v 0)],
      (b * (q w 2 - q v 2) - c * (q w 1 - q v 1)) * q v 0 +
      (c * (q w 0 - q v 0) - a * (q w 2 - q v 2)) * q v 1 +
      (a * (q w 1 - q v 1) - b * (q w 0 - q v 0)) * q v 2, fun k ↦ ?_⟩
    simp [side, affine]
    ring

theorem affine_comb (n : Fin 3 → ℝ) (d : ℝ) (x y : Space) {a b : ℝ} (h : a + b = 1) :
    affine n d (a • x + b • y) = a * affine n d x + b * affine n d y := by
  simp only [affine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination d * h

/-- A point of the hull of `p '' A` on a plane that has `p '' A` on one side is in the hull of the
corners on the plane. -/
theorem mem_hull {p : Fin 9 → Space} {A B : Finset (Fin 9)} {n : Fin 3 → ℝ} {d : ℝ}
    (hB : ∀ k ∈ A, k ∈ B → affine n d (p k) = 0) (hA : ∀ k ∈ A, k ∉ B → 0 < affine n d (p k))
    {x : Space} (hx : x ∈ convexHull ℝ (p '' A)) :
    0 ≤ affine n d x ∧
      (affine n d x = 0 → x ∈ convexHull ℝ (p '' (A ∩ B : Finset (Fin 9)))) := by
  let C : Set Space := {x | 0 ≤ affine n d x ∧
    (affine n d x = 0 → x ∈ convexHull ℝ (p '' (A ∩ B : Finset (Fin 9))))}
  have hC : Convex ℝ C := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    have e := affine_comb n d x y hab
    refine ⟨by rw [e]; positivity, fun h ↦ ?_⟩
    rw [e] at h
    have h1 : a * affine n d x = 0 := by nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
    have h2 : b * affine n d y = 0 := by nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
    rcases mul_eq_zero.1 h1 with ha0 | hx0
    · obtain rfl : b = 1 := by linarith
      simpa [ha0] using hy' (by simpa using h2)
    rcases mul_eq_zero.1 h2 with hb0 | hy0
    · obtain rfl : a = 1 := by linarith
      simpa [hb0] using hx' hx0
    exact convex_convexHull ℝ _ (hx' hx0) (hy' hy0) ha hb hab
  refine convexHull_min (s := p '' A) (t := C) ?_ hC hx
  rintro _ ⟨k, hk, rfl⟩
  have hk : k ∈ A := hk
  by_cases hkB : k ∈ B
  · exact ⟨(hB k hk hkB).ge, fun _ ↦ subset_convexHull ℝ _ ⟨k, by simp [hk, hkB], rfl⟩⟩
  · exact ⟨(hA k hk hkB).le, fun h ↦ absurd h (hA k hk hkB).ne'⟩

/-- Two faces on the two sides of a plane meet in what they have in common on it. -/
theorem hull_inter {p : Fin 9 → Space} {A B : Finset (Fin 9)} {n : Fin 3 → ℝ} {d : ℝ}
    (h0 : ∀ k ∈ A, k ∈ B → affine n d (p k) = 0) (hA : ∀ k ∈ A, k ∉ B → 0 < affine n d (p k))
    (hB : ∀ k ∈ B, k ∉ A → affine n d (p k) < 0) :
    convexHull ℝ (p '' A) ∩ convexHull ℝ (p '' B) =
      convexHull ℝ (p '' (A ∩ B : Finset (Fin 9))) := by
  have neg (x : Space) : affine (-n) (-d) x = -affine n d x := by
    simp only [affine, Pi.neg_apply]
    ring
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono (image_mono (by simp)))
    (convexHull_mono (image_mono (by simp))))
  rintro x ⟨h1, h2⟩
  have a1 := mem_hull h0 hA h1
  have a2 := mem_hull (A := B) (B := A) (n := -n) (d := -d)
    (fun k hk hk' ↦ by rw [neg, h0 k hk' hk, neg_zero])
    (fun k hk hk' ↦ by rw [neg]; linarith [hB k hk hk']) h2
  rw [neg] at a2
  exact a1.2 (le_antisymm (by linarith [a2.1]) a1.1)

/-! ### The corners at the start -/

/-- The corners at the start. -/
def start : Fin 9 → Fin 3 → ℤ :=
  ![![0, 0, -60], ![-90, -75, 15], ![0, 0, 60], ![-90, 75, -15], ![90, 0, 0],
    ![-16, -35, 83], ![-32, 5, -29], ![-32, -5, 29], ![-16, 35, -83]]

/-- For each two faces a plane between them. -/
def table : List (Fin 14 × Fin 14 × Plane) :=
  [(0, 1, .edge (-1) 0 0 1 3), (0, 2, .edge 0 (-1) 0 0 1), (0, 3, .vertex (-2) (-1) (-2) 0),
    (0, 4, .vertex 0 0 (-1) 1), (0, 5, .plane (-1) 0 (-1) 0), (0, 6, .vertex (-4) 0 (-5) 1),
    (0, 7, .plane (-2) (-1) (-2) 118), (0, 8, .edge 0 0 1 0 3), (0, 9, .vertex (-1) (-1) 0 0),
    (0, 10, .vertex (-1) (-1) (-1) 3), (0, 11, .plane (-1) 0 (-1) 31),
    (0, 12, .vertex (-9) (-8) (-5) 3), (0, 13, .plane (-6) (-5) (-3) 175),
    (1, 2, .vertex (-1) 1 1 1), (1, 3, .plane (-1) 0 1 31), (1, 4, .edge 0 (-1) 0 2 1),
    (1, 5, .vertex (-1) 0 (-1) 2), (1, 6, .vertex (-9) 8 5 1), (1, 7, .plane (-6) 5 3 175),
    (1, 8, .vertex 0 0 1 3), (1, 9, .plane (-1) 0 1 0), (1, 10, .edge 0 1 0 2 3),
    (1, 11, .vertex (-2) 1 2 2), (1, 12, .vertex (-4) 0 5 3), (1, 13, .plane (-2) 1 2 118),
    (2, 3, .edge 0 (-1) 0 0 6), (2, 4, .vertex 0 0 (-1) 1), (2, 5, .plane (-1) 0 (-1) 0),
    (2, 6, .edge 0 (-1) 0 6 1), (2, 7, .vertex 0 (-1) (-1) 6), (2, 8, .vertex 0 (-1) 1 0),
    (2, 9, .vertex (-1) (-1) 0 0), (2, 10, .plane 0 (-1) (-1) 0), (2, 11, .plane (-1) 0 (-1) 31),
    (2, 12, .plane 0 (-2) (-1) 16), (2, 13, .plane 0 (-2) (-1) 16), (3, 4, .plane 0 0 (-1) (-8)),
    (3, 5, .vertex 0 0 (-1) 4), (3, 6, .vertex 1 0 (-1) 6), (3, 7, .edge 0 1 0 6 4),
    (3, 8, .vertex 0 (-1) 1 0), (3, 9, .edge 0 (-1) 0 0 4), (3, 10, .plane 0 (-1) (-1) (-12)),
    (3, 11, .vertex 0 0 (-1) 4), (3, 12, .plane 0 (-3) (-1) (-7)), (3, 13, .vertex 0 (-3) (-1) 4),
    (4, 5, .edge 0 0 1 5 2), (4, 6, .edge 0 2 (-3) 5 1), (4, 7, .vertex (-6) 5 3 5),
    (4, 8, .plane 0 0 1 0), (4, 9, .plane 0 0 1 7), (4, 10, .vertex 0 (-1) 1 2),
    (4, 11, .vertex 0 (-1) 1 2), (4, 12, .plane 0 (-1) 1 47), (4, 13, .plane 0 (-1) 1 47),
    (5, 6, .vertex 1 0 0 5), (5, 7, .edge 1 0 0 5 4), (5, 8, .plane 0 0 1 (-8)),
    (5, 9, .vertex 0 0 1 4), (5, 10, .vertex 1 (-1) 0 2), (5, 11, .edge 0 (-1) 0 2 4),
    (5, 12, .plane 1 (-1) 0 (-14)), (5, 13, .vertex 1 0 2 4), (6, 7, .edge (-1) 0 0 5 6),
    (6, 8, .plane (-1) (-1) 0 21), (6, 9, .plane (-1) (-1) 0 13),
    (6, 10, .plane 0 (-2) (-1) (-16)), (6, 11, .plane 0 (-3) (-1) 7),
    (6, 12, .plane 0 (-3) (-1) 0), (6, 13, .plane 0 (-3) (-1) 7), (7, 8, .plane 0 (-1) 1 (-47)),
    (7, 9, .vertex (-1) 0 2 4), (7, 10, .plane 0 (-2) (-1) (-16)), (7, 11, .vertex 0 (-3) (-1) 4),
    (7, 12, .plane 0 (-3) (-1) (-7)), (7, 13, .vertex 0 (-3) (-1) 4), (8, 9, .edge 0 0 1 0 8),
    (8, 10, .vertex 0 0 (-1) 3), (8, 11, .plane 0 0 (-1) 7), (8, 12, .edge 0 (-2) 3 8 3),
    (8, 13, .vertex (-6) (-5) (-3) 8), (9, 10, .plane 0 (-1) (-1) (-12)),
    (9, 11, .vertex 0 0 (-1) 4), (9, 12, .vertex 1 0 0 8), (9, 13, .edge 1 0 0 8 4),
    (10, 11, .edge 0 (-1) 0 7 2), (10, 12, .edge 0 1 0 7 3), (10, 13, .vertex 0 1 1 7),
    (11, 12, .vertex 1 (-1) 0 7), (11, 13, .edge 0 (-1) 0 7 4), (12, 13, .edge 0 0 1 7 8)]

theorem table_complete : ∀ i j, i < j → ∃ t ∈ table, t.1 = i ∧ t.2.1 = j := by
  decide +kernel

theorem table_sides : ∀ t ∈ table, ∀ k,
    (k ∈ faces t.1 → k ∈ faces t.2.1 → t.2.2.Has k) ∧
    (k ∈ faces t.1 → k ∉ faces t.2.1 → 0 < side start t.2.2 k) ∧
    (k ∈ faces t.2.1 → k ∉ faces t.1 → side start t.2.2 k < 0) := by
  decide +kernel

theorem table_faces : ∀ i, ∀ k ∈ faces i, ∃ t ∈ table, side start t.2.2 k ≠ 0 ∧
    ∀ l ∈ faces i, l ≠ k → t.2.2.Has l := by
  decide +kernel

/-- Corners for which the planes of `table` still have the same sides make a polyhedron. -/
theorem isPolyhedron_of_sides {q : Fin 9 → Fin 3 → ℝ}
    (h : ∀ t ∈ table, ∀ k, (0 < side start t.2.2 k → 0 < side q t.2.2 k) ∧
      (side start t.2.2 k < 0 → side q t.2.2 k < 0)) :
    IsPolyhedron fun k ↦ WithLp.toLp 2 (q k) := by
  constructor
  · intro i
    rw [affineIndependent_iff]
    intro s w hw hs k hk
    obtain ⟨t, ht, h1, h2⟩ := table_faces i k k.2
    obtain ⟨n, d, e⟩ := exists_affine q t.2.2
    have h3 : side q t.2.2 k ≠ 0 := by
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · exact ((h t ht k).2 h1).ne
      · exact ((h t ht k).1 h1).ne'
    have h4 : ∑ l ∈ s, w l * side q t.2.2 l = 0 := by
      have c (i : Fin 3) : ∑ l ∈ s, w l * q l i = 0 := by
        have := congrArg (fun x : Space ↦ x i) hs
        simpa using this
      have : ∀ l ∈ s, w l * side q t.2.2 l =
          n 0 * (w l * q l 0) + n 1 * (w l * q l 1) + n 2 * (w l * q l 2) - d * w l := by
        intro l _
        rw [e, affine]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, c, c, c, hw]
      ring
    rw [Finset.sum_eq_single_of_mem k hk (fun l _ hl ↦ by
      rw [side_eq_zero q (h2 l l.2 (fun e ↦ hl (Subtype.ext e))), mul_zero])] at h4
    exact (mul_eq_zero.1 h4).resolve_right h3
  · have key : ∀ i j, i < j → convexHull ℝ ((fun k ↦ (WithLp.toLp 2 (q k) : Space)) '' faces i) ∩
        convexHull ℝ ((fun k ↦ (WithLp.toLp 2 (q k) : Space)) '' faces j) =
        convexHull ℝ ((fun k ↦ (WithLp.toLp 2 (q k) : Space)) ''
          (faces i ∩ faces j : Finset (Fin 9))) := by
      intro i j hij
      obtain ⟨t, ht, rfl, rfl⟩ := table_complete i j hij
      obtain ⟨n, d, e⟩ := exists_affine q t.2.2
      refine hull_inter (n := n) (d := d) (fun k h1 h2 ↦ ?_) (fun k h1 h2 ↦ ?_) (fun k h1 h2 ↦ ?_)
        <;> rw [← e]
      · exact side_eq_zero q ((table_sides t ht k).1 h1 h2)
      · exact (h t ht k).1 ((table_sides t ht k).2.1 h1 h2)
      · exact (h t ht k).2 ((table_sides t ht k).2.2 h1 h2)
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact key i j hij
    · simp
    · rw [inter_comm, key j i hij, Finset.inter_comm]

/-! ### The motion

Corner `4` is at `(90 c, 90 s, 0)`, `c` and `s` being the cosine and the sine of the angle. The
half-turn about the line of direction `v = (-2, y, v₃)` through the middle of `1` and `4` takes `0`
to `5` and `2` to `6`. -/

noncomputable section

/-- Third component of `v`, which makes `v` perpendicular to `14`. -/
def v₃ (c s y : ℝ) : ℝ := -12 * (c + 1) + (6 * s + 5) * y

/-- The square of the length of `v`. -/
def sq (c s y : ℝ) : ℝ := 4 + y ^ 2 + v₃ c s y ^ 2

/-- Twice the component along `v` of the way from `1` to `0`, over the square of the length. -/
def l₀ (c s y : ℝ) : ℝ := 2 * (-180 + 75 * y - 75 * v₃ c s y) / sq c s y

/-- The same from `1` to `2`. -/
def l₂ (c s y : ℝ) : ℝ := 2 * (-180 + 75 * y + 45 * v₃ c s y) / sq c s y

/-- Corner `5`. -/
def corner₅ (c s y : ℝ) : Fin 3 → ℝ :=
  ![90 * c - 90 - 2 * l₀ c s y, 90 * s - 75 + l₀ c s y * y, 75 + l₀ c s y * v₃ c s y]

/-- Corner `6`. -/
def corner₆ (c s y : ℝ) : Fin 3 → ℝ :=
  ![90 * c - 90 - 2 * l₂ c s y, 90 * s - 75 + l₂ c s y * y, -45 + l₂ c s y * v₃ c s y]

/-- What the square of `06` exceeds its first value by, before the correction by `y`. -/
def excess (c s : ℝ) : ℝ := (90 - 90 * c) ^ 2 + (75 - 90 * s) ^ 2 + 15 ^ 2 - 2010

/-- Coefficient of `y²` in the equation of `y`. -/
def A (c s : ℝ) : ℝ := excess c s * (1 + (6 * s + 5) ^ 2) -
  4 * (75 - 75 * (6 * s + 5)) * (75 + 45 * (6 * s + 5))

/-- Coefficient of `y`. -/
def B (c s : ℝ) : ℝ := -24 * excess c s * (c + 1) * (6 * s + 5) -
  4 * ((-180 + 900 * (c + 1)) * (75 + 45 * (6 * s + 5)) +
    (75 - 75 * (6 * s + 5)) * (-180 - 540 * (c + 1)))

/-- Constant term. -/
def C (c s : ℝ) : ℝ := excess c s * (4 + 144 * (c + 1) ^ 2) -
  4 * (-180 + 900 * (c + 1)) * (-180 - 540 * (c + 1))

/-- The discriminant. -/
def disc (c s : ℝ) : ℝ := B c s ^ 2 - 4 * A c s * C c s

/-- The root `y`. -/
def root (c s : ℝ) : ℝ := (-B c s + √(disc c s)) / (2 * A c s)

theorem sq_pos (c s y : ℝ) : 0 < sq c s y := by
  unfold sq
  positivity

/-- The equation of `y` makes the distances `06` and `25` constant. -/
theorem root_eq {c s : ℝ} (hA : A c s ≠ 0) (hD : 0 ≤ disc c s) :
    excess c s * sq c s (root c s) =
      4 * (-180 + 75 * root c s - 75 * v₃ c s (root c s)) *
        (-180 + 75 * root c s + 45 * v₃ c s (root c s)) := by
  have h1 : 2 * A c s * root c s + B c s = √(disc c s) := by
    rw [root]
    field_simp
    ring
  have h2 : A c s * root c s ^ 2 + B c s * root c s + C c s = 0 := by
    have h3 := sq_sqrt hD
    rw [← h1, disc] at h3
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero four_ne_zero hA)
    linear_combination h3
  rw [A, B, C] at h2
  rw [sq, v₃]
  linear_combination h2

/-- Square of the distance of two corners. -/
def dsq (a b : Fin 3 → ℝ) : ℝ := (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2

/-- Corner `4`. -/
def corner₄ (c s : ℝ) : Fin 3 → ℝ := ![90 * c, 90 * s, 0]

/-- The sides at the corners `5` and `6` keep their lengths. -/
theorem lengths {c s y : ℝ} (hcs : s ^ 2 + c ^ 2 = 1)
    (hy : excess c s * sq c s y =
      4 * (-180 + 75 * y - 75 * v₃ c s y) * (-180 + 75 * y + 45 * v₃ c s y)) :
    dsq ![0, 0, -60] (corner₆ c s y) = 2010 ∧
    dsq ![0, 0, 60] (corner₅ c s y) = 2010 ∧
    dsq (corner₅ c s y) (corner₆ c s y) = 14400 ∧
    dsq (corner₅ c s y) ![-90, -75, 15] = 11700 ∧
    dsq (corner₅ c s y) (corner₄ c s) = 19350 ∧
    dsq (corner₆ c s y) ![-90, -75, 15] = 11700 ∧
    dsq (corner₆ c s y) (corner₄ c s) = 15750 := by
  have hN := (sq_pos c s y).ne'
  have h0 : l₀ c s y * sq c s y = 2 * (-180 + 75 * y - 75 * v₃ c s y) := div_mul_cancel₀ _ hN
  have h2 : l₂ c s y * sq c s y = 2 * (-180 + 75 * y + 45 * v₃ c s y) := div_mul_cancel₀ _ hN
  have e2 : excess c s = 2 * l₂ c s y * (-180 + 75 * y - 75 * v₃ c s y) := by
    refine mul_right_cancel₀ hN ?_
    linear_combination hy - 2 * (-180 + 75 * y - 75 * v₃ c s y) * h2
  have e0 : excess c s = 2 * l₀ c s y * (-180 + 75 * y + 45 * v₃ c s y) := by
    refine mul_right_cancel₀ hN ?_
    linear_combination hy - 2 * (-180 + 75 * y + 45 * v₃ c s y) * h0
  have hv : v₃ c s y = -12 * (c + 1) + (6 * s + 5) * y := rfl
  simp only [dsq, corner₄, corner₅, corner₆, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [excess] at e0 e2
  rw [sq] at h0 h2
  generalize v₃ c s y = z at *
  generalize l₀ c s y = l at *
  generalize l₂ c s y = m at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination e2 + m * h2 - 30 * m * hv
  · linear_combination e0 + l * h0 - 30 * l * hv
  · linear_combination (l - m) * (h0 - h2)
  · linear_combination l * h0 - 30 * l * hv + 8100 * hcs
  · linear_combination l * h0
  · linear_combination m * h2 - 30 * m * hv + 8100 * hcs
  · linear_combination m * h2

/-- The half-turn about the first axis, which takes the one half of the figure to the other. -/
def turn (a : Fin 3 → ℝ) : Fin 3 → ℝ := ![a 0, -a 1, -a 2]

theorem dsq_turn (a b : Fin 3 → ℝ) : dsq (turn a) (turn b) = dsq a b := by
  simp only [dsq, turn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The corners when corner `4` has turned by the angle `x`. -/
def corners (x : ℝ) : Fin 9 → Fin 3 → ℝ :=
  ![![0, 0, -60], ![-90, -75, 15], ![0, 0, 60], ![-90, 75, -15], corner₄ (cos x) (sin x),
    corner₅ (cos x) (sin x) (root (cos x) (sin x)),
    corner₆ (cos x) (sin x) (root (cos x) (sin x)),
    turn (corner₆ (cos (-x)) (sin (-x)) (root (cos (-x)) (sin (-x)))),
    turn (corner₅ (cos (-x)) (sin (-x)) (root (cos (-x)) (sin (-x))))]

/-- The angle `x` is good for the root: it is defined and real. -/
def Good (x : ℝ) : Prop := A (cos x) (sin x) ≠ 0 ∧ 0 ≤ disc (cos x) (sin x)

/-- The sides of the triangles, with the squares of their lengths. -/
def sides : List (Fin 9 × Fin 9 × ℝ) :=
  [(0, 1, 19350), (0, 3, 15750), (1, 3, 23400), (2, 1, 15750), (2, 3, 19350), (0, 4, 11700),
    (2, 4, 11700), (0, 6, 2010), (2, 5, 2010), (5, 6, 14400), (5, 1, 11700), (5, 4, 19350),
    (6, 1, 11700), (6, 4, 15750), (2, 7, 2010), (0, 8, 2010), (8, 7, 14400), (8, 3, 11700),
    (8, 4, 19350), (7, 3, 11700), (7, 4, 15750)]

theorem dsq_sides {x : ℝ} (h : Good x) (h' : Good (-x)) :
    ∀ e ∈ sides, dsq (corners x e.1) (corners x e.2.1) = e.2.2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lengths (sin_sq_add_cos_sq x) (root_eq h.1 h.2)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := lengths (sin_sq_add_cos_sq (-x)) (root_eq h'.1 h'.2)
  rw [← dsq_turn] at b1 b2 b3 b4 b5 b6 b7
  have o0 : turn ![0, 0, -60] = ![0, 0, 60] := by simp [turn]
  have o2 : turn ![0, 0, 60] = ![0, 0, -60] := by simp [turn]
  have o1 : turn ![-90, -75, 15] = ![-90, 75, -15] := by simp [turn]
  have o4 : turn (corner₄ (cos (-x)) (sin (-x))) = corner₄ (cos x) (sin x) := by
    simp [turn, corner₄]
  rw [o0] at b1
  rw [o2] at b2
  rw [o1] at b4 b6
  rw [o4] at b5 b7
  have t := sin_sq_add_cos_sq x
  simp only [sides, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7⟩
  · norm_num [corners, dsq]
  · norm_num [corners, dsq]
  · norm_num [corners, dsq]
  · norm_num [corners, dsq]
  · norm_num [corners, dsq]
  · simp only [corners, dsq, corner₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 8100 * t
  · simp only [corners, dsq, corner₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 8100 * t

/-! ### The start of the motion -/

theorem disc_start : disc 1 0 = 220800 ^ 2 := by
  norm_num [disc, A, B, C, excess]

theorem root_start : root 1 0 = 5 := by
  rw [root, disc_start, sqrt_sq (by norm_num)]
  norm_num [A, B, excess]

theorem corners_start : corners 0 = fun k i ↦ (start k i : ℝ) := by
  have h5 : corner₅ 1 0 5 = ![-16, -35, 83] := by
    norm_num [corner₅, l₀, sq, v₃]
  have h6 : corner₆ 1 0 5 = ![-32, 5, -29] := by
    norm_num [corner₆, l₂, sq, v₃]
  funext k i
  simp only [corners, neg_zero, cos_zero, sin_zero, root_start, h5, h6]
  fin_cases k <;> fin_cases i <;> norm_num [start, corner₄, turn]

theorem good_start : ∀ᶠ x in 𝓝 (0 : ℝ), Good x := by
  have hA : ContinuousAt (fun x : ℝ ↦ A (cos x) (sin x)) 0 := by
    unfold A excess
    fun_prop
  have hD : ContinuousAt (fun x : ℝ ↦ disc (cos x) (sin x)) 0 := by
    unfold disc A B C excess
    fun_prop
  have h1 : A (cos 0) (sin 0) ≠ 0 := by norm_num [A, excess]
  have h2 : 0 < disc (cos 0) (sin 0) := by
    rw [cos_zero, sin_zero, disc_start]
    norm_num
  filter_upwards [hA.eventually_ne h1, hD.eventually (lt_mem_nhds h2)] with x h3 h4
  exact ⟨h3, h4.le⟩

theorem continuousAt_corners {x : ℝ} (h : Good x) (h' : Good (-x)) (k : Fin 9) (i : Fin 3) :
    ContinuousAt (fun x ↦ corners x k i) x := by
  have hr {x : ℝ} (h : Good x) : ContinuousAt (fun x ↦ root (cos x) (sin x)) x := by
    unfold root
    refine ContinuousAt.div ?_ ?_ (mul_ne_zero two_ne_zero h.1)
    · unfold disc A B C excess
      fun_prop
    · unfold A excess
      fun_prop
  have hv {x : ℝ} (h : Good x) :
      ContinuousAt (fun x ↦ v₃ (cos x) (sin x) (root (cos x) (sin x))) x := by
    have := hr h
    unfold v₃
    fun_prop
  have hl {x : ℝ} (h : Good x) :
      ContinuousAt (fun x ↦ l₀ (cos x) (sin x) (root (cos x) (sin x))) x ∧
      ContinuousAt (fun x ↦ l₂ (cos x) (sin x) (root (cos x) (sin x))) x := by
    have h1 := hr h
    have h2 := hv h
    have h3 : ContinuousAt (fun x ↦ sq (cos x) (sin x) (root (cos x) (sin x))) x := by
      unfold sq
      fun_prop
    constructor
    · exact ContinuousAt.div (by fun_prop) h3 (sq_pos _ _ _).ne'
    · exact ContinuousAt.div (by fun_prop) h3 (sq_pos _ _ _).ne'
  have h5 {x : ℝ} (h : Good x) (i : Fin 3) :
      ContinuousAt (fun x ↦ corner₅ (cos x) (sin x) (root (cos x) (sin x)) i) x := by
    have h1 := hr h
    have h2 := hv h
    have h3 := (hl h).1
    fin_cases i <;> simp only [corner₅, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  have h6 {x : ℝ} (h : Good x) (i : Fin 3) :
      ContinuousAt (fun x ↦ corner₆ (cos x) (sin x) (root (cos x) (sin x)) i) x := by
    have h1 := hr h
    have h2 := hv h
    have h3 := (hl h).2
    fin_cases i <;> simp only [corner₆, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  have h7 (i : Fin 3) : ContinuousAt
      (fun x ↦ corner₆ (cos (-x)) (sin (-x)) (root (cos (-x)) (sin (-x))) i) x :=
    ContinuousAt.comp (f := fun x : ℝ ↦ -x) (h6 h' i) continuousAt_neg
  have h8 (i : Fin 3) : ContinuousAt
      (fun x ↦ corner₅ (cos (-x)) (sin (-x)) (root (cos (-x)) (sin (-x))) i) x :=
    ContinuousAt.comp (f := fun x : ℝ ↦ -x) (h5 h' i) continuousAt_neg
  fin_cases k
  · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const
  · fin_cases i <;> simp only [corners, corner₄, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  · exact h5 h i
  · exact h6 h i
  · fin_cases i
    · exact h7 0
    · exact (h7 1).neg
    · exact (h7 2).neg
  · fin_cases i
    · exact h8 0
    · exact (h8 1).neg
    · exact (h8 2).neg

theorem sides_start : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ t ∈ table, ∀ k,
    (0 < side start t.2.2 k → 0 < side (corners x) t.2.2 k) ∧
      (side start t.2.2 k < 0 → side (corners x) t.2.2 k < 0) := by
  have h0 := good_start.self_of_nhds
  have hc (t : Plane) (k : Fin 9) : ContinuousAt (fun x ↦ side (corners x) t k) 0 := by
    have h (k : Fin 9) (i : Fin 3) := continuousAt_corners h0 (by simpa using h0) k i
    cases t <;> simp only [side] <;> fun_prop
  have e (t : Plane) (k : Fin 9) : side (corners 0) t k = (side start t k : ℤ) := by
    rw [corners_start, side_cast]
  have key (n : Fin table.length) (k : Fin 9) : ∀ᶠ x in 𝓝 (0 : ℝ),
      (0 < side start (table.get n).2.2 k → 0 < side (corners x) (table.get n).2.2 k) ∧
      (side start (table.get n).2.2 k < 0 → side (corners x) (table.get n).2.2 k < 0) := by
    have hk := hc (table.get n).2.2 k
    rcases lt_trichotomy (side start (table.get n).2.2 k) 0 with h | h | h
    · have h1 : side (corners 0) (table.get n).2.2 k < 0 := by rw [e]; exact_mod_cast h
      filter_upwards [hk.eventually (gt_mem_nhds h1)] with x hx
      exact ⟨fun h' ↦ absurd h' h.not_gt, fun _ ↦ hx⟩
    · exact Eventually.of_forall fun x ↦ ⟨fun h' ↦ absurd h h'.ne', fun h' ↦ absurd h h'.ne⟩
    · have h1 : 0 < side (corners 0) (table.get n).2.2 k := by rw [e]; exact_mod_cast h
      filter_upwards [hk.eventually (lt_mem_nhds h1)] with x hx
      exact ⟨fun _ ↦ hx, fun h' ↦ absurd h' h.not_gt⟩
  filter_upwards [eventually_all.2 fun n ↦ eventually_all.2 (key n)] with x hx t ht k
  obtain ⟨n, rfl⟩ := List.get_of_mem ht
  exact hx n k

/-- The corners in space when corner `4` has turned by the angle `x`. -/
def motion (x : ℝ) (k : Fin 9) : Space := WithLp.toLp 2 (corners x k)

theorem dist_motion (x : ℝ) (u v : Fin 9) :
    dist (motion x u) (motion x v) = √(dsq (corners x u) (corners x v)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [motion, dsq, Real.dist_eq, sq_abs]

theorem faces_sides : ∀ i, ∀ u ∈ faces i, ∀ v ∈ faces i, u = v ∨
    (∃ e ∈ sides.map fun e ↦ (e.1, e.2.1), e = (u, v) ∨ e = (v, u)) := by
  simp only [sides, List.map_cons, List.map_nil]
  decide +kernel

/-- **p. 495**: a closed polyhedron that bends. For the angles `x` of a certain interval, the
corners `p x` move continuously; they always make a polyhedron with the `14` triangles of `faces`,
which does not cut through itself; every triangle keeps its sides; and no two of the figures are
equal, since the distance of the corners `1` and `4` never takes the same value twice. -/
@[euler "E819, 495"]
theorem bends : ∃ ε > 0, ∃ p : ℝ → Fin 9 → Space,
    (∀ k, ContinuousOn (fun x ↦ p x k) (Ioo (-ε) ε)) ∧
    (∀ x ∈ Ioo (-ε) ε, IsPolyhedron (p x)) ∧
    (∀ x ∈ Ioo (-ε) ε, ∀ i, ∀ u ∈ faces i, ∀ v ∈ faces i,
      dist (p x u) (p x v) = dist (p 0 u) (p 0 v)) ∧
    InjOn (fun x ↦ dist (p x 1) (p x 4)) (Ioo (-ε) ε) := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (good_start.and sides_start)
  have hsub {x : ℝ} (hx : x ∈ Ioo (-min δ (1 / 2)) (min δ (1 / 2))) :
      Good x ∧ Good (-x) ∧ |x| < 1 / 2 := by
    have h1 : |x| < min δ (1 / 2) := abs_lt.2 hx
    have h2 := lt_of_lt_of_le h1 (min_le_left _ _)
    exact ⟨(h (by simpa using h2)).1, (h (by simpa using h2)).1,
      lt_of_lt_of_le h1 (min_le_right _ _)⟩
  have h0 := good_start.self_of_nhds
  refine ⟨min δ (1 / 2), by positivity, motion, fun k x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx i u hu v hv ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · obtain ⟨h1, h2, -⟩ := hsub hx
    refine ContinuousAt.continuousWithinAt ?_
    exact (PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 fun i ↦ continuousAt_corners h1 h2 k i)
  · refine isPolyhedron_of_sides (h ?_).2
    simpa using lt_of_lt_of_le (abs_lt.2 hx) (min_le_left _ _)
  · obtain ⟨h1, h2, -⟩ := hsub hx
    rcases faces_sides i u hu v hv with rfl | ⟨e, he, h3⟩
    · simp
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    have a := dsq_sides h1 h2 e he'
    have b := dsq_sides h0 (by simpa using h0) e he'
    rcases h3 with h3 | h3 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    · rw [dist_motion, dist_motion, a, b]
    · rw [dist_comm, dist_motion, dist_comm (motion 0 _), dist_motion, a, b]
  · obtain ⟨-, -, h1⟩ := hsub hx
    obtain ⟨-, -, h2⟩ := hsub hy
    have pos (x : ℝ) : 0 ≤ dsq (corners x 1) (corners x 4) := by
      unfold dsq
      positivity
    simp only [dist_motion] at hxy
    rw [sqrt_inj (pos x) (pos y)] at hxy
    simp only [corners, dsq, corner₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hxy
    have e : 6 * (cos x - cos y) + 5 * (sin x - sin y) = 0 := by
      linear_combination hxy / 2700 - 3 * sin_sq_add_cos_sq x + 3 * sin_sq_add_cos_sq y
    rw [cos_sub_cos, sin_sub_sin] at e
    rw [abs_lt] at h1 h2
    have hs : |(x + y) / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have s1 : sin ((x + y) / 2) < 1 / 2 := lt_of_le_of_lt (le_abs_self _)
      (lt_of_le_of_lt abs_sin_le_abs hs)
    have c1 : 7 / 8 ≤ cos ((x + y) / 2) := by
      have := one_sub_sq_div_two_le_cos (x := (x + y) / 2)
      have h3 : ((x + y) / 2) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]
        gcongr
      linarith
    have h4 : sin ((x - y) / 2) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right
        (show 5 * cos ((x + y) / 2) - 6 * sin ((x + y) / 2) ≠ 0 by linarith)
      linear_combination e / 2
    have h5 := (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_gt_three])
      (by linarith [pi_gt_three])).1 h4
    linarith

end

end Euler.E819
