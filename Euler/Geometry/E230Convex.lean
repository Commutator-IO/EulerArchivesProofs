/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import LeanPool.Polytopes.EulerRelation
import Euler.Attr

@[expose] public section

/-!
# Euler, E230: `S + H = A + 2` for every convex solid (Proposition IV, § 33, p. 119)

Leonhard Euler, « Elementa doctrinae solidorum », Novi Commentarii academiae scientiarum
Petropolitanae 4 (1758), pp. 109–140.

**What the page states.** « In omni solido hedris planis incluso aggregatum ex numero angulorum
solidorum et ex numero hedrarum binario excedit numerum acierum »: in every solid enclosed by plane
faces the number `S` of the solid angles and the number `H` of the faces together exceed by two the
number `A` of the edges. Euler confesses that he has not been able to find a firm proof, and lets an
induction from the known kinds of solids take its place.

**What this file proves.** The proposition for every convex solid (`proposition_4`): a bounded part
of the space, with inner points, on one side of each of finitely many planes. The faces of any
dimension are defined without the planes, as the convex parts of the solid that contain both ends of
a segment of the solid as soon as they contain an inner point of it. The formula holds in a space of
any dimension, with alternate signs
(`EulerRelation.sum_neg_one_pow_mul_faceCount_halfspaceInter`). The proof was first written here;
it is now in Lean Pool, from which this file imports it.

The proof cuts the solid, without its boundary, its faces and edges without theirs, and the
vertices, by all the planes `h = t` parallel to one plane. In each section the pieces have one
dimension less, unless they lie in it, and the formula is supposed known (`sum_pieces`). The sums
for the sections are functions of `t`, and the sum for the solid is had from their jumps.

**Already known.** Euler's own proof, in E231, has a gap. The first complete one usually cited is
Legendre's (1794), and the formula in every dimension is due to L. Schläfli and H. Poincaré.
J. Lawrence (1997) names H. Hadwiger (1955) for the first elementary proof in every dimension; we
have not read it, and do not claim that the proof by sections is new. The formula was formalized
before in HOL Light and Isabelle, and in Lean 4 in the project `tangentproofs/eulers-gem`, by
arrangements of planes.

**Limits.** Convex solids only. Euler says every solid, and there the statement fails: see
`Euler.E230.page_124`.
-/

open Finset EulerRelation

namespace Euler.E230Convex

/-- **Proposition IV** (E230, § 33), for convex solids: the number of the vertices and that of the
faces together exceed the number of the edges by two. The solid is the part of the space on one side
of each of finitely many planes; it is bounded and has inner points. The vertices are its extreme
points, the edges its faces of dimension `1`. -/
@[euler "E230, 119"]
theorem proposition_4 {I : Type*} [Fintype I] {l : I → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {b : I → ℝ} (hb : Bornology.IsBounded (halfspaceInter l b))
    (hi : (interior (halfspaceInter l b)).Nonempty) :
    ((halfspaceInter l b).extremePoints ℝ).ncard + faceCount (halfspaceInter l b) 2 =
      faceCount (halfspaceInter l b) 1 + 2 := by
  have h := sum_neg_one_pow_mul_faceCount_halfspaceInter hb (hi.mono interior_subset)
  have h3 := faceCount_finrank hi
  rw [finrank_euclideanSpace_fin] at h h3
  simp only [sum_range_succ, sum_range_zero, faceCount_zero, h3] at h
  norm_num at h
  lia

/-- The conditions are those of true solids: the cube fulfils them, with its six planes
`± xᵢ = 1`. -/
@[euler "E230, 119"]
theorem cube : ∃ l : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ,
    (∀ x, x ∈ halfspaceInter l (fun _ ↦ 1) ↔ ∀ i, |x i| ≤ 1) ∧
      Bornology.IsBounded (halfspaceInter l fun _ ↦ 1) ∧
      (interior (halfspaceInter l fun _ ↦ 1)).Nonempty := by
  let l : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := fun k ↦
    (if k.2 then (1 : ℝ) else -1) • (EuclideanSpace.proj k.1 : _ →L[ℝ] ℝ).toLinearMap
  have h : ∀ x, x ∈ halfspaceInter l (fun _ ↦ 1) ↔ ∀ i, |x i| ≤ 1 := by
    intro x
    refine ⟨fun hx i ↦ abs_le.2 ⟨?_, ?_⟩, fun hx k ↦ ?_⟩
    · have := hx (i, false)
      simp [l] at this
      linarith
    · simpa [l] using hx (i, true)
    · obtain ⟨i, s⟩ := k
      have := abs_le.1 (hx i)
      cases s <;> simp [l] <;> linarith
  refine ⟨l, h, ?_, 0, ?_⟩
  · refine (Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    have h1 : ∀ i, x i ^ 2 ≤ 1 := fun i ↦ (sq_le_one_iff_abs_le_one _).2 ((h x).1 hx i)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith [h1 0, h1 1, h1 2]
  · refine mem_interior.2 ⟨Metric.ball 0 1, fun x hx ↦ (h x).2 fun i ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self one_pos⟩
    exact (PiLp.norm_apply_le x i).trans (mem_ball_zero_iff.1 hx).le

end Euler.E230Convex
