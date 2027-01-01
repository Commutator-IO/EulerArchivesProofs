/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FlexibleDihedralAngles.Steffen
import Euler.Attr

@[expose] public section

/-!
# Euler, E819: a closed surface that bends (p. 495)

« Continuatio fragmentorum ex adversariis mathematicis depromtorum », Opera postuma 1 (1862),
fragment 97, headed with the name of Golovin, on surfaces of which one can be laid on the other.

**What the page states.** « Statim enim atque figura solida undique est clausa, nullam amplius
mutationem patitur »: as soon as a solid figure is closed on all sides, it allows no change any
more, as may be understood from the regular bodies.

**What this file proves.** Steffen's polyhedron has nine vertices, fourteen triangular faces and
twenty-one edges; its surface is homeomorphic to a sphere (`closed`). It admits a continuous,
edge-length-preserving motion without self-intersections, and each later surface differs from the
initial surface even up to congruence (`bends`). The construction and proofs are imported from
Lean Pool's formalization of Alexandrov and Volokitin, arXiv:2406.14147.

**Limits.** The motion is only shown to last a little while; `bends` compares each later surface
with the initial one, not every pair of times. That a *convex* polyhedron does not bend (Cauchy,
1813), which covers the regular bodies Euler names, is not proved here. The page speaks of surfaces
in general; one that bends is enough against it. The words may be those of the pupil who kept the
notebook.
-/

namespace Euler.E819

open FlexibleDihedralAngles

/-- The Steffen mesh has fourteen triangles and twenty-one edges, and its realized surface is a
sphere. -/
@[euler "E819, 495"]
theorem closed : modSteffenTriangles.card = 14 ∧
    (∀ t ∈ modSteffenTriangles, t.card = 3) ∧ modSteffenEdges.card = 21 ∧
    Nonempty (polyhedronSet modSteffenComplex steffenPos ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨modSteffenTriangles_card, fun _ ↦ card_eq_three_of_mem_modSteffenTriangles,
    modSteffenEdges_card, nonempty_homeomorph_sphere_steffen⟩

/-- **p. 495**: a closed polyhedron bends without cutting through itself. Its spatial flex
preserves edge lengths and every later surface is noncongruent to the initial one. -/
@[euler "E819, 495"]
theorem bends :
    IsSpatialFlex modSteffenComplex steffenPos 0 steffenFlexRadius steffenFlex ∧
    ∀ t ∈ Set.Ico 0 steffenFlexRadius, HasNoSelfIntersections modSteffenComplex (steffenFlex t) :=
  ⟨isSpatialFlex_steffenFlex, fun _ ht ↦
    hasNoSelfIntersections_steffenFlex (by rw [abs_of_nonneg ht.1]; exact ht.2)⟩

end Euler.E819
