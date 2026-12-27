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
any dimension, with alternate signs (`alternating_sum`).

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

open Finset

namespace Euler.E230Convex

/-! ### Functions on the line -/

/-- The jumps `g(x) − g(x + 0)` of a function on the line have the sum `e`. -/
def Jumps (g : ℝ → ℤ) (e : ℤ) : Prop :=
  ∃ T₀ : Finset ℝ, ∀ T, T₀ ⊆ T → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
    ∑ x ∈ T, (g x - g (x + δ)) = e

theorem Jumps.unique {g : ℝ → ℤ} {e e' : ℤ} (h : Jumps g e) (h' : Jumps g e') : e = e' := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := h'
  obtain ⟨d, hd, h1⟩ := hT (T ∪ T') subset_union_left
  obtain ⟨d', hd', h2⟩ := hT' (T ∪ T') subset_union_right
  have h3 : 0 < min d d' / 2 := by positivity
  have h4 : min d d' / 2 < min d d' := half_lt_self (by positivity)
  rw [← h1 _ h3 (h4.trans_le (min_le_left _ _)), h2 _ h3 (h4.trans_le (min_le_right _ _))]

theorem Jumps.sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℤ} {e : ι → ℤ}
    (h : ∀ j ∈ s, Jumps (g j) (e j)) : Jumps (fun t ↦ ∑ j ∈ s, g j t) (∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun T _ ↦ ⟨1, one_pos, by simp⟩⟩
  | insert j s hj ih =>
    obtain ⟨T, hT⟩ := h j (mem_insert_self j s)
    obtain ⟨T', hT'⟩ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    refine ⟨T ∪ T', fun R hR ↦ ?_⟩
    obtain ⟨d, hd, h1⟩ := hT R (subset_union_left.trans hR)
    obtain ⟨d', hd', h2⟩ := hT' R (subset_union_right.trans hR)
    refine ⟨min d d', by positivity, fun δ h0 h3 ↦ ?_⟩
    rw [sum_insert hj, ← h1 δ h0 (h3.trans_le (min_le_left _ _)),
      ← h2 δ h0 (h3.trans_le (min_le_right _ _)), ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [sum_insert hj]
    ring

theorem gap (T : Finset ℝ) (p : ℝ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ x ∈ T, x < p → x + δ < p := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert y T _ ih =>
    obtain ⟨d, hd, h⟩ := ih
    by_cases hy : y < p
    · refine ⟨min d (p - y), lt_min hd (sub_pos.2 hy), fun δ h0 h1 x hx hxp ↦ ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · linarith [h1.trans_le (min_le_right _ _)]
      · exact h δ h0 (h1.trans_le (min_le_left _ _)) x hx hxp
    · refine ⟨d, hd, fun δ h0 h1 x hx hxp ↦ ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact absurd hxp hy
      · exact h δ h0 h1 x hx hxp

open Classical in
theorem jumps_point (p : ℝ) (e : ℤ) : Jumps (fun t ↦ if t = p then e else 0) e := by
  refine ⟨{p}, fun T hT ↦ ?_⟩
  obtain ⟨d, hd, h⟩ := gap T p
  refine ⟨d, hd, fun δ h0 h1 ↦ ?_⟩
  rw [sum_congr rfl (g := fun x ↦ if x = p then e else 0) fun x hx ↦ ?_]
  · rw [sum_ite_eq' T p, ite_eq_left (hT (mem_singleton_self p))]
  · have : x + δ ≠ p := fun h2 ↦ (h δ h0 h1 x hx (by linarith)).ne h2
    simp [this]

open Classical in
theorem jumps_Ioo {a b : ℝ} (hab : a < b) (e : ℤ) :
    Jumps (fun t ↦ if a < t ∧ t < b then -e else 0) e := by
  refine ⟨{a}, fun T hT ↦ ?_⟩
  obtain ⟨d, hd, h⟩ := gap T a
  obtain ⟨d', hd', h'⟩ := gap T b
  refine ⟨min d d', by positivity, fun δ h0 h1 ↦ ?_⟩
  rw [sum_congr rfl (g := fun x ↦ if x = a then e else 0) fun x hx ↦ ?_]
  · rw [sum_ite_eq' T a, ite_eq_left (hT (mem_singleton_self a))]
  · have k1 := h δ h0 (h1.trans_le (min_le_left _ _)) x hx
    have k2 := h' δ h0 (h1.trans_le (min_le_right _ _)) x hx
    dsimp only
    rcases lt_trichotomy x a with hx | rfl | hx
    · rw [ite_eq_right fun h ↦ hx.not_gt h.1, ite_eq_right fun h ↦ (k1 hx).not_gt h.1,
        ite_eq_right hx.ne, sub_self]
    · rw [ite_eq_right fun h ↦ h.1.false, ite_eq_left ⟨by linarith, k2 hab⟩, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hx.ne']
      by_cases hb : x < b
      · rw [ite_eq_left ⟨hx, hb⟩, ite_eq_left ⟨by linarith, k2 hb⟩, sub_self]
      · rw [ite_eq_right fun h ↦ hb h.2, ite_eq_right fun h ↦ hb (by linarith [h.2]), sub_self]

open Classical in
theorem jumps_Icc {a b : ℝ} (hab : a ≤ b) :
    Jumps (fun t ↦ if a ≤ t ∧ t ≤ b then 1 else 0) 1 := by
  refine ⟨{b}, fun T hT ↦ ?_⟩
  obtain ⟨d, hd, h⟩ := gap T a
  obtain ⟨d', hd', h'⟩ := gap T b
  refine ⟨min d d', by positivity, fun δ h0 h1 ↦ ?_⟩
  rw [sum_congr rfl (g := fun x ↦ if x = b then 1 else 0) fun x hx ↦ ?_]
  · rw [sum_ite_eq' T b, ite_eq_left (hT (mem_singleton_self b))]
  · have k1 := h δ h0 (h1.trans_le (min_le_left _ _)) x hx
    have k2 := h' δ h0 (h1.trans_le (min_le_right _ _)) x hx
    dsimp only
    rcases lt_trichotomy x b with hx | rfl | hx
    · rw [ite_eq_right hx.ne]
      by_cases ha : a ≤ x
      · rw [ite_eq_left ⟨ha, hx.le⟩, ite_eq_left ⟨by linarith, (k2 hx).le⟩, sub_self]
      · rw [ite_eq_right fun h ↦ ha h.1,
          ite_eq_right fun h ↦ (k1 (not_le.1 ha)).not_ge h.1, sub_self]
    · rw [ite_eq_left ⟨hab, le_rfl⟩,
        ite_eq_right fun h ↦ by linarith [h.2], ite_eq_left rfl, sub_zero]
    · rw [ite_eq_right fun h ↦ hx.not_ge h.2,
        ite_eq_right fun h ↦ by linarith [h.2], ite_eq_right hx.ne', sub_self]

/-! ### Open convex pieces and their sections by parallel planes -/

section Pieces

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A convex set `C`, not empty, open in the directions `W` and contained in a plane with these
directions. -/
structure Piece (C : Set V) (W : Submodule ℝ V) : Prop where
  nonempty : C.Nonempty
  convex : Convex ℝ C
  sub_mem : ∀ x ∈ C, ∀ y ∈ C, x - y ∈ W
  move : ∀ x ∈ C, ∀ w ∈ W, ∃ ε > 0, ∀ s : ℝ, |s| < ε → x + s • w ∈ C

theorem Piece.slice {C : Set V} {W : Submodule ℝ V} (hC : Piece C W) (h : V →ₗ[ℝ] ℝ) {t : ℝ}
    (ht : ∃ x ∈ C, h x = t) : Piece (C ∩ {x | h x = t}) (W ⊓ LinearMap.ker h) where
  nonempty := ht
  convex := hC.convex.inter (convex_hyperplane h.isLinear t)
  sub_mem x hx y hy := ⟨hC.sub_mem x hx.1 y hy.1, by
    have h1 : h x = t := hx.2
    have h2 : h y = t := hy.2
    simp [h1, h2]⟩
  move x hx w hw := by
    obtain ⟨ε, h0, hε⟩ := hC.move x hx.1 w hw.1
    refine ⟨ε, h0, fun s hs ↦ ⟨hε s hs, ?_⟩⟩
    have h1 : h x = t := hx.2
    have h2 : h w = 0 := hw.2
    simp [h1, h2]

/-- The values of a linear form on a piece where it is not constant are an open interval. -/
theorem Piece.image {C : Set V} {W : Submodule ℝ V} (hC : Piece C W) (h : V →ₗ[ℝ] ℝ)
    (hW : ∃ w ∈ W, h w ≠ 0) (hb : BddBelow (h '' C)) (hB : BddAbove (h '' C)) :
    ∃ a b : ℝ, a < b ∧ ∀ t, (∃ x ∈ C, h x = t) ↔ a < t ∧ t < b := by
  obtain ⟨w, hw, hw0⟩ := hW
  -- the value may be changed a little both ways
  have key : ∀ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, h y < h x ∧ h x < h z := by
    intro x hx
    obtain ⟨ε, h0, hε⟩ := hC.move x hx w hw
    have p1 := hε (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have p2 := hε (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    have e1 : h (x + (ε / 2) • w) = h x + ε / 2 * h w := by simp
    have e2 : h (x + (-(ε / 2)) • w) = h x - ε / 2 * h w := by simp [sub_eq_add_neg]
    rcases lt_or_gt_of_ne hw0 with hn | hp
    · have : ε / 2 * h w < 0 := mul_neg_of_pos_of_neg (by positivity) hn
      exact ⟨_, p1, _, p2, by linarith, by linarith⟩
    · have : 0 < ε / 2 * h w := by positivity
      exact ⟨_, p2, _, p1, by linarith, by linarith⟩
  have hI : (h '' C).OrdConnected := (hC.convex.linear_image h).ordConnected
  have low : ∀ x ∈ C, sInf (h '' C) < h x := fun x hx ↦ by
    obtain ⟨y, hy, -, -, h1, -⟩ := key x hx
    exact (csInf_le hb ⟨y, hy, rfl⟩).trans_lt h1
  have high : ∀ x ∈ C, h x < sSup (h '' C) := fun x hx ↦ by
    obtain ⟨-, -, z, hz, -, h1⟩ := key x hx
    exact h1.trans_le (le_csSup hB ⟨z, hz, rfl⟩)
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  refine ⟨sInf (h '' C), sSup (h '' C), (low x₀ hx₀).trans (high x₀ hx₀), fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨low x hx, high x hx⟩
  · rintro ⟨h1, h2⟩
    have hne : (h '' C).Nonempty := ⟨_, x₀, hx₀, rfl⟩
    obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt hne h1
    obtain ⟨v, hv, hv'⟩ := exists_lt_of_lt_csSup hne h2
    exact hI.out hu hv ⟨hu'.le, hv'.le⟩

theorem finrank_inf_ker [FiniteDimensional ℝ V] (W : Submodule ℝ V) (h : V →ₗ[ℝ] ℝ)
    (hW : ∃ w ∈ W, h w ≠ 0) :
    Module.finrank ℝ ↥(W ⊓ LinearMap.ker h) + 1 = Module.finrank ℝ W := by
  obtain ⟨w, hw, hw0⟩ := hW
  have h1 := LinearMap.finrank_range_add_finrank_ker (h.domRestrict W)
  have h2 : LinearMap.range (h.domRestrict W) = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h3 ↦ hw0 ?_)
    simpa using LinearMap.congr_fun h3 ⟨w, hw⟩
  have h3 : LinearMap.ker (h.domRestrict W) =
      Submodule.comap W.subtype (W ⊓ LinearMap.ker h) := by
    ext x; simp
  rw [h2, finrank_top, Module.finrank_self, h3,
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h1
  lia

end Pieces

section Compact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A compact convex set is cut into finitely many open convex pieces. The number of pieces of even
dimension exceeds by one the number of those of odd dimension. -/
theorem sum_pieces [FiniteDimensional ℝ V] {ι : Type*} (n : ℕ) :
    ∀ (U : Submodule ℝ V), Module.finrank ℝ U = n →
    ∀ K : Set V, IsCompact K → Convex ℝ K → K.Nonempty → (∀ x ∈ K, ∀ y ∈ K, x - y ∈ U) →
    ∀ (s : Finset ι) (C : ι → Set V) (W : ι → Submodule ℝ V), (∀ j ∈ s, Piece (C j) (W j)) →
    (∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ C i, x ∈ C j → i = j) → (∀ x, x ∈ K ↔ ∃ j ∈ s, x ∈ C j) →
    ∑ j ∈ s, (-1 : ℤ) ^ Module.finrank ℝ (W j) = 1 := by
  classical
  induction n with
  | zero =>
    intro U hU K _ _ ⟨x, hx⟩ hKU s C W hC hd hK
    have hU0 : U = ⊥ := Submodule.finrank_eq_zero.1 hU
    obtain ⟨j, hj, hxj⟩ := (hK x).1 hx
    have hs : s = {j} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi ↦ ?_⟩
      obtain ⟨y, hy⟩ := (hC i hi).nonempty
      have h1 := hKU y ((hK y).2 ⟨i, hi, hy⟩) x hx
      rw [hU0, Submodule.mem_bot, sub_eq_zero] at h1
      exact hd i hi j hj x (h1 ▸ hy) hxj
    have hW : W j = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_
      obtain ⟨ε, h0, hε⟩ := (hC j hj).move x hxj w hw
      have h1 := hKU _ ((hK _).2 ⟨j, hj, hε (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)⟩)
        x hx
      rw [hU0, Submodule.mem_bot, add_sub_cancel_left, smul_eq_zero] at h1
      exact h1.resolve_left (by positivity)
    rw [hs, sum_singleton, hW, finrank_bot, pow_zero]
  | succ n ih =>
    intro U hU K hKc hKv hKn hKU s C W hC hd hK
    -- a linear form that is not constant
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ U, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (by
      rintro rfl; simp at hU)
    obtain ⟨h, hhu⟩ : ∃ h : V →ₗ[ℝ] ℝ, h u ≠ 0 := by
      by_contra! h1
      exact hu0 ((Module.forall_dual_apply_eq_zero_iff ℝ u).1 h1)
    have hU' : Module.finrank ℝ ↥(U ⊓ LinearMap.ker h) = n := by
      have := finrank_inf_ker U h ⟨u, hu, hhu⟩
      lia
    have hcont : Continuous h := h.continuous_of_finiteDimensional
    obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hKn hcont.continuousOn
    obtain ⟨x₁, hx₁, hmax⟩ := hKc.exists_isMaxOn hKn hcont.continuousOn
    have hsub : ∀ j ∈ s, ∀ x ∈ C j, x ∈ K := fun j hj x hx ↦ (hK x).2 ⟨j, hj, hx⟩
    -- the pieces met by the plane `h = t`
    have hsec : ∀ t : ℝ, ∑ j ∈ s, (if ∃ x ∈ C j, h x = t then
        (-1 : ℤ) ^ Module.finrank ℝ ↥(W j ⊓ LinearMap.ker h) else 0) =
        if h x₀ ≤ t ∧ t ≤ h x₁ then 1 else 0 := by
      intro t
      rw [← sum_filter]
      split_ifs with ht
      · obtain ⟨y, hy, hyt⟩ : t ∈ h '' K :=
          (hKv.linear_image h).ordConnected.out ⟨x₀, hx₀, rfl⟩ ⟨x₁, hx₁, rfl⟩ ht
        refine ih (U ⊓ LinearMap.ker h) hU' (K ∩ {x | h x = t})
          (hKc.inter_right (isClosed_eq hcont continuous_const))
          (hKv.inter (convex_hyperplane h.isLinear t)) ⟨y, hy, hyt⟩ ?_ _
          (fun j ↦ C j ∩ {x | h x = t}) _ ?_ ?_ ?_
        · rintro a ⟨ha, ha'⟩ c ⟨hc, hc'⟩
          refine ⟨hKU a ha c hc, ?_⟩
          have h1 : h a = t := ha'
          have h2 : h c = t := hc'
          simp [h1, h2]
        · intro j hj
          exact (hC j (mem_filter.1 hj).1).slice h (mem_filter.1 hj).2
        · intro i hi j hj x hx hx'
          exact hd i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 x hx.1 hx'.1
        · intro x
          constructor
          · rintro ⟨hx, hx'⟩
            obtain ⟨j, hj, hxj⟩ := (hK x).1 hx
            exact ⟨j, mem_filter.2 ⟨hj, x, hxj, hx'⟩, hxj, hx'⟩
          · rintro ⟨j, hj, hxj, hx'⟩
            exact ⟨hsub j (mem_filter.1 hj).1 x hxj, hx'⟩
      · rw [filter_eq_empty_iff.2, sum_empty]
        rintro j hj ⟨x, hx, rfl⟩
        exact ht ⟨hmin (hsub j hj x hx), hmax (hsub j hj x hx)⟩
    -- the jumps of both sides
    have h1 : Jumps (fun t ↦ ∑ j ∈ s, (if ∃ x ∈ C j, h x = t then
        (-1 : ℤ) ^ Module.finrank ℝ ↥(W j ⊓ LinearMap.ker h) else 0))
        (∑ j ∈ s, (-1 : ℤ) ^ Module.finrank ℝ (W j)) := by
      refine Jumps.sum s fun j hj ↦ ?_
      by_cases hW : ∃ w ∈ W j, h w ≠ 0
      · obtain ⟨a, b, hab, hi⟩ := (hC j hj).image h hW
          ⟨h x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin (hsub j hj x hx)⟩
          ⟨h x₁, by rintro _ ⟨x, hx, rfl⟩; exact hmax (hsub j hj x hx)⟩
        simp only [hi]
        have e : (-1 : ℤ) ^ Module.finrank ℝ ↥(W j ⊓ LinearMap.ker h) =
            -(-1 : ℤ) ^ Module.finrank ℝ (W j) := by
          rw [← finrank_inf_ker (W j) h hW, pow_succ]; ring
        rw [e]
        exact jumps_Ioo hab _
      · push Not at hW
        obtain ⟨x, hx⟩ := (hC j hj).nonempty
        have e : W j ⊓ LinearMap.ker h = W j := inf_eq_left.2 fun w hw ↦ hW w hw
        have hi : ∀ t, (∃ y ∈ C j, h y = t) ↔ t = h x := by
          refine fun t ↦ ⟨?_, fun ht ↦ ⟨x, hx, ht.symm⟩⟩
          rintro ⟨y, hy, rfl⟩
          have := hW _ ((hC j hj).sub_mem y hy x hx)
          rwa [map_sub, sub_eq_zero] at this
        simp only [hi]
        rw [e]
        exact jumps_point _ _
    simp only [hsec] at h1
    exact h1.unique (jumps_Icc (hmin hx₁))

/-! ### Solids bounded by planes -/

/-- A face of `P` in the wide sense, of any dimension: a convex part of `P`, not empty, that
contains both ends of every segment of `P` of which it contains an inner point. -/
def IsFace (P F : Set V) : Prop := IsExtreme ℝ P F ∧ Convex ℝ F ∧ F.Nonempty

/-- The number of the faces of dimension `d`. -/
noncomputable def number (P : Set V) (d : ℕ) : ℕ :=
  {F | IsFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = d}.ncard

variable {I : Type*} [Fintype I]

/-- The set bounded by the planes `ℓᵢ(x) = bᵢ`. -/
def solid (l : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : Set V := {x | ∀ i, l i x ≤ b i}

variable (l : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)

open Classical in
/-- The planes on which a point lies. -/
noncomputable def planes (x : V) : Finset I := univ.filter fun i ↦ l i x = b i

/-- The directions common to some of the planes. -/
def directions (A : Finset I) : Submodule ℝ V := ⨅ i ∈ A, LinearMap.ker (l i)

/-- The points of the solid on the planes of `A` and on no other. -/
def cell (A : Finset I) : Set V := {x | x ∈ solid l b ∧ planes l b x = A}

/-- The points of the solid on the planes of `A`, and perhaps on others. -/
def closedCell (A : Finset I) : Set V := {x | x ∈ solid l b ∧ ∀ i ∈ A, l i x = b i}

variable {l b}

theorem mem_planes {x : V} {i : I} : i ∈ planes l b x ↔ l i x = b i := by simp [planes]

omit [Fintype I] in
theorem mem_directions {A : Finset I} {w : V} : w ∈ directions l A ↔ ∀ i ∈ A, l i w = 0 := by
  simp [directions]

theorem cell_subset {A : Finset I} : cell l b A ⊆ closedCell l b A := by
  rintro x ⟨hx, rfl⟩
  exact ⟨hx, fun i hi ↦ mem_planes.1 hi⟩

omit [Fintype I] in
theorem convex_solid : Convex ℝ (solid l b) := by
  intro x hx y hy p q hp hq hpq i
  have h1 := mul_le_mul_of_nonneg_left (hx i) hp
  have h2 := mul_le_mul_of_nonneg_left (hy i) hq
  have h3 : p * b i + q * b i = b i := by rw [← add_mul, hpq, one_mul]
  simp only [map_add, map_smul, smul_eq_mul]
  linarith

omit [Fintype I] in
theorem convex_closedCell (A : Finset I) : Convex ℝ (closedCell l b A) := by
  intro x hx y hy p q hp hq hpq
  refine ⟨convex_solid hx.1 hy.1 hp hq hpq, fun i hi ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, hx.2 i hi, hy.2 i hi]
  rw [← add_mul, hpq, one_mul]

omit [Fintype I] in
/-- The planes on which an inner point of a segment lies are those of both ends. -/
theorem mem_planes_openSegment {x y z : V} (hx : x ∈ solid l b) (hy : y ∈ solid l b)
    (hz : z ∈ openSegment ℝ x y) {i : I} (hi : l i z = b i) : l i x = b i ∧ l i y = b i := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
  simp only [map_add, map_smul, smul_eq_mul] at hi
  have h1 := hx i
  have h2 := hy i
  have h3 : p * (b i - l i x) + q * (b i - l i y) = 0 := by
    linear_combination b i * hpq - hi
  have h4 : 0 ≤ p * (b i - l i x) := mul_nonneg hp.le (sub_nonneg.2 h1)
  have h5 : 0 ≤ q * (b i - l i y) := mul_nonneg hq.le (sub_nonneg.2 h2)
  have h6 : b i - l i x = 0 :=
    (mul_eq_zero.1 (by linarith : p * (b i - l i x) = 0)).resolve_left hp.ne'
  have h7 : b i - l i y = 0 :=
    (mul_eq_zero.1 (by linarith : q * (b i - l i y) = 0)).resolve_left hq.ne'
  constructor <;> linarith

theorem move {A : Finset I} {x w : V} (hx : x ∈ cell l b A) (hw : w ∈ directions l A) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε → x + s • w ∈ cell l b A := by
  obtain ⟨hxs, rfl⟩ := hx
  have h1 : ∀ᶠ s : ℝ in nhds 0, ∀ i, l i x < b i → l i x + s * l i w < b i := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    by_cases hi : l i x < b i
    · have : Filter.Tendsto (fun s : ℝ ↦ l i x + s * l i w) (nhds 0) (nhds (l i x + 0 * l i w)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      rw [zero_mul, add_zero] at this
      exact (this.eventually_lt_const hi).mono fun s hs _ ↦ hs
    · exact Filter.Eventually.of_forall fun s h ↦ absurd h hi
  obtain ⟨ε, h0, hε⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε, h0, fun s hs ↦ ?_⟩
  have h2 := hε (y := s) (by simpa using hs)
  have h3 : ∀ i, l i (x + s • w) = l i x + s * l i w := fun i ↦ by simp
  have h4 : ∀ i, l i x = b i → l i w = 0 := fun i hi ↦ mem_directions.1 hw i (mem_planes.2 hi)
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [h3]
    rcases (hxs i).lt_or_eq with h | h
    · exact (h2 i h).le
    · rw [h4 i h, mul_zero, add_zero, h]
  · ext i
    rw [mem_planes, mem_planes, h3]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h4 i h, mul_zero, add_zero, h]⟩
    by_contra hne
    exact (h2 i ((hxs i).lt_of_ne hne)).ne h

theorem piece_cell {A : Finset I} (hA : (cell l b A).Nonempty) :
    Piece (cell l b A) (directions l A) where
  nonempty := hA
  convex := by
    refine convex_iff_openSegment_subset.2 fun x hx y hy z hz ↦ ?_
    have hzs : z ∈ solid l b := convex_iff_openSegment_subset.1 convex_solid hx.1 hy.1 hz
    refine ⟨hzs, ?_⟩
    ext i
    rw [mem_planes]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← hx.2, mem_planes]
      exact (mem_planes_openSegment hx.1 hy.1 hz h).1
    · obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
      exact (convex_closedCell A (cell_subset hx) (cell_subset hy) hp.le hq.le hpq).2 i h
  sub_mem x hx y hy := mem_directions.2 fun i hi ↦ by
    rw [map_sub, (cell_subset hx).2 i hi, (cell_subset hy).2 i hi, sub_self]
  move _ hx _ hw := move hx hw

theorem vectorSpan_closedCell {A : Finset I} (hA : (cell l b A).Nonempty) :
    vectorSpan ℝ (closedCell l b A) = directions l A := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun w hw ↦ ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mem_directions.2 fun i hi ↦ by
      change l i (x - y) = 0
      rw [map_sub, hx.2 i hi, hy.2 i hi, sub_self]
  · obtain ⟨x, hx⟩ := hA
    obtain ⟨ε, h0, hε⟩ := move hx hw
    have h1 := hε (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 := vsub_mem_vectorSpan ℝ (cell_subset h1) (cell_subset hx)
    rw [vsub_eq_sub, add_sub_cancel_left] at h2
    exact (Submodule.smul_mem_iff _ (by positivity)).1 h2

theorem isFace_closedCell {A : Finset I} (hA : (cell l b A).Nonempty) :
    IsFace (solid l b) (closedCell l b A) := by
  refine ⟨⟨fun x hx ↦ hx.1, fun x hx y hy z hz h ↦ ⟨hx, fun i hi ↦ ?_⟩⟩, convex_closedCell A,
    hA.mono cell_subset⟩
  exact (mem_planes_openSegment hx hy h (hz.2 i hi)).1

/-- Every face is the part of the solid on some of the planes. -/
theorem exists_closedCell {F : Set V} (hF : IsFace (solid l b) F) :
    ∃ A : Finset I, (cell l b A).Nonempty ∧ closedCell l b A = F := by
  classical
  obtain ⟨hE, hc, hn⟩ := hF
  -- a point of the face on as few planes as possible
  obtain ⟨x, hx, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ F) (fun x ↦ #(planes l b x)) hn
  have hxs := hE.subset hx
  refine ⟨planes l b x, ⟨x, hxs, rfl⟩, Set.Subset.antisymm ?_ fun y hy ↦ ?_⟩
  · rintro y ⟨hys, hy⟩
    -- the segment from `y` to `x` can be prolonged
    have hw : x - y ∈ directions l (planes l b x) := mem_directions.2 fun i hi ↦ by
      rw [map_sub, hy i hi, mem_planes.1 hi, sub_self]
    obtain ⟨ε, h0, hε⟩ := move (⟨hxs, rfl⟩ : x ∈ cell l b (planes l b x)) hw
    have h1 := hε (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    refine hE.left_mem_of_mem_openSegment hys h1.1 hx ?_
    have h2 : (0 : ℝ) < 1 + ε / 2 := by positivity
    refine ⟨ε / 2 / (1 + ε / 2), 1 / (1 + ε / 2), by positivity, by positivity, by
      field_simp; ring, ?_⟩
    have h3 : x + (ε / 2) • (x - y) = (1 + ε / 2) • x - (ε / 2) • y := by module
    rw [h3, smul_sub, smul_smul, smul_smul, one_div, inv_mul_cancel₀ h2.ne', one_smul,
      div_eq_inv_mul]
    abel
  · refine ⟨hE.subset hy, fun i hi ↦ ?_⟩
    -- the middle of `x` and `y` lies on the planes common to both
    set z : V := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y with hz
    have hzo : z ∈ openSegment ℝ x y := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hzF : z ∈ F := hc hx hy (by norm_num) (by norm_num) (by norm_num)
    have hsub : planes l b z ⊆ planes l b x := fun k hk ↦
      mem_planes.2 (mem_planes_openSegment hxs (hE.subset hy) hzo (mem_planes.1 hk)).1
    have heq : planes l b z = planes l b x :=
      eq_of_subset_of_card_le hsub (hmin hzF (card_le_card hsub))
    rw [← heq] at hi
    exact (mem_planes_openSegment hxs (hE.subset hy) hzo (mem_planes.1 hi)).2

theorem closedCell_injOn {A B : Finset I} (hA : (cell l b A).Nonempty) (hB : (cell l b B).Nonempty)
    (h : closedCell l b A = closedCell l b B) : A = B := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  refine Subset.antisymm (fun i hi ↦ ?_) fun i hi ↦ ?_
  · rw [← hy.2, mem_planes]
    exact (h ▸ cell_subset hy : y ∈ closedCell l b A).2 i hi
  · rw [← hx.2, mem_planes]
    exact (h ▸ cell_subset hx : x ∈ closedCell l b B).2 i hi

open Classical in
/-- The sets of planes that have a cell of their own. -/
noncomputable def cells (l : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : Finset (Finset I) :=
  univ.filter fun A ↦ (cell l b A).Nonempty

theorem mem_cells {A : Finset I} : A ∈ cells l b ↔ (cell l b A).Nonempty := by simp [cells]

theorem number_eq (d : ℕ) : number (solid l b) d =
    #{A ∈ cells l b | Module.finrank ℝ (directions l A) = d} := by
  classical
  rw [number, ← Set.ncard_coe_finset, eq_comm]
  refine Set.ncard_congr (fun A _ ↦ closedCell l b A) ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hA)
    exact ⟨isFace_closedCell (mem_cells.1 h1), by rwa [vectorSpan_closedCell (mem_cells.1 h1)]⟩
  · intro A B hA hB h
    exact closedCell_injOn (mem_cells.1 (mem_filter.1 (mem_coe.1 hA)).1)
      (mem_cells.1 (mem_filter.1 (mem_coe.1 hB)).1) h
  · rintro F ⟨hF, hd⟩
    obtain ⟨A, hA, rfl⟩ := exists_closedCell hF
    exact ⟨A, mem_coe.2 (mem_filter.2 ⟨mem_cells.2 hA, by rwa [← vectorSpan_closedCell hA]⟩), rfl⟩

omit [Fintype I] in
theorem isCompact_solid [FiniteDimensional ℝ V] (hb : Bornology.IsBounded (solid l b)) :
    IsCompact (solid l b) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ hb
  rw [solid, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le (l i).continuous_of_finiteDimensional continuous_const

/-- **The formula in every dimension** (Schläfli, Poincaré): the numbers of the faces of dimension
`0`, `1`, `2`, …, taken with alternate signs, have the sum `1`. The solid is counted itself. -/
theorem alternating_sum [FiniteDimensional ℝ V] (hb : Bornology.IsBounded (solid l b))
    (hn : (solid l b).Nonempty) :
    ∑ d ∈ range (Module.finrank ℝ V + 1), (-1 : ℤ) ^ d * number (solid l b) d = 1 := by
  classical
  have h := sum_pieces _ (⊤ : Submodule ℝ V) rfl (solid l b) (isCompact_solid hb) convex_solid hn
    (fun _ _ _ _ ↦ Submodule.mem_top) (cells l b) (cell l b) (directions l)
    (fun A hA ↦ piece_cell (mem_cells.1 hA)) (fun A _ B _ x hx hx' ↦ hx.2.symm.trans hx'.2)
    fun x ↦ ⟨fun hx ↦ ⟨planes l b x, mem_cells.2 ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx⟩ ↦ hx.1⟩
  refine Eq.trans ?_ h
  rw [← sum_fiberwise_of_maps_to (s := cells l b) (t := range (Module.finrank ℝ V + 1))
    (g := fun A ↦ Module.finrank ℝ (directions l A))
    fun A _ ↦ mem_range.2 (Nat.lt_succ_of_le (Submodule.finrank_le _))]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [number_eq, sum_congr rfl (g := fun _ ↦ (-1 : ℤ) ^ d) fun A hA ↦
    congrArg ((-1 : ℤ) ^ ·) (mem_filter.1 hA).2,
    sum_const, nsmul_eq_mul, mul_comm]

/-- The faces of dimension `0` are the vertices. -/
theorem number_zero [FiniteDimensional ℝ V] (P : Set V) :
    number P 0 = (P.extremePoints ℝ).ncard := by
  rw [number, ← Set.ncard_image_of_injective (P.extremePoints ℝ) Set.singleton_injective]
  congr 1
  ext F
  constructor
  · rintro ⟨⟨hE, -, x, hx⟩, hd⟩
    have h0 : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.1 hd
    have hF : F = {x} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦ ?_⟩
      have := vsub_mem_vectorSpan ℝ hy hx
      rwa [h0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at this
    exact ⟨x, isExtreme_singleton.1 (hF ▸ hE), hF.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨isExtreme_singleton.2 hx, convex_singleton x, Set.singleton_nonempty x⟩, by simp⟩

/-- The solid itself is the one face of the full dimension. -/
theorem number_top [FiniteDimensional ℝ V] (hi : (interior (solid l b)).Nonempty) :
    number (solid l b) (Module.finrank ℝ V) = 1 := by
  rw [number, Set.ncard_eq_one]
  refine ⟨solid l b, Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨IsExtreme.refl ℝ _, convex_solid,
    hi.mono interior_subset⟩, ?_⟩, ?_⟩⟩
  · rw [← direction_affineSpan, (convex_solid.interior_nonempty_iff_affineSpan_eq_top).1 hi,
      AffineSubspace.direction_top, finrank_top]
  · rintro F ⟨hF, hd⟩
    obtain ⟨A, hA, rfl⟩ := exists_closedCell hF
    rw [vectorSpan_closedCell hA] at hd
    have h1 : directions l A = ⊤ := Submodule.eq_top_of_finrank_eq hd
    obtain ⟨x, hx⟩ := hA
    refine Set.Subset.antisymm (fun y hy ↦ hy.1) fun y hy ↦ ⟨hy, fun i hiA ↦ ?_⟩
    have h2 := mem_directions.1 (h1 ▸ Submodule.mem_top : y - x ∈ directions l A) i hiA
    rwa [map_sub, (cell_subset hx).2 i hiA, sub_eq_zero] at h2

end Compact

/-- **Proposition IV** (E230, § 33), for convex solids: the number of the vertices and that of the
faces together exceed the number of the edges by two. The solid is the part of the space on one side
of each of finitely many planes; it is bounded and has inner points. The vertices are its extreme
points, the edges its faces of dimension `1`. -/
@[euler "E230, 119"]
theorem proposition_4 {I : Type*} [Fintype I] {l : I → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {b : I → ℝ} (hb : Bornology.IsBounded (solid l b)) (hi : (interior (solid l b)).Nonempty) :
    ((solid l b).extremePoints ℝ).ncard + number (solid l b) 2 = number (solid l b) 1 + 2 := by
  have h := alternating_sum hb (hi.mono interior_subset)
  have h3 := number_top hi
  rw [finrank_euclideanSpace_fin] at h h3
  simp only [sum_range_succ, sum_range_zero, number_zero, h3] at h
  norm_num at h
  lia

/-- The conditions are those of true solids: the cube fulfils them, with its six planes
`± xᵢ = 1`. -/
@[euler "E230, 119"]
theorem cube : ∃ l : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ,
    (∀ x, x ∈ solid l (fun _ ↦ 1) ↔ ∀ i, |x i| ≤ 1) ∧
      Bornology.IsBounded (solid l fun _ ↦ 1) ∧ (interior (solid l fun _ ↦ 1)).Nonempty := by
  let l : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := fun k ↦
    (if k.2 then (1 : ℝ) else -1) • (EuclideanSpace.proj k.1 : _ →L[ℝ] ℝ).toLinearMap
  have h : ∀ x, x ∈ solid l (fun _ ↦ 1) ↔ ∀ i, |x i| ≤ 1 := by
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
