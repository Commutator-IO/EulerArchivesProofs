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
# Euler, E604: reciprocal trajectories, and three solutions that are the same (§§ 21–35)

Leonhard Euler, « De traiectoriis reciprocis tam rectangulis quam obliquangulis », Acta Academiae
Scientiarum Imperialis Petropolitanae 1782: II (1786), pp. 3–33.

**What the pages state.** A curve is a reciprocal trajectory when its slope `p = dy/dx` passes into
`1/p` as `x` passes into `-x`. Euler looks for the algebraic ones, and gives three general
solutions, each with an arbitrary odd function of a variable `q`:

* § 23, `p = (1 + q)/(1 - q)`; « no one can doubt that all algebraic curves are contained in it »;
* § 29, `p = √((1 + q)/(1 - q))`, with the example `V = q` (§ 30), which « could in no way have been
  deduced from the preceding solution »; so the first does not contain all solutions, and neither
  does the second, because it does not contain the first (§ 31);
* § 35, `p = ((1 + q)/(1 - q))^λ`, called more general.

**What this file proves.** § 23 is right, and §§ 30–31 are wrong. A solution is a pair of functions
`x`, `y` of `q` with `x` odd and `dy = p dx` (`IsSolution`).

* `first_iff`: the formulas of § 23 give all the solutions for `p = (1 + q)/(1 - q)` and no others;
* `first_algebraic`: if `x` and `y` are algebraic functions, `V` can be taken algebraic;
* `third_iff`: likewise for § 35 and every single `λ ≠ 0`; § 29 is the case `λ = 1/2`
  (`second_iff`);
* `change`: a change of the variable `q` turns the solutions for `λ` into those for any `μ ≠ 0`, and
  so `second_mem_first`, `first_mem_second`: each of the first two solutions contains the other;
* `example_mem_first`: the example of § 30 is the case `V = u/(1 + uu)` of § 23, with
  `q = 2u/(1 + uu)`, but for a constant in `y`. Here `V`, `x` and `y` are rational in `u`: Euler
  compares the two solutions as if `q` were the same variable in both.

**Conventions.** § 23 prints `2dV/dq` in `y` for `2(1 + q)dV/dq`; the example of § 24 has the right
form, used here. Functions are taken on an open set `U` symmetric about `0`, without `1` and `-1` for
§ 23, and inside `(-1, 1)` for the others, where the powers are real. That `x` is odd in `q`, and not
only in some other variable, is Euler's own condition (§§ 21, 27, 32).

**Limits.** That the change of variable keeps functions algebraic when `λ/μ` is rational is not
proved, except in the example, where everything is explicit. The correction is in Euler's earlier
memoir E173 (Opuscula 3, 1751): the curves for a fractional exponent are hard to get from the first
form, « although they are in fact contained in it » (§ 7, p. 58), and its second general rule (§ 19,
pp. 66–67) is the solution of § 35, doubled. He gives no proof there.
-/

open Set Filter Topology Polynomial
namespace Euler.E604

/-! ### Solutions -/

/-- `x` is odd and `dy = p dx` on `U`. -/
def IsSolution (p : ℝ → ℝ) (U : Set ℝ) (x y : ℝ → ℝ) : Prop :=
  (∀ q ∈ U, x (-q) = -x q) ∧
    ∀ q ∈ U, ∃ s, HasDerivAt x s q ∧ HasDerivAt y (p q * s) q

/-- An odd function with three derivatives, the first two being named. -/
def IsOdd3 (U : Set ℝ) (V V₁ V₂ : ℝ → ℝ) : Prop :=
  (∀ q ∈ U, V (-q) = -V q) ∧ (∀ q ∈ U, HasDerivAt V (V₁ q) q) ∧
    (∀ q ∈ U, HasDerivAt V₁ (V₂ q) q) ∧ ∀ q ∈ U, DifferentiableAt ℝ V₂ q

section
variable {U : Set ℝ} (hU : IsOpen U) (hs : ∀ q ∈ U, -q ∈ U)

include hU hs in
/-- The derivative of an odd function is even, and that of an even function is odd. -/
theorem deriv_neg_eq {f f' : ℝ → ℝ} {c : ℝ} (hc : ∀ q ∈ U, f (-q) = c * f q)
    (h : ∀ q ∈ U, HasDerivAt f (f' q) q) {q : ℝ} (hq : q ∈ U) : f' (-q) = -c * f' q := by
  have h1 : HasDerivAt (fun t ↦ f (-t)) (f' (-q) * -1) q :=
    HasDerivAt.comp q (h _ (hs q hq)) (hasDerivAt_neg q)
  have h2 : HasDerivAt (fun t ↦ f (-t)) (c * f' q) q :=
    ((h q hq).const_mul c).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hq] with t ht using hc t ht)
  linarith [h1.unique h2]

include hU hs in
theorem IsOdd3.neg₁ {V V₁ V₂ : ℝ → ℝ} (h : IsOdd3 U V V₁ V₂) {q : ℝ} (hq : q ∈ U) :
    V₁ (-q) = V₁ q := by
  have := deriv_neg_eq hU hs (c := -1) (fun q hq ↦ by linarith [h.1 q hq]) h.2.1 hq
  linarith

include hU hs in
theorem IsOdd3.neg₂ {V V₁ V₂ : ℝ → ℝ} (h : IsOdd3 U V V₁ V₂) {q : ℝ} (hq : q ∈ U) :
    V₂ (-q) = -V₂ q := by
  have := deriv_neg_eq hU hs (c := 1) (fun q hq ↦ by linarith [h.neg₁ hU hs hq]) h.2.2.1 hq
  linarith

end

/-! ### The first solution (§ 23) -/

/-- The slope `(1 + q)/(1 - q)` of § 21. -/
noncomputable def slope (q : ℝ) : ℝ := (1 + q) / (1 - q)

/-- The abscissa of § 23, from `V` and its first two derivatives. -/
@[euler "E604, 17"]
def firstX (V V₁ V₂ : ℝ → ℝ) (q : ℝ) : ℝ := V₂ q * (1 - q * q) + 2 * q * V₁ q - 2 * V q

/-- The ordinate of § 23. -/
@[euler "E604, 17"]
def firstY (V V₁ V₂ : ℝ → ℝ) (q : ℝ) : ℝ :=
  V₂ q * (1 + q) ^ 2 - 2 * (1 + q) * V₁ q + 2 * V q

/-- The odd function `S` of § 22, found back from the coordinates. -/
noncomputable def getS (x y : ℝ → ℝ) (q : ℝ) : ℝ := (x q + y q - x (-q) - y (-q)) / 4

/-- The even function `T` of § 22. -/
noncomputable def getT (x y : ℝ → ℝ) (q : ℝ) : ℝ :=
  q * getS x y q - (x q + y q + x (-q) + y (-q)) / 4

/-- The odd function `V` of § 22, found back from the coordinates. -/
noncomputable def getV (x y : ℝ → ℝ) (q : ℝ) : ℝ :=
  (getS x y q * (1 - q * q) + 2 * q * getT x y q - x q) / 2

/-- Every solution comes from the formulas of § 23, with the explicit `V` of `getV`. -/
@[euler "E604, 16-17"]
theorem first_getV {U : Set ℝ} (hU : IsOpen U) (hs : ∀ q ∈ U, -q ∈ U) (h1 : (1 : ℝ) ∉ U)
    {x y : ℝ → ℝ} (h : IsSolution slope U x y) :
    IsOdd3 U (getV x y) (getT x y) (getS x y) ∧
      (∀ q ∈ U, x q = firstX (getV x y) (getT x y) (getS x y) q) ∧
      ∀ q ∈ U, y q = firstY (getV x y) (getT x y) (getS x y) q := by
  have hne : ∀ q ∈ U, 1 - q ≠ 0 := fun q hq h ↦ h1 (by rwa [show (1 : ℝ) = q by linarith])
  have hne' : ∀ q ∈ U, 1 + q ≠ 0 := fun q hq h ↦ hne _ (hs q hq) (by linarith)
  obtain ⟨hx, hd⟩ := h
  choose! x' hx' hy' using hd
  have he : ∀ q ∈ U, x' (-q) = x' q := fun q hq ↦ by
    have := deriv_neg_eq hU hs (c := -1) (fun q hq ↦ by linarith [hx q hq]) hx' hq
    linarith
  have hS : ∀ q ∈ U, HasDerivAt (getS x y) (x' q / (1 - q * q)) q := by
    intro q hq
    have a := hne q hq
    have b := hne' q hq
    have c : 1 - q * q ≠ 0 := by
      rw [show 1 - q * q = (1 - q) * (1 + q) by ring]; exact mul_ne_zero a b
    have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
    have hxn := HasDerivAt.comp q (hx' _ (hs q hq)) (hasDerivAt_neg q)
    have hyn := HasDerivAt.comp q (hy' _ (hs q hq)) (hasDerivAt_neg q)
    refine ((((hx' q hq).add (hy' q hq)).sub hxn).sub hyn).div_const 4 |>.congr_deriv ?_
    rw [he q hq, slope, slope, sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp
    ring
  have hT : ∀ q ∈ U, HasDerivAt (getT x y) (getS x y q) q := by
    intro q hq
    have a := hne q hq
    have b := hne' q hq
    have c : 1 - q * q ≠ 0 := by
      rw [show 1 - q * q = (1 - q) * (1 + q) by ring]; exact mul_ne_zero a b
    have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
    have hxn := HasDerivAt.comp q (hx' _ (hs q hq)) (hasDerivAt_neg q)
    have hyn := HasDerivAt.comp q (hy' _ (hs q hq)) (hasDerivAt_neg q)
    refine ((hasDerivAt_id q).mul (hS q hq)).sub
      (((((hx' q hq).add (hy' q hq)).add hxn).add hyn).div_const 4) |>.congr_deriv ?_
    rw [he q hq, slope, slope, sub_neg_eq_add, ← sub_eq_add_neg]
    simp only [id]
    generalize getS x y q = s
    field_simp
    ring
  refine ⟨⟨fun q hq ↦ ?_, fun q hq ↦ ?_, hT,
    fun q hq ↦ (hS q hq).differentiableAt⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have := hx q hq
    simp only [getV, getT, getS, neg_neg]
    linear_combination -(1 / 2) * this
  · have a := hne q hq
    have b := hne' q hq
    have c : 1 - q * q ≠ 0 := by
      rw [show 1 - q * q = (1 - q) * (1 + q) by ring]; exact mul_ne_zero a b
    have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
    have e : HasDerivAt (fun t : ℝ ↦ 1 - t * t) (-(2 * q)) q :=
      (((hasDerivAt_id q).mul (hasDerivAt_id q)).const_sub 1).congr_deriv (by simp; ring)
    have f : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 q := by
      simpa using (hasDerivAt_id q).const_mul 2
    refine ((((hS q hq).mul e).add (f.mul (hT q hq))).sub (hx' q hq)).div_const 2
      |>.congr_deriv ?_
    generalize getS x y q = s
    generalize getT x y q = t
    field_simp
    ring
  · simp only [firstX, getV]; ring
  · have := hx q hq
    simp only [firstY, getV, getT, getS]
    linear_combination 0 * this

/-- **§ 23.** The formulas give all the solutions, and only solutions. -/
@[euler "E604, 17"]
theorem first_iff {U : Set ℝ} (hU : IsOpen U) (hs : ∀ q ∈ U, -q ∈ U) (h1 : (1 : ℝ) ∉ U)
    {x y : ℝ → ℝ} :
    IsSolution slope U x y ↔ ∃ V V₁ V₂, IsOdd3 U V V₁ V₂ ∧
      (∀ q ∈ U, x q = firstX V V₁ V₂ q) ∧ ∀ q ∈ U, y q = firstY V V₁ V₂ q := by
  have hne : ∀ q ∈ U, 1 - q ≠ 0 := fun q hq h ↦ h1 (by rwa [show (1 : ℝ) = q by linarith])
  constructor
  · exact fun h ↦ ⟨_, _, _, first_getV hU hs h1 h⟩
  · rintro ⟨V, V₁, V₂, hV, hx, hy⟩
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [hx _ (hs q hq), hx q hq, firstX, firstX, hV.1 q hq, hV.neg₁ hU hs hq, hV.neg₂ hU hs hq]
      ring
    · obtain ⟨V₃, h3⟩ : ∃ d, HasDerivAt V₂ d q := ⟨_, (hV.2.2.2 q hq).hasDerivAt⟩
      have h1 := hV.2.1 q hq
      have h2 := hV.2.2.1 q hq
      have i := hasDerivAt_id q
      refine ⟨V₃ * (1 - q * q), ?_, ?_⟩
      · refine HasDerivAt.congr_of_eventuallyEq (f := firstX V V₁ V₂) ?_
          (by filter_upwards [hU.mem_nhds hq] with t ht using hx t ht)
        refine (((h3.mul ((i.mul i).const_sub 1)).add ((i.const_mul 2).mul h2)).sub
          (h1.const_mul 2)).congr_deriv ?_
        simp only [id, Pi.mul_apply]; ring
      · refine HasDerivAt.congr_of_eventuallyEq (f := firstY V V₁ V₂) ?_
          (by filter_upwards [hU.mem_nhds hq] with t ht using hy t ht)
        refine (((h3.mul ((i.const_add 1).pow 2)).sub (((i.const_add 1).const_mul 2).mul h2)).add
          (h1.const_mul 2)).congr_deriv ?_
        have := hne q hq
        simp only [id, slope, Pi.pow_apply]
        field_simp
        ring

/-! ### Algebraic functions -/

/-- `f` is an algebraic function of `q` on `U`: a polynomial in `q` and `f q`, not the zero
polynomial, vanishes for all `q` in `U`. -/
def IsAlgFun (U : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ q ∈ U, (P.map (evalRingHom q)).eval (f q) = 0

/-- Polynomials as functions on `U`. -/
noncomputable def evalHom (U : Set ℝ) : ℝ[X] →+* (U → ℝ) :=
  RingHom.pi fun u ↦ evalRingHom u.1

theorem isAlgFun_iff {U : Set ℝ} {f : ℝ → ℝ} :
    letI := (evalHom U).toAlgebra
    IsAlgFun U f ↔ IsAlgebraic ℝ[X] (U.domRestrict f) := by
  let _ := (evalHom U).toAlgebra
  have key (P : ℝ[X][X]) (u : U) :
      aeval (U.domRestrict f) P u = (P.map (evalRingHom u.1)).eval (f u) := by
    rw [aeval_def, eval_map]
    exact hom_eval₂ P (algebraMap ℝ[X] (U → ℝ)) (Pi.evalRingHom (fun _ : U ↦ ℝ) u) _
  constructor
  · rintro ⟨P, h0, h⟩
    exact ⟨P, h0, funext fun u ↦ by rw [key]; exact h u u.2⟩
  · rintro ⟨P, h0, h⟩
    exact ⟨P, h0, fun q hq ↦ by rw [← key P ⟨q, hq⟩, h]; rfl⟩

theorem IsAlgFun.add {U : Set ℝ} {f g : ℝ → ℝ} (hf : IsAlgFun U f) (hg : IsAlgFun U g) :
    IsAlgFun U fun q ↦ f q + g q := by
  let _ := (evalHom U).toAlgebra
  exact isAlgFun_iff.2 ((isAlgFun_iff.1 hf).add (isAlgFun_iff.1 hg))

theorem IsAlgFun.mul {U : Set ℝ} {f g : ℝ → ℝ} (hf : IsAlgFun U f) (hg : IsAlgFun U g) :
    IsAlgFun U fun q ↦ f q * g q := by
  let _ := (evalHom U).toAlgebra
  exact isAlgFun_iff.2 ((isAlgFun_iff.1 hf).mul (isAlgFun_iff.1 hg))

/-- A polynomial is an algebraic function. -/
theorem isAlgFun_poly (U : Set ℝ) (p : ℝ[X]) : IsAlgFun U fun q ↦ p.eval q :=
  ⟨X - C p, X_sub_C_ne_zero p, fun q _ ↦ by simp⟩

theorem IsAlgFun.comp_neg {U : Set ℝ} (hs : ∀ q ∈ U, -q ∈ U) {f : ℝ → ℝ} (hf : IsAlgFun U f) :
    IsAlgFun U fun q ↦ f (-q) := by
  obtain ⟨P, h0, h⟩ := hf
  have hinv (p : ℝ[X]) : (p.comp (-X)).comp (-X) = p := by
    rw [comp_assoc]; simp
  have hinj : Function.Injective (compRingHom (-X : ℝ[X])) := fun a b hab ↦ by
    rw [← hinv a, ← hinv b]
    exact congrArg (fun p : ℝ[X] ↦ p.comp (-X)) hab
  refine ⟨P.map (compRingHom (-X)), (Polynomial.map_ne_zero_iff hinj).2 h0, fun q hq ↦ ?_⟩
  rw [Polynomial.map_map, ← h (-q) (hs q hq)]
  congr 2
  ext <;> simp

/-- If `x` and `y` are algebraic functions of `q`, so is `getV x y`. -/
theorem getV_algebraic {U : Set ℝ} (hs : ∀ q ∈ U, -q ∈ U) {x y : ℝ → ℝ} (hx : IsAlgFun U x)
    (hy : IsAlgFun U y) : IsAlgFun U (getV x y) := by
  have hc (p : ℝ[X]) := isAlgFun_poly U p
  have hx' := hx.comp_neg hs
  have hy' := hy.comp_neg hs
  have hS : IsAlgFun U (getS x y) := by
    convert ((hx.add hy).add ((hc (C (-1))).mul (hx'.add hy'))).mul (hc (C (1 / 4))) using 2
    simp [getS]; ring
  have hT : IsAlgFun U (getT x y) := by
    convert ((hc X).mul hS).add (((hx.add hy).add (hx'.add hy')).mul (hc (C (-1 / 4)))) using 2
    simp [getT]; ring
  convert (((hS.mul (hc (1 - X * X))).add ((hc (C 2 * X)).mul hT)).add
    ((hc (C (-1))).mul hx)).mul (hc (C (1 / 2))) using 2
  simp [getV]; ring

/-- **§ 23, on algebraic curves.** Every solution with `x` and `y` algebraic functions of `q` comes
from the formulas of § 23 with an algebraic odd function `V`, against § 31. -/
@[euler "E604, 17", euler "E604, 21"]
theorem first_algebraic {U : Set ℝ} (hU : IsOpen U) (hs : ∀ q ∈ U, -q ∈ U) (h1 : (1 : ℝ) ∉ U)
    {x y : ℝ → ℝ} (h : IsSolution slope U x y) (hx : IsAlgFun U x) (hy : IsAlgFun U y) :
    ∃ V V₁ V₂, IsAlgFun U V ∧ IsOdd3 U V V₁ V₂ ∧
      (∀ q ∈ U, x q = firstX V V₁ V₂ q) ∧ ∀ q ∈ U, y q = firstY V V₁ V₂ q :=
  ⟨_, _, _, getV_algebraic hs hx hy, first_getV hU hs h1 h⟩

/-! ### The third solution (§ 35), and the second (§ 29) -/

/-- The slope `((1 + q)/(1 - q))^λ` of § 32. -/
noncomputable def slopePow (l q : ℝ) : ℝ := slope q ^ l

theorem slope_pos {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) : 0 < slope q :=
  div_pos (by linarith [hq.1]) (by linarith [hq.2])

theorem slopePow_pos (l : ℝ) {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) : 0 < slopePow l q :=
  Real.rpow_pos_of_pos (slope_pos hq) l

theorem hasDerivAt_slope {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt slope (2 / (1 - q) ^ 2) q := by
  have h : 1 - q ≠ 0 := by linarith [hq.2]
  refine (((hasDerivAt_id q).const_add 1).div ((hasDerivAt_id q).const_sub 1) h).congr_deriv ?_
  simp only [id]; congr 1; ring

theorem hasDerivAt_slopePow (l : ℝ) {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (slopePow l) (2 * l / (1 - q * q) * slopePow l q) q := by
  have h1 : 1 - q ≠ 0 := by linarith [hq.2]
  have h2 : 1 + q ≠ 0 := by linarith [hq.1]
  have h3 : 1 - q * q ≠ 0 := by
    rw [show 1 - q * q = (1 - q) * (1 + q) by ring]; exact mul_ne_zero h1 h2
  have h4 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
  refine ((hasDerivAt_slope hq).rpow_const (Or.inl (slope_pos hq).ne')).congr_deriv ?_
  rw [Real.rpow_sub_one (slope_pos hq).ne', slopePow]
  generalize slope q ^ l = s
  rw [slope]
  field_simp
  ring

/-- The abscissa of § 35, from `S` and its first two derivatives. -/
@[euler "E604, 23"]
noncomputable def thirdX (l : ℝ) (S S₁ S₂ : ℝ → ℝ) (q : ℝ) : ℝ :=
  -(S₂ q * (1 - q * q) ^ 2 / (4 * l)) + q * S₁ q * (1 - q * q) / (2 * l) + l * S q

/-- The ordinate of § 35. -/
@[euler "E604, 24"]
noncomputable def thirdY (l : ℝ) (S₁ S₂ : ℝ → ℝ) (q : ℝ) : ℝ :=
  -(slopePow l q * ((1 - q * q) ^ 2 / (4 * l) * S₂ q - S₁ q * (q + l) * (1 - q * q) / (2 * l)))

/-- The function `T` of § 33, found back from the coordinates. -/
noncomputable def tt (l : ℝ) (x y : ℝ → ℝ) (q : ℝ) : ℝ := (x q - y q / slopePow l q) / l

/-- **§ 35, for one fixed `λ ≠ 0`.** The formulas give all the solutions, and only solutions. -/
@[euler "E604, 23-24"]
theorem third_iff {l : ℝ} (hl : l ≠ 0) {U : Set ℝ} (hU : IsOpen U) (hs : ∀ q ∈ U, -q ∈ U)
    (hI : U ⊆ Ioo (-1) 1) {x y : ℝ → ℝ} :
    IsSolution (slopePow l) U x y ↔ ∃ S S₁ S₂, IsOdd3 U S S₁ S₂ ∧
      (∀ q ∈ U, x q = thirdX l S S₁ S₂ q) ∧ ∀ q ∈ U, y q = thirdY l S₁ S₂ q := by
  have hne : ∀ q ∈ U, 1 - q * q ≠ 0 := fun q hq ↦ by
    have := hI hq
    nlinarith [this.1, this.2]
  constructor
  · rintro ⟨hx, hd⟩
    choose! x' hx' hy' using hd
    -- `T`, its odd part `S`, and its even part `R`
    set T := tt l x y with hTdef
    have hT : ∀ q ∈ U, HasDerivAt T (2 * (x q - l * T q) / (1 - q * q)) q := by
      intro q hq
      have hp := (slopePow_pos l (hI hq)).ne'
      have c := hne q hq
      have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
      refine (((hx' q hq).sub ((hy' q hq).div (hasDerivAt_slopePow l (hI hq)) hp)).div_const
        l).congr_deriv ?_
      simp only [hTdef, tt]
      generalize slopePow l q = p at *
      field_simp
      ring
    have hTn : ∀ q ∈ U, HasDerivAt (fun t ↦ T (-t)) (2 * (x q + l * T (-q)) / (1 - q * q)) q := by
      intro q hq
      refine (HasDerivAt.comp q (hT _ (hs q hq)) (hasDerivAt_neg q)).congr_deriv ?_
      rw [hx q hq]
      have c := hne q hq
      have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
      rw [neg_mul_neg]
      field_simp
      ring
    set S : ℝ → ℝ := fun q ↦ (T q - T (-q)) / 2 with hSdef
    set R : ℝ → ℝ := fun q ↦ (T q + T (-q)) / 2 with hRdef
    have hS : ∀ q ∈ U, HasDerivAt S (-(2 * l) * R q / (1 - q * q)) q := by
      intro q hq
      have c := hne q hq
      have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
      refine (((hT q hq).sub (hTn q hq)).div_const 2).congr_deriv ?_
      simp only [hRdef]; field_simp; ring
    have hR : ∀ q ∈ U, HasDerivAt R (2 * (x q - l * S q) / (1 - q * q)) q := by
      intro q hq
      have c := hne q hq
      have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
      refine (((hT q hq).add (hTn q hq)).div_const 2).congr_deriv ?_
      simp only [hSdef]; field_simp; ring
    have e (q : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t * t) (-(2 * q)) q :=
      (((hasDerivAt_id q).mul (hasDerivAt_id q)).const_sub 1).congr_deriv (by simp; ring)
    have hS1 : ∀ q ∈ U, HasDerivAt (fun q ↦ -(2 * l) * R q / (1 - q * q))
        (-(4 * l) * (x q - l * S q + q * R q) / (1 - q * q) ^ 2) q := by
      intro q hq
      have c := hne q hq
      have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
      refine (((hR q hq).const_mul (-(2 * l))).div (e q) c).congr_deriv ?_
      generalize S q = s
      generalize R q = r
      field_simp
      ring
    refine ⟨S, fun q ↦ -(2 * l) * R q / (1 - q * q),
      fun q ↦ -(4 * l) * (x q - l * S q + q * R q) / (1 - q * q) ^ 2,
      ⟨fun q _ ↦ ?_, hS, hS1, fun q hq ↦ ?_⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [hSdef, neg_neg]; ring
    · refine DifferentiableAt.div ?_ ((e q).differentiableAt.pow 2) (pow_ne_zero 2 (hne q hq))
      exact ((((hx' q hq).differentiableAt.sub ((hS q hq).differentiableAt.const_mul l)).add
        (differentiableAt_id.mul (hR q hq).differentiableAt)).const_mul _)
    · have c := hne q hq
      have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
      simp only [thirdX]
      generalize S q = s
      generalize R q = r
      field_simp
      ring
    · have c := hne q hq
      have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
      have hp := (slopePow_pos l (hI hq)).ne'
      have h : y q = slopePow l q * (x q - l * (S q + R q)) := by
        have : S q + R q = T q := by simp only [hSdef, hRdef]; ring
        rw [this, hTdef, tt]
        field_simp
        ring
      rw [h, thirdY]
      generalize S q = s
      generalize R q = r
      generalize slopePow l q = p
      field_simp
      ring
  · rintro ⟨V, V₁, V₂, hV, hx, hy⟩
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [hx _ (hs q hq), hx q hq, thirdX, thirdX, hV.1 q hq, hV.neg₁ hU hs hq, hV.neg₂ hU hs hq]
      ring
    · obtain ⟨V₃, h3⟩ : ∃ d, HasDerivAt V₂ d q := ⟨_, (hV.2.2.2 q hq).hasDerivAt⟩
      have h1 := hV.2.1 q hq
      have h2 := hV.2.2.1 q hq
      have i := hasDerivAt_id q
      have e := (i.mul i).const_sub 1
      have c := hne q hq
      have c2 : 1 - q ^ 2 ≠ 0 := by rwa [sq]
      refine ⟨-(V₃ * (1 - q * q) ^ 2 / (4 * l)) + 3 * q * V₂ q * (1 - q * q) / (2 * l)
        + V₁ q * (1 - 3 * (q * q)) / (2 * l) + l * V₁ q, ?_, ?_⟩
      · refine HasDerivAt.congr_of_eventuallyEq (f := thirdX l V V₁ V₂) ?_
          (by filter_upwards [hU.mem_nhds hq] with t ht using hx t ht)
        refine ((((h3.mul (e.pow 2)).div_const (4 * l)).neg.add
          (((i.mul h2).mul e).div_const (2 * l))).add (h1.const_mul l)).congr_deriv ?_
        simp only [id, Pi.mul_apply, Pi.pow_apply]
        field_simp
        ring
      · refine HasDerivAt.congr_of_eventuallyEq (f := thirdY l V₁ V₂) ?_
          (by filter_upwards [hU.mem_nhds hq] with t ht using hy t ht)
        refine ((hasDerivAt_slopePow l (hI hq)).mul ((((e.pow 2).div_const (4 * l)).mul h3).sub
          (((h2.mul (i.add_const l)).mul e).div_const (2 * l)))).neg.congr_deriv ?_
        simp only [id, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
        generalize slopePow l q = p
        field_simp
        ring

/-- The abscissa of § 29. -/
@[euler "E604, 21"]
def secondX (V V₁ V₂ : ℝ → ℝ) (q : ℝ) : ℝ :=
  V₂ q * (1 - q * q) ^ 2 - 2 * q * V₁ q * (1 - q * q) - V q

/-- The ordinate of § 29. -/
@[euler "E604, 21"]
noncomputable def secondY (V₁ V₂ : ℝ → ℝ) (q : ℝ) : ℝ :=
  V₂ q * (1 + q) * √(1 - q * q) ^ 3 - (1 + q) * (1 + 2 * q) * V₁ q * √(1 - q * q)

theorem slopePow_half {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    slopePow (1 / 2) q * (1 - q * q) = (1 + q) * √(1 - q * q) := by
  have h1 : 0 < 1 - q := by linarith [hq.2]
  have h2 : 0 < 1 + q := by linarith [hq.1]
  rw [slopePow, ← Real.sqrt_eq_rpow, slope, show 1 - q * q = (1 - q) * (1 + q) by ring,
    Real.sqrt_div h2.le, Real.sqrt_mul h1.le]
  have h3 := Real.sq_sqrt h1.le
  have := (Real.sqrt_pos.2 h1).ne'
  field_simp
  rw [h3]

theorem secondY_eq {V₁ V₂ : ℝ → ℝ} {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    secondY V₁ V₂ q = slopePow (1 / 2) q * (1 - q * q) *
      (V₂ q * (1 - q * q) - (1 + 2 * q) * V₁ q) := by
  have h : 0 ≤ 1 - q * q := by nlinarith [hq.1, hq.2]
  rw [slopePow_half hq, secondY, pow_succ, Real.sq_sqrt h]
  ring

/-- **§ 29.** The second solution gives all the solutions for `p = √((1 + q)/(1 - q))`. It is the
third for `λ = 1/2`, with `S = -2V`. -/
@[euler "E604, 20-21"]
theorem second_iff {U : Set ℝ} (hU : IsOpen U) (hs : ∀ q ∈ U, -q ∈ U) (hI : U ⊆ Ioo (-1) 1)
    {x y : ℝ → ℝ} :
    IsSolution (slopePow (1 / 2)) U x y ↔ ∃ V V₁ V₂, IsOdd3 U V V₁ V₂ ∧
      (∀ q ∈ U, x q = secondX V V₁ V₂ q) ∧ ∀ q ∈ U, y q = secondY V₁ V₂ q := by
  have scale (c : ℝ) {V V₁ V₂ : ℝ → ℝ} (h : IsOdd3 U V V₁ V₂) :
      IsOdd3 U (fun q ↦ c * V q) (fun q ↦ c * V₁ q) (fun q ↦ c * V₂ q) :=
    ⟨fun q hq ↦ by simp only [h.1 q hq]; ring, fun q hq ↦ (h.2.1 q hq).const_mul c,
      fun q hq ↦ (h.2.2.1 q hq).const_mul c, fun q hq ↦ (h.2.2.2 q hq).const_mul c⟩
  rw [third_iff (by norm_num) hU hs hI]
  constructor
  · rintro ⟨S, S₁, S₂, h, hx, hy⟩
    refine ⟨_, _, _, scale (-1 / 2) h, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [hx q hq, thirdX, secondX]; ring
    · rw [hy q hq, secondY_eq (hI hq), thirdY]; ring
  · rintro ⟨S, S₁, S₂, h, hx, hy⟩
    refine ⟨_, _, _, scale (-2) h, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [hx q hq, thirdX, secondX]; ring
    · rw [hy q hq, secondY_eq (hI hq), thirdY]; ring

/-! ### The change of variable -/

/-- The value of `q` in the solution for `λ` that has the slope of `u` in the solution for `μ`. -/
noncomputable def subst (l m u : ℝ) : ℝ := (slopePow (m / l) u - 1) / (slopePow (m / l) u + 1)

theorem subst_mem (l m : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : subst l m u ∈ Ioo (-1 : ℝ) 1 := by
  have h := slopePow_pos (m / l) hu
  rw [subst, mem_Ioo, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> linarith

theorem slope_subst (l m : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    slope (subst l m u) = slopePow (m / l) u := by
  have h := slopePow_pos (m / l) hu
  rw [slope, subst]
  generalize slopePow (m / l) u = t at *
  have h1 : t + 1 ≠ 0 := by linarith
  rw [show 1 + (t - 1) / (t + 1) = 2 * t / (t + 1) by field_simp; ring,
    show 1 - (t - 1) / (t + 1) = 2 / (t + 1) by field_simp; ring]
  field_simp

theorem slopePow_neg (l : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    slopePow l (-u) = (slopePow l u)⁻¹ := by
  rw [slopePow, slopePow, ← Real.inv_rpow (slope_pos hu).le]
  congr 1
  rw [slope, slope, inv_div]
  ring

theorem subst_neg (l m : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    subst l m (-u) = -subst l m u := by
  have h := slopePow_pos (m / l) hu
  rw [subst, subst, slopePow_neg _ hu]
  generalize slopePow (m / l) u = t at *
  have h1 : t + 1 ≠ 0 := by linarith
  have h2 : 1 + t ≠ 0 := by linarith
  have h3 := h.ne'
  field_simp
  ring

theorem differentiableAt_subst (l m : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (subst l m) u := by
  have h := (hasDerivAt_slopePow (m / l) hu).differentiableAt
  exact (h.sub_const 1).div (h.add_const 1) (by linarith [slopePow_pos (m / l) hu])

/-- **All the values of `λ` give the same curves.** A solution for `λ` becomes one for `μ` by the
change of variable `q = subst λ μ u`. -/
@[euler "E604, 21"]
theorem change {l : ℝ} (hl : l ≠ 0) (m : ℝ) {x y : ℝ → ℝ}
    (h : IsSolution (slopePow l) (Ioo (-1) 1) x y) :
    IsSolution (slopePow m) (Ioo (-1) 1) (x ∘ subst l m) (y ∘ subst l m) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · simp only [Function.comp, subst_neg l m hu]
    exact h.1 _ (subst_mem l m hu)
  · obtain ⟨s, h1, h2⟩ := h.2 _ (subst_mem l m hu)
    have hd := (differentiableAt_subst l m hu).hasDerivAt
    refine ⟨_, h1.comp u hd, (h2.comp u hd).congr_deriv ?_⟩
    have : slopePow l (subst l m u) = slopePow m u := by
      rw [slopePow, slope_subst l m hu, slopePow, ← Real.rpow_mul (slope_pos hu).le,
        div_mul_cancel₀ m hl, slopePow]
    rw [this, mul_assoc]

/-- The change of variable from `λ` to `μ` and back is the identity. -/
theorem subst_subst {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    subst l m (subst m l u) = u := by
  have h1 : 1 - u ≠ 0 := by linarith [hu.2]
  rw [subst, slopePow, slope_subst m l hu, slopePow, ← Real.rpow_mul (slope_pos hu).le,
    show l / m * (m / l) = 1 by field_simp, Real.rpow_one, slope]
  field_simp
  ring

theorem slopePow_one : slopePow 1 = slope := funext fun _ ↦ Real.rpow_one _

theorem subst_half {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    subst (1 / 2) 1 u = 2 * u / (1 + u * u) := by
  have h1 : 1 - u ≠ 0 := by linarith [hu.2]
  have h2 : 1 + u * u ≠ 0 := by nlinarith
  have h3 : (1 + u) ^ 2 + (1 - u) ^ 2 ≠ 0 := by nlinarith
  rw [subst, slopePow, show (1 : ℝ) / (1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast, slope,
    div_pow, div_sub_one (pow_ne_zero 2 h1), div_add_one (pow_ne_zero 2 h1),
    div_div_div_cancel_right₀ (pow_ne_zero 2 h1), div_eq_div_iff h3 h2]
  ring

/-- **The first solution contains the second**, against § 31. -/
@[euler "E604, 21"]
theorem second_mem_first {x y : ℝ → ℝ} (h : IsSolution (slopePow (1 / 2)) (Ioo (-1) 1) x y) :
    ∃ V V₁ V₂, IsOdd3 (Ioo (-1) 1) V V₁ V₂ ∧ ∀ u ∈ Ioo (-1 : ℝ) 1,
      x (2 * u / (1 + u * u)) = firstX V V₁ V₂ u ∧ y (2 * u / (1 + u * u)) = firstY V V₁ V₂ u := by
  have h1 := change (by norm_num) 1 h
  rw [slopePow_one, first_iff isOpen_Ioo (fun q hq ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩)
    (by simp)] at h1
  obtain ⟨V, V₁, V₂, hV, hx, hy⟩ := h1
  exact ⟨V, V₁, V₂, hV, fun u hu ↦
    ⟨by rw [← hx u hu, ← subst_half hu]; rfl, by rw [← hy u hu, ← subst_half hu]; rfl⟩⟩

/-- **The second solution contains the first**, against § 31. -/
@[euler "E604, 21"]
theorem first_mem_second {x y : ℝ → ℝ} (h : IsSolution slope (Ioo (-1) 1) x y) :
    ∃ V V₁ V₂, IsOdd3 (Ioo (-1) 1) V V₁ V₂ ∧ ∀ u ∈ Ioo (-1 : ℝ) 1,
      x u = secondX V V₁ V₂ (2 * u / (1 + u * u)) ∧
        y u = secondY V₁ V₂ (2 * u / (1 + u * u)) := by
  rw [← slopePow_one] at h
  have h1 := change one_ne_zero (1 / 2) h
  rw [second_iff isOpen_Ioo (fun q hq ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩) le_rfl] at h1
  obtain ⟨V, V₁, V₂, hV, hx, hy⟩ := h1
  refine ⟨V, V₁, V₂, hV, fun u hu ↦ ?_⟩
  have hm := subst_mem (1 / 2) 1 hu
  have h2 := subst_subst one_ne_zero (show (1 / 2 : ℝ) ≠ 0 by norm_num) hu
  rw [← subst_half hu, ← hx _ hm, ← hy _ hm]
  simp only [Function.comp, h2, and_self]

/-! ### The example of § 30 -/

/-- **§ 30.** The coordinates for `V = q` in the second solution. -/
@[euler "E604, 21"]
theorem example_second (q : ℝ) :
    secondX (fun q ↦ q) (fun _ ↦ 1) (fun _ ↦ 0) q = -3 * q + 2 * q ^ 3 ∧
      secondY (fun _ ↦ 1) (fun _ ↦ 0) q = -((1 + q) * (1 + 2 * q) * √(1 - q * q)) := by
  constructor
  · simp only [secondX]; ring
  · simp only [secondY]; ring

/-- `V = u/(1 + uu)` and its derivatives. -/
@[euler "E604, 21"]
theorem example_odd : IsOdd3 univ (fun u ↦ u / (1 + u * u))
    (fun u ↦ (1 - u * u) / (1 + u * u) ^ 2)
    (fun u ↦ 2 * u * (u * u - 3) / (1 + u * u) ^ 3) := by
  have hne (u : ℝ) : 1 + u * u ≠ 0 := by nlinarith
  have i (u : ℝ) := hasDerivAt_id u
  have e (u : ℝ) := ((i u).mul (i u)).const_add 1
  refine ⟨fun u _ ↦ ?_, fun u _ ↦ ?_, fun u _ ↦ ?_, fun u _ ↦ ?_⟩
  · simp only [neg_mul_neg, neg_div]
  · refine ((i u).div (e u) (hne u)).congr_deriv ?_
    simp only [id, Pi.mul_apply]; congr 1; ring
  · refine ((((i u).mul (i u)).const_sub 1).div ((e u).pow 2)
      (pow_ne_zero 2 (hne u))).congr_deriv ?_
    have := hne u
    simp only [id, Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  · exact DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 3 (hne u))

/-- **The example of § 30 does come from the first solution**: it is the case `V = u/(1 + uu)`, for
`q = 2u/(1 + uu)`, with a constant added to `y`. -/
@[euler "E604, 21"]
theorem example_mem_first {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    secondX (fun q ↦ q) (fun _ ↦ 1) (fun _ ↦ 0) (2 * u / (1 + u * u)) =
        firstX (fun u ↦ u / (1 + u * u)) (fun u ↦ (1 - u * u) / (1 + u * u) ^ 2)
          (fun u ↦ 2 * u * (u * u - 3) / (1 + u * u) ^ 3) u ∧
      secondY (fun _ ↦ 1) (fun _ ↦ 0) (2 * u / (1 + u * u)) =
        firstY (fun u ↦ u / (1 + u * u)) (fun u ↦ (1 - u * u) / (1 + u * u) ^ 2)
          (fun u ↦ 2 * u * (u * u - 3) / (1 + u * u) ^ 3) u + 1 := by
  have h : 0 < 1 + u * u := by nlinarith
  have h0 := h.ne'
  constructor
  · simp only [secondX, firstX]
    field_simp
    ring
  · have hr : √(1 - 2 * u / (1 + u * u) * (2 * u / (1 + u * u))) = (1 - u * u) / (1 + u * u) := by
      rw [show 1 - 2 * u / (1 + u * u) * (2 * u / (1 + u * u)) = ((1 - u * u) / (1 + u * u)) ^ 2 by
        field_simp; ring]
      exact Real.sqrt_sq (div_nonneg (by nlinarith [hu.1, hu.2]) h.le)
    simp only [secondY, firstY, hr]
    field_simp
    ring

end Euler.E604
