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
form, used here. Functions are taken on an open set `U` symmetric about `0`, without `1` and `-1`
for § 23, and inside `(-1, 1)` for the others, where the powers are real. That `x` is odd in `q`,
and not only in some other variable, is Euler's own condition (§§ 21, 27, 32).

**Algebraic functions.**

* `subst_isAlgFun`: when `μ/λ` is rational, the change of variable `q = subst λ μ u` turns every
  algebraic function of `q` on `(-1, 1)` into an algebraic function of `u` (§ 32 asks `λ` rational
  for this reason, without proof). The substitution is algebraic, since `((1 + u)/(1 - u))^(μ/λ)`
  raised to the denominator is a rational function (`subst_algebraic`), and algebraicity passes
  through the tower ℝ[u] ⊆ ℝ[u, subst] ⊆ functions, the middle ring being a domain because its
  elements are analytic on `(-1, 1)` (`analytic_mul_eq_zero`);
* `change_algebraic`: so `change` sends algebraic solutions for `λ` to algebraic solutions for `μ`;
  and `third_algebraic_mem_first`: for every rational `λ ≠ 0`, an algebraic solution of § 35 comes
  from § 23 with an algebraic odd `V`, through `q = subst λ 1 u`, as E173 says (§ 7, p. 58: the
  curves for a fractional exponent are « in fact contained » in the first form);
* `IsAlgFun.of_hasDerivAt`: on an open set, the derivative of an algebraic function is algebraic.
  A relation `Q(q, f) = 0` of least degree in `f` is squarefree over `ℝ(q)`, hence prime to
  `∂Q/∂f`; clearing denominators in a Bézout relation gives `A Q + B ∂Q/∂f = d(q)` with `d ≠ 0`,
  and the derivative of the relation then gives `d(q) f' = -B ∂Q/∂q`, which is algebraic
  (`isAlgFun_evalAt`). No analyticity is needed;
* `third_algebraic_iff`: for every rational `λ ≠ 0`, the algebraic solutions for the slope
  `((1 + q)/(1 - q))^λ` are exactly the curves of § 35 with an algebraic odd `S`. One way, `S` is
  the odd part of `(x - y ((1 - q)/(1 + q))^λ)/λ` (`third_odd_part_eq`), and the power is
  algebraic (`isAlgFun_slopePow`); the other way, which is Euler's « hae formulae semper praebebunt
  trajectoriam reciprocam algebraicam » once `S` is taken algebraic, uses that `dS/dq` and
  `ddS/dq²` are algebraic;
* `third_algebraic_mem_first_in_q`: the same containment as `third_algebraic_mem_first`, written
  in `q` itself: `x(q)` and `y(q)` are the formulas of § 23 taken at `u = subst 1 λ q`, and `u`,
  `V(u)`, `dV/du`, `ddV/du²` are all algebraic functions of `q`.

**Limits.** Algebraic means here that a nonzero polynomial relation `P(q, f(q)) = 0` holds on the
whole interval (`IsAlgFun`), and the change of variable is treated on `(-1, 1)`, where the powers
are real. In `third_algebraic_mem_first_in_q` the function `V` is still a function of `u`: `x` and
`y` are the formulas of § 23 in `u`, whose ingredients `u`, `V`, `dV/du`, `ddV/du²` are algebraic in
`q`, but they are not the formulas of § 23 in `q` (the slope is `(1 + u)/(1 - u)`, not
`(1 + q)/(1 - q)`); only in the example of § 30 is the relation between `u` and `q` rational. E173
(Opuscula 3, 1751), whose second general rule (§ 19, pp. 66–67) is the solution of § 35 doubled,
asserts the containment without proof.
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

/-! ### The change of variable keeps algebraic functions algebraic (§ 32) -/

theorem analyticAt_slopePow (l : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    AnalyticAt ℝ (slopePow l) u := by
  have h1 : 1 - u ≠ 0 := by linarith [hu.2]
  have ha : AnalyticAt ℝ slope u :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) h1
  refine ((ha.log (slope_pos hu)).mul (analyticAt_const (v := l))).rexp'.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  rw [slopePow, Real.rpow_def_of_pos (slope_pos hv)]
  rfl

theorem analyticAt_subst (l m : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    AnalyticAt ℝ (subst l m) u := by
  have h := analyticAt_slopePow (m / l) hu
  exact (h.sub analyticAt_const).div (h.add analyticAt_const)
    (by linarith [slopePow_pos (m / l) hu])

/-- Two functions analytic on `(-1, 1)` whose product vanishes there: one of them vanishes. -/
theorem analytic_mul_eq_zero {F G : ℝ → ℝ} (hF : AnalyticOnNhd ℝ F (Ioo (-1) 1))
    (hG : AnalyticOnNhd ℝ G (Ioo (-1) 1)) (h : ∀ u ∈ Ioo (-1 : ℝ) 1, F u * G u = 0) :
    (∀ u ∈ Ioo (-1 : ℝ) 1, F u = 0) ∨ ∀ u ∈ Ioo (-1 : ℝ) 1, G u = 0 := by
  by_contra! ⟨⟨u, hu, hFu⟩, ⟨v, hv, hGv⟩⟩
  have hc : ∀ᶠ w in 𝓝 u, F w ≠ 0 := (hF u hu).continuousAt.eventually_ne hFu
  have h0 : G =ᶠ[𝓝 u] 0 := by
    filter_upwards [hc, isOpen_Ioo.mem_nhds hu] with w hw hw'
    exact (mul_eq_zero.1 (h w hw')).resolve_left hw
  exact hGv (hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hu h0 hv)

/-- On `U`, the inverse of an algebraic function without zeros is algebraic. -/
theorem isAlgebraic_inv {U : Set ℝ} {f : U → ℝ} (h0 : ∀ u, f u ≠ 0) :
    letI := (evalHom U).toAlgebra
    IsAlgebraic ℝ[X] f → IsAlgebraic ℝ[X] f⁻¹ := by
  let _ := (evalHom U).toAlgebra
  intro h
  let _ : Invertible f := ⟨f⁻¹, funext fun u ↦ inv_mul_cancel₀ (h0 u),
    funext fun u ↦ mul_inv_cancel₀ (h0 u)⟩
  exact h.invOf

/-- **§ 32.** When `μ/λ` is rational, the change of variable `subst λ μ` is an algebraic function
of `u`. -/
theorem subst_algebraic {l m : ℝ} {r : ℚ} (hr : (r : ℝ) = m / l) :
    letI := (evalHom (Ioo (-1 : ℝ) 1)).toAlgebra
    IsAlgebraic ℝ[X] fun u : Ioo (-1 : ℝ) 1 ↦ subst l m u := by
  let _ := (evalHom (Ioo (-1 : ℝ) 1)).toAlgebra
  have alg (p : ℝ[X]) : IsAlgebraic ℝ[X] fun u : Ioo (-1 : ℝ) 1 ↦ p.eval u.1 :=
    isAlgebraic_algebraMap (R := ℝ[X]) (A := Ioo (-1 : ℝ) 1 → ℝ) p
  have hpos (u : Ioo (-1 : ℝ) 1) : 0 < 1 - u.1 := by linarith [u.2.2]
  -- the slope `(1 + u)/(1 - u)`
  have hsl : IsAlgebraic ℝ[X] fun u : Ioo (-1 : ℝ) 1 ↦ slope u := by
    have e : (fun u : Ioo (-1 : ℝ) 1 ↦ slope u) =
        (fun u : Ioo (-1 : ℝ) 1 ↦ (1 + X : ℝ[X]).eval u.1) *
        (fun u : Ioo (-1 : ℝ) 1 ↦ (1 - X : ℝ[X]).eval u.1)⁻¹ := by
      funext u
      simp [slope, div_eq_mul_inv]
    rw [e]
    exact (alg _).mul (isAlgebraic_inv (fun u ↦ by simpa using (hpos u).ne') (alg _))
  -- its power of exponent `num r`
  have hw : IsAlgebraic ℝ[X] fun u : Ioo (-1 : ℝ) 1 ↦ slope u ^ r.num := by
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg r.num
    · convert hsl.pow n using 1
      funext u
      simp [hn]
    · convert (isAlgebraic_inv (fun u ↦ (slope_pos u.2).ne') hsl).pow n using 1
      funext u
      simp [hn]
  -- the power `slopePow (m / l)`, whose power `den r` is the former
  have ht : IsAlgebraic ℝ[X] fun u : Ioo (-1 : ℝ) 1 ↦ slopePow (m / l) u := by
    refine IsAlgebraic.of_pow r.den_pos ?_
    convert hw using 1
    funext u
    rw [Pi.pow_apply, slopePow, ← hr, ← Real.rpow_mul_natCast (slope_pos u.2).le,
      ← Real.rpow_intCast]
    congr 1
    exact_mod_cast Rat.mul_den_eq_num r
  have ht1 := isAlgebraic_inv (fun u ↦ (by linarith [slopePow_pos (m / l) u.2] :
    slopePow (m / l) u + 1 ≠ 0)) (ht.add isAlgebraic_one)
  convert (ht.sub isAlgebraic_one).mul ht1 using 1
  funext u
  simp [subst, div_eq_mul_inv]

/-- **§ 32, completed.** When `μ/λ` is rational, the change of variable `q = subst λ μ u` turns an
algebraic function of `q` into an algebraic function of `u`. Euler asks `λ` to be rational so that
the curves be algebraic, but does not show that the change of variable keeps them so. -/
@[euler "E604, 22"]
theorem subst_isAlgFun {l m : ℝ} (hr : ∃ r : ℚ, (r : ℝ) = m / l) {f : ℝ → ℝ}
    (hf : IsAlgFun (Ioo (-1) 1) f) : IsAlgFun (Ioo (-1) 1) (f ∘ subst l m) := by
  obtain ⟨r, hr⟩ := hr
  by_cases h0 : m / l = 0
  · refine ⟨X - C (C (f 0)), X_sub_C_ne_zero _, fun u _ ↦ ?_⟩
    simp [subst, slopePow, h0]
  obtain ⟨hm, hl⟩ := div_ne_zero_iff.1 h0
  let _ := (evalHom (Ioo (-1 : ℝ) 1)).toAlgebra
  set s : Ioo (-1 : ℝ) 1 → ℝ := fun u ↦ subst l m u
  have hs : IsAlgebraic ℝ[X] s := subst_algebraic hr
  -- the functions that are analytic on `(-1, 1)`
  let An : Subalgebra ℝ[X] (Ioo (-1 : ℝ) 1 → ℝ) :=
    { carrier := {g | ∃ G : ℝ → ℝ, AnalyticOnNhd ℝ G (Ioo (-1) 1) ∧ ∀ u, g u = G u}
      mul_mem' := by
        rintro _ _ ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
        exact ⟨F * G, hF.mul hG, fun u ↦ by rw [Pi.mul_apply, ha, hb]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
        exact ⟨F + G, hF.add hG, fun u ↦ by rw [Pi.add_apply, ha, hb]; rfl⟩
      algebraMap_mem' := fun p ↦
        ⟨fun x ↦ p.eval x, fun x _ ↦ AnalyticOnNhd.eval_polynomial p x trivial, fun u ↦ rfl⟩ }
  let S := Algebra.adjoin ℝ[X] {s}
  have hSA : S ≤ An := Algebra.adjoin_le (by
    rintro _ rfl
    exact ⟨subst l m, fun u hu ↦ analyticAt_subst l m hu, fun u ↦ rfl⟩)
  have : NoZeroDivisors S := ⟨fun {a b} hab ↦ by
    obtain ⟨F, hF, ha⟩ := hSA a.2
    obtain ⟨G, hG, hb⟩ := hSA b.2
    have h := congrArg Subtype.val hab
    rcases analytic_mul_eq_zero hF hG (fun u hu ↦ by
      rw [← ha ⟨u, hu⟩, ← hb ⟨u, hu⟩]; exact congrFun h ⟨u, hu⟩) with h | h
    · exact Or.inl (Subtype.ext (funext fun u ↦ (ha u).trans (h u u.2)))
    · exact Or.inr (Subtype.ext (funext fun u ↦ (hb u).trans (h u u.2)))⟩
  have : Algebra.IsAlgebraic ℝ[X] S :=
    (Subalgebra.isAlgebraic_iff S).1 (Algebra.isAlgebraic_adjoin_iff.2 (by simpa using hs))
  -- polynomials in `q`, as elements of `S`
  let φ : ℝ[X] →+* S :=
    eval₂RingHom ((algebraMap ℝ[X] S).comp C) ⟨s, Algebra.self_mem_adjoin_singleton _ _⟩
  have hφ (p : ℝ[X]) (u : Ioo (-1 : ℝ) 1) :
      (φ p : Ioo (-1 : ℝ) 1 → ℝ) u = p.eval (subst l m u) := by
    let ev : S →+* ℝ := (Pi.evalRingHom (fun _ : Ioo (-1 : ℝ) 1 ↦ ℝ) u).comp S.val.toRingHom
    change ev (eval₂ _ _ p) = _
    rw [hom_eval₂]
    have e : ev.comp ((algebraMap ℝ[X] S).comp C) = RingHom.id ℝ := by
      ext c
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
      exact eval_C
    rw [e]
    rfl
  have hφi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    refine eq_zero_of_infinite_isRoot p ((Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono
      fun q hq ↦ ?_)
    have h := hφ p ⟨_, subst_mem m l hq⟩
    rw [hp, subst_subst hl hm hq] at h
    exact h.symm
  obtain ⟨P, hP0, hP⟩ := hf
  refine isAlgFun_iff.2 (IsAlgebraic.restrictScalars ℝ[X] (S := S)
    ⟨P.map φ, (Polynomial.map_ne_zero_iff hφi).2 hP0, funext fun u ↦ ?_⟩)
  rw [aeval_def, eval₂_map]
  refine (hom_eval₂ P _ (Pi.evalRingHom (fun _ : Ioo (-1 : ℝ) 1 ↦ ℝ) u) _).trans ?_
  have e : (Pi.evalRingHom (fun _ : Ioo (-1 : ℝ) 1 ↦ ℝ) u).comp ((algebraMap S _).comp φ) =
      evalRingHom (subst l m u) := RingHom.ext fun p ↦ hφ p u
  rw [e, ← eval_map]
  exact hP _ (subst_mem l m u.2)

/-- **§ 32, completed.** When `μ/λ` is rational, the change of variable of `change` turns the
algebraic solutions for `λ` into algebraic solutions for `μ`. -/
@[euler "E604, 21", euler "E604, 22"]
theorem change_algebraic {l : ℝ} (hl : l ≠ 0) (m : ℝ) (hr : ∃ r : ℚ, (r : ℝ) = m / l)
    {x y : ℝ → ℝ} (h : IsSolution (slopePow l) (Ioo (-1) 1) x y) (hx : IsAlgFun (Ioo (-1) 1) x)
    (hy : IsAlgFun (Ioo (-1) 1) y) :
    IsSolution (slopePow m) (Ioo (-1) 1) (x ∘ subst l m) (y ∘ subst l m) ∧
      IsAlgFun (Ioo (-1) 1) (x ∘ subst l m) ∧ IsAlgFun (Ioo (-1) 1) (y ∘ subst l m) :=
  ⟨change hl m h, subst_isAlgFun hr hx, subst_isAlgFun hr hy⟩

/-- **The first solution contains the algebraic curves of § 35**, as E173 says (§ 7, p. 58): for a
rational `λ ≠ 0`, an algebraic solution for the slope `((1 + q)/(1 - q))^λ` comes, through the
change of variable `q = subst λ 1 u`, from the formulas of § 23 with an algebraic odd `V`. -/
@[euler "E604, 17", euler "E604, 22"]
theorem third_algebraic_mem_first {l : ℚ} (hl : l ≠ 0) {x y : ℝ → ℝ}
    (h : IsSolution (slopePow l) (Ioo (-1) 1) x y) (hx : IsAlgFun (Ioo (-1) 1) x)
    (hy : IsAlgFun (Ioo (-1) 1) y) :
    ∃ V V₁ V₂, IsAlgFun (Ioo (-1) 1) V ∧ IsOdd3 (Ioo (-1) 1) V V₁ V₂ ∧ ∀ u ∈ Ioo (-1 : ℝ) 1,
      x (subst l 1 u) = firstX V V₁ V₂ u ∧ y (subst l 1 u) = firstY V V₁ V₂ u := by
  obtain ⟨h1, hx1, hy1⟩ := change_algebraic (by exact_mod_cast hl) 1 ⟨l⁻¹, by simp⟩ h hx hy
  rw [slopePow_one] at h1
  obtain ⟨V, V₁, V₂, hV, hV3, hxV, hyV⟩ := first_algebraic isOpen_Ioo
    (fun q hq ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩) (by simp) h1 hx1 hy1
  exact ⟨V, V₁, V₂, hV, hV3, fun u hu ↦ ⟨hxV u hu, hyV u hu⟩⟩

/-! ### Derivatives of algebraic functions are algebraic -/

/-- The value at `q` of a polynomial in `q` and `f q`. -/
noncomputable def evalAt (f : ℝ → ℝ) (q : ℝ) : ℝ[X][X] →+* ℝ :=
  eval₂RingHom (evalRingHom q) (f q)

theorem evalAt_eq (f : ℝ → ℝ) (q : ℝ) (P : ℝ[X][X]) :
    (P.map (evalRingHom q)).eval (f q) = evalAt f q P := by
  rw [eval_map]; rfl

theorem IsAlgFun.congr {U : Set ℝ} {f g : ℝ → ℝ} (hf : IsAlgFun U f) (h : ∀ q ∈ U, f q = g q) :
    IsAlgFun U g := by
  obtain ⟨P, h0, hP⟩ := hf
  exact ⟨P, h0, fun q hq ↦ by rw [← h q hq]; exact hP q hq⟩

theorem IsAlgFun.mono {U V : Set ℝ} {f : ℝ → ℝ} (hf : IsAlgFun U f) (h : V ⊆ U) :
    IsAlgFun V f := by
  obtain ⟨P, h0, hP⟩ := hf
  exact ⟨P, h0, fun q hq ↦ hP q (h hq)⟩

theorem IsAlgFun.pow {U : Set ℝ} {f : ℝ → ℝ} (hf : IsAlgFun U f) (n : ℕ) :
    IsAlgFun U fun q ↦ f q ^ n := by
  induction n with
  | zero => simpa using isAlgFun_poly U 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

/-- A polynomial in `q` and an algebraic function of `q` is an algebraic function of `q`. -/
theorem isAlgFun_evalAt {U : Set ℝ} {f : ℝ → ℝ} (hf : IsAlgFun U f) (G : ℝ[X][X]) :
    IsAlgFun U fun q ↦ evalAt f q G := by
  induction G using Polynomial.induction_on' with
  | add p r hp hr => simpa using hp.add hr
  | monomial n a =>
    simpa [evalAt] using (isAlgFun_poly U a).mul (hf.pow n)

theorem hasDerivAt_evalAt (G : ℝ[X][X]) : ∃ Gx : ℝ[X][X], ∀ (f : ℝ → ℝ) (f₁ q : ℝ),
    HasDerivAt f f₁ q → HasDerivAt (fun t ↦ evalAt f t G)
      (evalAt f q Gx + evalAt f q (derivative G) * f₁) q := by
  induction G using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨Px, hP⟩ := hp
    obtain ⟨Rx, hR⟩ := hr
    refine ⟨Px + Rx, fun f f₁ q h ↦ ?_⟩
    have := (hP f f₁ q h).add (hR f f₁ q h)
    simp only [map_add]
    convert this using 1; ring
  | monomial n a =>
    refine ⟨monomial n (derivative a), fun f f₁ q h ↦ ?_⟩
    have := (Polynomial.hasDerivAt a q).mul (h.pow n)
    simp only [E604.evalAt, coe_eval₂RingHom, eval₂_monomial, coe_evalRingHom,
      derivative_monomial, eval_mul, eval_natCast, Pi.pow_apply] at this ⊢
    exact this.congr_deriv (by ring)

/-- **Derivatives of algebraic functions are algebraic.** If `f` is an algebraic function of `q` on
an open set `U`, with derivative `f₁` there, then `f₁` is an algebraic function of `q` on `U`.
A relation `Q(q, f) = 0` of least degree in `f` is squarefree over `ℝ(q)`, hence prime to its
derivative `∂Q/∂f`; a Bézout relation `A Q + B ∂Q/∂f = d(q)` and the derivative
`∂Q/∂q + ∂Q/∂f f₁ = 0` of the relation give `d(q) f₁ = -B ∂Q/∂q`. -/
theorem IsAlgFun.of_hasDerivAt {U : Set ℝ} (hU : IsOpen U) {f f₁ : ℝ → ℝ} (hf : IsAlgFun U f)
    (hd : ∀ q ∈ U, HasDerivAt f (f₁ q) q) : IsAlgFun U f₁ := by
  have hex : ∃ n, ∃ Q : ℝ[X][X], Q ≠ 0 ∧ Q.natDegree = n ∧ ∀ q ∈ U, evalAt f q Q = 0 := by
    obtain ⟨P, h0, hP⟩ := hf
    exact ⟨_, P, h0, rfl, fun q hq ↦ by rw [← evalAt_eq]; exact hP q hq⟩
  classical
  obtain ⟨Q, hQ0, hQn, hQ⟩ := Nat.find_spec hex
  let K := FractionRing ℝ[X]
  let ι := algebraMap ℝ[X] K
  have hι : Function.Injective ι := IsFractionRing.injective ℝ[X] K
  have hmi : Function.Injective (Polynomial.map (R := ℝ[X]) ι) := map_injective ι hι
  -- clearing denominators
  have clear (G : K[X]) : ∃ b : ℝ[X], b ≠ 0 ∧ ∃ G' : ℝ[X][X], G'.map ι = C (ι b) * G := by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℝ[X]) G
    exact ⟨b, nonZeroDivisors.ne_zero hb, _,
      e.trans (by rw [Algebra.smul_def, Polynomial.algebraMap_apply])⟩
  have hιne {b : ℝ[X]} (hb : b ≠ 0) : ι b ≠ 0 := (map_ne_zero_iff ι hι).2 hb
  -- the relation of least degree is squarefree over `ℝ(q)`
  have hsq : Squarefree (Q.map ι) := by
    rintro G ⟨H, hGH⟩
    have hg0 : Q.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).2 hQ0
    have hG0 : G ≠ 0 := by rintro rfl; simp at hGH; exact hg0 hGH
    have hH0 : H ≠ 0 := by rintro rfl; simp at hGH; exact hg0 hGH
    rw [Polynomial.isUnit_iff_degree_eq_zero]
    by_contra hG
    have hGd : 0 < G.natDegree := by
      rw [Polynomial.natDegree_pos_iff_degree_pos]
      exact lt_of_le_of_ne (zero_le_degree_iff.2 hG0) (Ne.symm hG)
    obtain ⟨b, hb, G', hG'⟩ := clear G
    obtain ⟨c, hc, H', hH'⟩ := clear H
    have e1 : G' * G' * H' = C (b * b * c) * Q := hmi (by
      simp only [Polynomial.map_mul, hG', hH', Polynomial.map_C, map_mul, hGH]; ring)
    have e2 : (G' * H').map ι = C (ι b * ι c) * (G * H) := by
      simp only [Polynomial.map_mul, hG', hH', C_mul]; ring
    have h0 : G' * H' ≠ 0 := by
      intro h
      rw [h, Polynomial.map_zero] at e2
      exact mul_ne_zero (C_ne_zero.2 (mul_ne_zero (hιne hb) (hιne hc))) (mul_ne_zero hG0 hH0)
        e2.symm
    have hdeg : (G' * H').natDegree = G.natDegree + H.natDegree := by
      rw [← natDegree_map_eq_of_injective hι, e2, natDegree_C_mul
        (mul_ne_zero (hιne hb) (hιne hc)), natDegree_mul hG0 hH0]
    have hdegQ : Q.natDegree = G.natDegree + G.natDegree + H.natDegree := by
      rw [← natDegree_map_eq_of_injective hι, hGH, natDegree_mul (mul_ne_zero hG0 hG0) hH0,
        natDegree_mul hG0 hG0]
    have hv : ∀ q ∈ U, evalAt f q (G' * H') = 0 := by
      intro q hq
      have := congrArg (evalAt f q) e1
      rw [map_mul, map_mul (evalAt f q) (C _), hQ q hq, mul_zero, map_mul] at this
      rw [map_mul]
      rcases mul_eq_zero.1 this with h | h
      · exact mul_eq_zero_of_left (mul_self_eq_zero.1 h) _
      · exact mul_eq_zero_of_right _ h
    have := Nat.find_min' hex ⟨_, h0, rfl, hv⟩
    rw [hdeg, ← hQn, hdegQ] at this
    omega
  -- a Bézout relation with the derivative in `f`
  obtain ⟨a, b, hab⟩ : IsCoprime (Q.map ι) (derivative (Q.map ι)) :=
    PerfectField.separable_iff_squarefree.2 hsq
  obtain ⟨α, hα, a', ha'⟩ := clear a
  obtain ⟨β, hβ, b', hb'⟩ := clear b
  rw [derivative_map] at hab
  have hB : C β * a' * Q + C α * b' * derivative Q = C (α * β) := hmi (by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha', hb',
      map_mul]
    linear_combination C (ι α) * C (ι β) * hab)
  obtain ⟨Qx, hQx⟩ := hasDerivAt_evalAt Q
  -- `d(q) f₁ = -B ∂Q/∂q`
  have key : ∀ q ∈ U, (α * β).eval q * f₁ q = evalAt f q (-(C α * b' * Qx)) := by
    intro q hq
    have h1 : HasDerivAt (fun t ↦ evalAt f t Q) 0 q :=
      (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds hq] with t ht using hQ t ht)
    have h2 := (hQx f (f₁ q) q (hd q hq)).unique h1
    have h3 := congrArg (evalAt f q) hB
    simp only [map_add, map_mul, hQ q hq, mul_zero, zero_add, map_neg] at h3 ⊢
    have h5 (γ : ℝ[X]) : evalAt f q (C γ) = γ.eval q := by simp [evalAt]
    rw [h5, h5] at h3
    rw [eval_mul, ← h3, h5]
    linear_combination α.eval q * evalAt f q b' * h2
  obtain ⟨H, hH0, hH⟩ := isAlgFun_evalAt hf (-(C α * b' * Qx))
  refine ⟨H.comp (C (α * β) * X), ?_, fun q hq ↦ ?_⟩
  · rw [Ne, comp_eq_zero_iff]
    rintro (h | ⟨-, h⟩)
    · exact hH0 h
    · have := congrArg (fun p : ℝ[X][X] ↦ p.coeff 1) h
      simp [coeff_C] at this
      exact this.elim (by simpa using hα) (by simpa using hβ)
  · rw [Polynomial.map_comp, eval_comp]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eval_mul, eval_C, eval_X,
      coe_evalRingHom]
    rw [← eval_mul, key q hq]
    exact hH q hq

/-! ### The algebraic form of § 35 -/

/-- The slope `(1 + q)/(1 - q)` is an algebraic function of `q`. -/
theorem isAlgFun_slope : IsAlgFun (Ioo (-1) 1) slope := by
  refine ⟨C (1 - X) * X - C (1 + X), fun h ↦ ?_, fun q hq ↦ ?_⟩
  · have := congrArg (fun p : ℝ[X][X] ↦ (p.coeff 0).coeff 0) h
    simp at this
  · have : 1 - q ≠ 0 := by linarith [hq.2]
    simp [slope]
    field_simp
    ring

/-- For a rational `λ`, the slope `((1 + q)/(1 - q))^λ` is an algebraic function of `q`. -/
theorem isAlgFun_slopePow (r : ℚ) : IsAlgFun (Ioo (-1) 1) (slopePow r) :=
  (subst_isAlgFun (l := 1) (m := r) ⟨r, by simp⟩ isAlgFun_slope).congr fun u hu ↦ by
    rw [Function.comp_apply, slope_subst 1 r hu, div_one]

/-- The function `S` of § 35 is determined by the coordinates: it is the odd part of the function
`T = (x - y ((1 - q)/(1 + q))^λ)/λ` of § 33. -/
theorem third_odd_part_eq {l : ℝ} (hl : l ≠ 0) {U : Set ℝ} (hU : IsOpen U) (hs : ∀ q ∈ U, -q ∈ U)
    (hI : U ⊆ Ioo (-1) 1) {x y S S₁ S₂ : ℝ → ℝ} (hS : IsOdd3 U S S₁ S₂)
    (hx : ∀ q ∈ U, x q = thirdX l S S₁ S₂ q) (hy : ∀ q ∈ U, y q = thirdY l S₁ S₂ q) :
    ∀ q ∈ U, S q = (tt l x y q - tt l x y (-q)) / 2 := by
  have ht : ∀ q ∈ U, tt l x y q = S q - S₁ q * (1 - q * q) / (2 * l) := by
    intro q hq
    have hp := (slopePow_pos l (hI hq)).ne'
    rw [tt, hx q hq, hy q hq, thirdX, thirdY]
    generalize slopePow l q = p at *
    field_simp
    ring
  intro q hq
  rw [ht q hq, ht _ (hs q hq), hS.1 q hq, hS.neg₁ hU hs hq]
  ring

/-- **§ 35, on algebraic curves.** For a rational `λ ≠ 0`, the algebraic solutions for the slope
`((1 + q)/(1 - q))^λ` are exactly the curves of § 35 with an algebraic odd function `S`. Euler:
« provided that for `S` an odd function of `q` be taken, these formulas will always give an
algebraic reciprocal trajectory »; this needs `S` algebraic, and then holds, the derivatives of `S`
being algebraic (`IsAlgFun.of_hasDerivAt`). Conversely the `S` of an algebraic solution is
algebraic, being the odd part of `(x - y ((1 - q)/(1 + q))^λ)/λ` (`third_odd_part_eq`). -/
@[euler "E604, 23-24"]
theorem third_algebraic_iff {l : ℚ} (hl : l ≠ 0) {U : Set ℝ} (hU : IsOpen U)
    (hs : ∀ q ∈ U, -q ∈ U) (hI : U ⊆ Ioo (-1) 1) {x y : ℝ → ℝ} :
    IsSolution (slopePow l) U x y ∧ IsAlgFun U x ∧ IsAlgFun U y ↔
      ∃ S S₁ S₂, IsAlgFun U S ∧ IsOdd3 U S S₁ S₂ ∧
        (∀ q ∈ U, x q = thirdX l S S₁ S₂ q) ∧ ∀ q ∈ U, y q = thirdY l S₁ S₂ q := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hc (p : ℝ[X]) := isAlgFun_poly U p
  have hp := (isAlgFun_slopePow l).mono hI
  constructor
  · rintro ⟨h, hx, hy⟩
    obtain ⟨S, S₁, S₂, hS, hxS, hyS⟩ := (third_iff hl' hU hs hI).1 h
    refine ⟨S, S₁, S₂, ?_, hS, hxS, hyS⟩
    have hT : IsAlgFun U (tt l x y) := by
      refine ((hx.add ((hc (C (-1))).mul (hy.mul ((isAlgFun_slopePow (-l)).mono hI)))).mul
        (hc (C (l : ℝ)⁻¹))).congr fun q hq ↦ ?_
      have hq' := slope_pos (hI hq)
      simp only [tt, slopePow, eval_C, Rat.cast_neg, Real.rpow_neg hq'.le]
      ring
    refine ((hT.add ((hc (C (-1))).mul (hT.comp_neg hs))).mul (hc (C (1 / 2)))).congr
      fun q hq ↦ ?_
    rw [third_odd_part_eq hl' hU hs hI hS hxS hyS q hq]
    simp only [eval_C]
    ring
  · rintro ⟨S, S₁, S₂, hSa, hS, hxS, hyS⟩
    have h1 := hSa.of_hasDerivAt hU hS.2.1
    have h2 := h1.of_hasDerivAt hU hS.2.2.1
    refine ⟨(third_iff hl' hU hs hI).2 ⟨S, S₁, S₂, hS, hxS, hyS⟩, ?_, ?_⟩
    · refine (((h2.mul (hc (-(1 - X * X) ^ 2 * C (4 * (l : ℝ))⁻¹))).add
        (h1.mul (hc (X * (1 - X * X) * C (2 * (l : ℝ))⁻¹)))).add
        (hSa.mul (hc (C (l : ℝ))))).congr fun q hq ↦ ?_
      rw [hxS q hq, thirdX]
      simp only [eval_mul, eval_neg, eval_pow, eval_sub, eval_one, eval_X, eval_C]
      ring
    · refine (hp.mul (((h2.mul (hc (-(1 - X * X) ^ 2 * C (4 * (l : ℝ))⁻¹))).add
        (h1.mul (hc ((X + C (l : ℝ)) * (1 - X * X) * C (2 * (l : ℝ))⁻¹)))))).congr
        fun q hq ↦ ?_
      rw [hyS q hq, thirdY]
      simp only [eval_mul, eval_neg, eval_pow, eval_sub, eval_add, eval_one, eval_X, eval_C]
      ring

/-- **The first solution contains the algebraic curves of § 35, in the variable `q` itself.** For
a rational `λ ≠ 0`, an algebraic solution for the slope `((1 + q)/(1 - q))^λ` is given by the
formulas of § 23 taken at `u = subst 1 λ q`, the inverse of the change of variable of
`third_algebraic_mem_first`, where `u`, and `V`, `dV/du`, `ddV/du²` at `u`, are algebraic
functions of `q`. -/
@[euler "E604, 17", euler "E604, 22"]
theorem third_algebraic_mem_first_in_q {l : ℚ} (hl : l ≠ 0) {x y : ℝ → ℝ}
    (h : IsSolution (slopePow l) (Ioo (-1) 1) x y) (hx : IsAlgFun (Ioo (-1) 1) x)
    (hy : IsAlgFun (Ioo (-1) 1) y) :
    ∃ V V₁ V₂, IsOdd3 (Ioo (-1) 1) V V₁ V₂ ∧ IsAlgFun (Ioo (-1) 1) (subst 1 l) ∧
      IsAlgFun (Ioo (-1) 1) (V ∘ subst 1 l) ∧ IsAlgFun (Ioo (-1) 1) (V₁ ∘ subst 1 l) ∧
      IsAlgFun (Ioo (-1) 1) (V₂ ∘ subst 1 l) ∧ ∀ q ∈ Ioo (-1 : ℝ) 1,
        x q = firstX V V₁ V₂ (subst 1 l q) ∧ y q = firstY V V₁ V₂ (subst 1 l q) := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  obtain ⟨V, V₁, V₂, hV, hV3, hxy⟩ := third_algebraic_mem_first hl h hx hy
  have hr : ∃ r : ℚ, (r : ℝ) = l / 1 := ⟨l, by simp⟩
  have h1 := hV.of_hasDerivAt isOpen_Ioo hV3.2.1
  have h2 := h1.of_hasDerivAt isOpen_Ioo hV3.2.2.1
  refine ⟨V, V₁, V₂, hV3, subst_isAlgFun hr (isAlgFun_poly _ X) |>.congr fun q _ ↦ by simp,
    subst_isAlgFun hr hV, subst_isAlgFun hr h1, subst_isAlgFun hr h2, fun q hq ↦ ?_⟩
  have e := subst_subst hl' one_ne_zero hq
  have := hxy _ (subst_mem 1 l hq)
  rwa [e] at this

end Euler.E604
