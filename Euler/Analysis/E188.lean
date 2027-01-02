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
# Euler, E188: linear equations with a second member, the rule for a repeated factor (§§ 15–16, 22)

Leonhard Euler, « Methodus aequationes differentiales altiorum graduum integrandi ulterius
promota », Novi Commentarii academiae scientiarum Petropolitanae 3
(1750/51), printed 1753, pp. 3–35.

**What the pages state.** For the equation `X = A y + B y' + C y'' + D y''' + …` with constant
coefficients Euler forms `P = A + B z + C zz + D z³ + …` and gives one part of the integral for each
factor of `P`; the sum of the parts is `y`.

* Rule I (§ 22): a factor `z - k` gives `e^{kx}/K · ∫ e^{-kx} X dx`, with `K = B + 2Ck + 3Dkk + …`;
* Rule II (§§ 15–16, 22): a factor `(z - k)²` gives `e^{kx}/K · ∫ dx ∫ e^{-kx} X dx`, with
  `K = C + 3Dk + 6Ekk + …`, that is `K = Q(k)` if `P = (z - k)² Q`;
* Rule V (§§ 19–20, pp. 28–30; § 22, p. 33): a factor `zz − 2kz cos Φ + kk` with imaginary roots
  gives `2e^{kx cos Φ}/(MM + NN) · {(M cos(kx sin Φ) + N sin(kx sin Φ))
  ∫ e^{−kx cos Φ} X dx cos(kx sin Φ) + (M sin(kx sin Φ) − N cos(kx sin Φ))
  ∫ e^{−kx cos Φ} X dx sin(kx sin Φ)}`, with
  `M = B + 2Ck cos Φ + 3Dkk cos 2Φ + …` and `N = 2Ck sin Φ + 3Dkk sin 2Φ + …`.

**What this file proves.** Rule II omits a term. For `P = (z - α)² Q`, where `Q` has distinct real
roots, all different from `α`:

* `corrected`: `y` is a solution if and only if it is the sum of the parts of Rules I and II and of
  `-Q'(α)/Q(α)² · e^{αx} ∫ e^{-αx} X dx`, for some values of the constants of integration;
* `euler_error`: the sum of Euler's parts gives, when put into the equation,
  `X + Q'(α)/Q(α)² · Q(d/dx)(X' - α X)`;
* `euler_iff`: so his rule is right exactly when `Q'(α) = 0` or `Q(d/dx)(X' - α X) = 0`;
* `example_euler`, `example_right`: for `y''' - 2y'' + y' = e^{2x}` his rules give `3/2 e^{2x}`,
  which is no solution; `1/2 e^{2x}` is one.

**Rule III (§ 17, p. 32).** A triple factor `(z - k)³` gives
`e^{kx}/K · ∫ dx ∫ dx ∫ e^{-kx} X dx` with `K = D + 4Ek + 10Fkk + …`; it omits terms in the same
way.
For `y'''' - 2y''' + 2y' - y = e^{2x}`, where `P = (z - 1)³ (z + 1)`, Rule I gives `K = -8` and the
part `-1/24 e^{2x}`, Rule III `K = 2` and the part `1/2 e^{2x}` (`rule_three_parts`); their sum
`11/24 e^{2x}` is no solution, and `1/3 e^{2x}` is one (`rule_three_example`).

**Rules IV, VI and VII (§ 22, pp. 32–33).** For `P = (z − 1)⁴(z + 1)` and `X = e^{2x}` Rules I and
IV give `K = 16` and `K = 2` and the parts `1/48 e^{2x}` and `1/2 e^{2x}` (`rule_four_parts`), whose
sum is no solution, while `1/3 e^{2x}` is (`rule_four_example`). For `P = (zz + 1)²(z + 1)` and
`X = e^{x}` Rule VI, with `M = N = −4`, gives `−e^{x}/8` and Rule I `e^{x}/8`; their sum `0` is no
solution, while `e^{x}/8` is (`rule_six_example`). For `P = (zz + 1)³(z + 1)` Rule VII, with
`M = 8`, `N = −8`, gives `−e^{x}/16` against the `e^{x}/16` of Rule I (`rule_seven_example`).

**Rule V is right as printed.** For `P = (zz − 2kz cos Φ + kk) Q`, where `k sin Φ ≠ 0` and `Q` has
distinct real roots:

* `eulerM_add_eulerN`: Euler's `M + N√−1` is `P'(α)` for `α = k(cos Φ + √−1 sin Φ)`;
* `ruleV_apply`: the part `ruleV` is the printed expression, with a constant in each integral;
* `trinomial_ruleV`: put into `y'' − 2k cos Φ · y' + kk y`, the part gives
  `2/(MM + NN) · (M(X' − kX cos Φ) + N k sin Φ · X)`, which is the partial fraction of `1/P`
  that belongs to the trinomial;
* `rule_five`: the part of Rule V plus the parts of Rule I for the factors of `Q` is a solution,
  whatever the constants;
* `rule_five_iff`: every solution is of that form, for some values of the constants.
  The solutions of `y'' − 2k cos Φ · y' + kk y = 0` are found on the way (`trinomial_homogeneous`).

**Rules II, III and IV, put right.**

* `rule_pure_power`: if `P = Δ(z − k)^m` has no other factor, Euler's part
  `e^{kx}/K ∫ dx … ∫ e^{−kx} X dx` (`m` integrations, `K` the binomial sum of Rules II–IV,
  `eulerK`) is a solution, whatever the constants;
* `rule_pow_corrected`: if `P = (z − α)^m Q`, `m ≥ 1`, `Q` with distinct real roots different from
  `α`, then `y` is a solution if and only if it is the sum of the parts of Rule I and of
  `b₀ e^{αx} ∫^m e^{−αx} X dx + b₁ e^{αx} ∫^{m−1} e^{−αx} X dx + … + b_{m−1} e^{αx} ∫ e^{−αx} X dx`,
  where `1/Q(z) = b₀ + b₁(z − α) + …` (`invCoeff`), the constants of the nested integrals being
  shared by the terms. Euler keeps the first term only: `b₀ = 1/K` (`invCoeff_zero_eq`). For
  `m = 2` this is `corrected`; for the example of Rule III, `1/(z + 1) = 1/2 − h/4 + h²/8 − …`
  at `z = 1 + h` gives `(1/2 − 1/4 + 1/8 − 1/24) e^{2x} = 1/3 e^{2x}`.

**Limits.** `X` is infinitely differentiable, and the integrals are taken from `0`, with free
constants. Rule V is proved when the trinomial is the only factor of `P` besides distinct real
simple ones; several trinomial factors together are not treated. Rules II–IV are put right, in
general, beside distinct real simple factors only. Rules VI and VII (repeated trinomial factors)
are refuted by examples only; their corrected form is not given.
-/

open Real Polynomial Finset
open scoped ContDiff
namespace Euler.E188

/-! ### The partial fractions -/

section Algebra

variable (Δ α : ℝ) (s : Finset ℝ)

/-- The factor `Q = Δ (z - γ)(z - δ)…` that is left when `(z - α)²` is taken out of `P`. -/
noncomputable def Q : ℝ[X] := C Δ * ∏ γ ∈ s, (X - C γ)

/-- `P = (z - α)² Q`. -/
noncomputable def P : ℝ[X] := (X - C α) ^ 2 * Q Δ s

/-- `Q` without its factor `z - γ`. -/
noncomputable def R (γ : ℝ) : ℝ[X] := C Δ * ∏ δ ∈ s.erase γ, (X - C δ)

variable {Δ α s}

theorem mul_R {γ : ℝ} (hγ : γ ∈ s) : (X - C γ) * R Δ s γ = Q Δ s := by
  rw [R, Q, ← mul_prod_erase s _ hγ]; ring

theorem eval_Q_ne (hΔ : Δ ≠ 0) (hα : α ∉ s) : (Q Δ s).eval α ≠ 0 := by
  simp only [Q, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact mul_ne_zero hΔ (prod_ne_zero_iff.2 fun γ hγ h => hα (by rwa [sub_eq_zero.1 h]))

theorem eval_R_ne (hΔ : Δ ≠ 0) (γ : ℝ) : (R Δ s γ).eval γ ≠ 0 := by
  simp only [R, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact mul_ne_zero hΔ (prod_ne_zero_iff.2 fun δ hδ h =>
    (mem_erase.1 hδ).1 (sub_eq_zero.1 h).symm)

theorem eval_R_of_ne {γ δ : ℝ} (hδ : δ ∈ s) (h : δ ≠ γ) : (R Δ s γ).eval δ = 0 := by
  simp only [R, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [prod_eq_zero (mem_erase.2 ⟨h, hδ⟩) (sub_self δ), mul_zero]

theorem eval_Q_root {γ : ℝ} (hγ : γ ∈ s) : (Q Δ s).eval γ = 0 := by
  rw [← mul_R hγ]; simp

/-- Euler's `K` of Rule I is `P'(γ)`. -/
theorem derivative_P {γ : ℝ} (hγ : γ ∈ s) :
    (derivative (P Δ α s)).eval γ = (γ - α) ^ 2 * (R Δ s γ).eval γ := by
  rw [P, ← mul_R hγ]
  simp [derivative_mul, derivative_pow]

/-- Euler's `K` of Rule II, `ddP/(2 dz²)` for `z = α`, is `Q(α)` (**§ 16**). -/
@[euler "E188, 24"]
theorem derivative2_P : (derivative (derivative (P Δ α s))).eval α = 2 * (Q Δ s).eval α := by
  rw [P]
  simp [derivative_mul, derivative_pow]

theorem natDegree_Q_le : (Q Δ s).natDegree ≤ #s := by
  rw [Q]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prod_of_monic _ _ fun γ _ => monic_X_sub_C γ]
  simp

theorem natDegree_R_le {γ : ℝ} (hγ : γ ∈ s) : (R Δ s γ).natDegree + 1 ≤ #s := by
  have h : (R Δ s γ).natDegree ≤ #(s.erase γ) := natDegree_Q_le (Δ := Δ) (s := s.erase γ)
  have := card_erase_add_one hγ
  omega

/-- The decomposition of `1/P` that Euler looks for in **§ 15**, multiplied by `P`. The second term
is the one that he loses. -/
theorem fractions (hΔ : Δ ≠ 0) (hα : α ∉ s) :
    C (1 / (Q Δ s).eval α) * Q Δ s
      - C ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) * ((X - C α) * Q Δ s)
      + ∑ γ ∈ s, C (1 / ((γ - α) ^ 2 * (R Δ s γ).eval γ)) * ((X - C α) ^ 2 * R Δ s γ) = 1 := by
  have ha := eval_Q_ne hΔ hα
  set a := (Q Δ s).eval α with hadef
  set b := (derivative (Q Δ s)).eval α with hbdef
  set S := ∑ γ ∈ s, C (1 / ((γ - α) ^ 2 * (R Δ s γ).eval γ)) * R Δ s γ with hS
  have hsum : ∑ γ ∈ s, C (1 / ((γ - α) ^ 2 * (R Δ s γ).eval γ)) * ((X - C α) ^ 2 * R Δ s γ)
      = (X - C α) ^ 2 * S := by
    rw [hS, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hsum]
  obtain ⟨H, hH⟩ : (X - C α) ∣ C (1 / a) * Q Δ s - C (b / a ^ 2) * ((X - C α) * Q Δ s) - 1 := by
    rw [dvd_iff_isRoot, IsRoot.def]
    simp [← hadef, ha]
  have hHα : H.eval α = 0 := by
    have h := congrArg (fun p => (derivative p).eval α) hH
    simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, derivative_one, eval_add,
      eval_sub, eval_mul, eval_C, eval_X, sub_self, zero_mul, sub_zero,
      one_mul, zero_add, add_zero, ← hadef, ← hbdef] at h
    rw [← h]; field_simp; ring
  obtain ⟨T, hT⟩ : (X - C α) ∣ H := dvd_iff_isRoot.2 hHα
  have hG : C (1 / a) * Q Δ s - C (b / a ^ 2) * ((X - C α) * Q Δ s) + (X - C α) ^ 2 * S - 1
      = (X - C α) ^ 2 * (T + S) := by linear_combination hH + (X - C α) * hT
  suffices h : T + S = 0 by rw [h, mul_zero] at hG; linear_combination hG
  by_contra hne
  have hSdeg : S = 0 ∨ S.natDegree + 1 ≤ #s := by
    rcases s.eq_empty_or_nonempty with h | h
    · left; rw [hS, h, sum_empty]
    · right
      have : S.natDegree ≤ #s - 1 := natDegree_sum_le_of_forall_le _ _ fun γ hγ =>
        (natDegree_C_mul_le _ _).trans (by have := natDegree_R_le (Δ := Δ) hγ; omega)
      have := h.card_pos
      omega
  have hQ := natDegree_Q_le (Δ := Δ) (s := s)
  have hx2 : ((X - C α) ^ 2 : ℝ[X]).natDegree = 2 := by simp
  have hx1 : (X - C α : ℝ[X]).natDegree = 1 := natDegree_X_sub_C α
  have hdeg : ((X - C α) ^ 2 * (T + S)).natDegree ≤ #s + 1 := by
    rw [← hG]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)) (by simp))
    · exact (natDegree_C_mul_le _ _).trans (by omega)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      omega
    · rcases hSdeg with h | h
      · simp [h]
      · exact natDegree_mul_le.trans (by omega)
  rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero α)) hne, hx2] at hdeg
  refine hne (eq_zero_of_degree_lt_of_eval_finset_eq_zero s
    ((degree_eq_natDegree hne).trans_lt (by exact_mod_cast (by omega : (T + S).natDegree < #s)))
    fun γ hγ => ?_)
  have hγα : γ - α ≠ 0 := fun h => hα (by rwa [← sub_eq_zero.1 h])
  have h := congrArg (eval γ) hG
  have hSγ : S.eval γ = 1 / (γ - α) ^ 2 := by
    rw [hS, ← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom]
    rw [sum_eq_single_of_mem γ hγ fun δ _ hδ => by
      rw [eval_mul, eval_R_of_ne hγ hδ.symm, mul_zero], eval_mul, eval_C]
    have := eval_R_ne (s := s) hΔ γ
    field_simp
  have h0 : (γ - α) ^ 2 * (T + S).eval γ = 0 := by
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_one, eval_Q_root hγ,
      hSγ] at h ⊢
    rw [← h]; field_simp; ring
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 hγα)

end Algebra

/-! ### The functions, their derivatives and the integral parts -/

/-- The infinitely differentiable functions. -/
def Sm : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' hf hg := by
    rw [Set.mem_ofPred_eq] at *
    exact hf.add hg
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact contDiff_const
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq] at *
    exact hf.const_smul c

theorem mem_Sm {f : ℝ → ℝ} : f ∈ Sm ↔ ContDiff ℝ ∞ f := by
  rw [Sm, Submodule.mem_mk]
  exact Set.mem_ofPred_eq ▸ Iff.rfl

theorem smooth (f : Sm) : ContDiff ℝ ∞ (f : ℝ → ℝ) := mem_Sm.1 f.2

theorem diff (f : Sm) : Differentiable ℝ (f : ℝ → ℝ) :=
  (smooth f).differentiable (by simp)

/-- The derivative `d/dx`. -/
noncomputable def D : Sm →ₗ[ℝ] Sm where
  toFun f := ⟨deriv f, mem_Sm.2 (contDiff_infty_iff_deriv.1 (smooth f)).2⟩
  map_add' f g := Subtype.ext <| funext fun x =>
    deriv_add (diff f x) (diff g x)
  map_smul' c f := Subtype.ext <| funext fun x =>
    deriv_const_smul c (diff f x)

theorem D_apply (f : Sm) (x : ℝ) : (D f : ℝ → ℝ) x = deriv (f : ℝ → ℝ) x := rfl

theorem D_pow (n : ℕ) (f : Sm) : ((D ^ n) f : ℝ → ℝ) = iteratedDeriv n (f : ℝ → ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', iteratedDeriv_succ, ← ih]; rfl

/-- `aeval D p y` is the second member `A y + B y' + C y'' + …` of Euler's equation, `A`, `B`, `C`,
… being the coefficients of `p`. -/
@[euler "E188, 24"]
theorem aeval_D (p : ℝ[X]) (y : Sm) (x : ℝ) : (aeval D p y : ℝ → ℝ) x =
    ∑ n ∈ range (p.natDegree + 1), p.coeff n * iteratedDeriv n (y : ℝ → ℝ) x := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, D_pow, smul_eq_mul]

theorem hasDerivAt_integral (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem contDiff_integral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => ∫ t in (0 : ℝ)..x, f t :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_integral f hf.continuous x).differentiableAt, by
    rwa [show deriv (fun x => ∫ t in (0 : ℝ)..x, f t) = f from
      funext fun x => (hasDerivAt_integral f hf.continuous x).deriv]⟩

/-- `e^{kx} ∫ e^{-kx} X dx`, with the constant `c` of the integration. -/
@[euler "E188, 32"]
noncomputable def part (k c : ℝ) (f : Sm) : Sm :=
  ⟨fun x => exp (k * x) * (c + ∫ t in (0 : ℝ)..x, exp (-(k * t)) * (f : ℝ → ℝ) t), by
    have h : ContDiff ℝ ∞ fun t => exp (-(k * t)) * (f : ℝ → ℝ) t :=
      (contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).mul (smooth f)
    exact mem_Sm.2 <| (contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (contDiff_const.add (contDiff_integral h))⟩

theorem part_apply (k c : ℝ) (f : Sm) (x : ℝ) : (part k c f : ℝ → ℝ) x =
    exp (k * x) * (c + ∫ t in (0 : ℝ)..x, exp (-(k * t)) * (f : ℝ → ℝ) t) := rfl

/-- The part of Rule II, `e^{kx} ∫ dx ∫ e^{-kx} X dx`, is `part` taken twice. -/
@[euler "E188, 32"]
theorem part_part (k c c' : ℝ) (f : Sm) (x : ℝ) : (part k c' (part k c f) : ℝ → ℝ) x =
    exp (k * x) * (c' + ∫ u in (0 : ℝ)..x,
      (c + ∫ t in (0 : ℝ)..u, exp (-(k * t)) * (f : ℝ → ℝ) t)) := by
  rw [part_apply]
  congr 2
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [part_apply]
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

theorem aeval_linear (k : ℝ) (y : Sm) : aeval D (X - C k) y = D y - k • y := by
  simp [aeval_C, Module.algebraMap_end_apply]

theorem part_spec (k c : ℝ) (f : Sm) : aeval D (X - C k) (part k c f) = f := by
  rw [aeval_linear]
  ext x
  have hc : Continuous fun t => exp (-(k * t)) * (f : ℝ → ℝ) t := by
    have := (smooth f).continuous
    fun_prop
  have h1 : HasDerivAt (fun x => exp (k * x)) (exp (k * x) * k) x := by
    simpa using ((hasDerivAt_id x).const_mul k).exp
  have h := h1.mul ((hasDerivAt_integral _ hc x).const_add c)
  have h2 : (D (part k c f) : ℝ → ℝ) x = _ := h.deriv
  have h3 : exp (k * x) * exp (-(k * x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2,
    part_apply]
  linear_combination (f : ℝ → ℝ) x * h3

/-- Every solution of `y' - k y = X` is `e^{kx} ∫ e^{-kx} X dx`. -/
theorem eq_part {k : ℝ} {y f : Sm} (h : aeval D (X - C k) y = f) :
    y = part k ((y : ℝ → ℝ) 0) f := by
  set w := y - part k ((y : ℝ → ℝ) 0) f with hw
  have hw' : D w = k • w := by
    rw [← sub_eq_zero, ← aeval_linear, hw, map_sub, h, part_spec, sub_self]
  have hd (x : ℝ) : HasDerivAt (fun x => exp (-(k * x)) * (w : ℝ → ℝ) x) 0 x := by
    have h1 : HasDerivAt (fun x => exp (-(k * x))) (exp (-(k * x)) * -k) x := by
      simpa using ((hasDerivAt_id x).const_mul k).neg.exp
    have h2 : HasDerivAt (w : ℝ → ℝ) (k * (w : ℝ → ℝ) x) x := by
      have := (diff w x).hasDerivAt
      rwa [← D_apply, hw'] at this
    convert h1.mul h2 using 1
    ring
  have h0 : (w : ℝ → ℝ) 0 = 0 := by simp [hw, part_apply]
  have : w = 0 := by
    ext x
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
    simp only [h0, mul_zero] at this
    simpa using this
  exact sub_eq_zero.1 this

/-! ### Rule II -/

variable {Δ α : ℝ} {s : Finset ℝ}

/-- The sum of the parts that Euler's Rules I and II give for `P = (z - α)² Q`; `c`, `c'` and `d γ`
are the constants of integration. -/
@[euler "E188, 32"]
noncomputable def eulerSum (Δ α : ℝ) (s : Finset ℝ) (c c' : ℝ) (d : ℝ → ℝ) (f : Sm) : Sm :=
  (1 / (Q Δ s).eval α) • part α c' (part α c f)
    + ∑ γ ∈ s, (1 / (derivative (P Δ α s)).eval γ) • part γ (d γ) f

/-- The term that is wanting. -/
noncomputable def missing (Δ α : ℝ) (s : Finset ℝ) (c : ℝ) (f : Sm) : Sm :=
  ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) • part α c f

theorem aeval_mul' (p q : ℝ[X]) (y : Sm) : aeval D (p * q) y = aeval D p (aeval D q y) := by
  rw [map_mul]; rfl

theorem aeval_C_mul (a : ℝ) (p : ℝ[X]) (y : Sm) : aeval D (C a * p) y = a • aeval D p y := by
  rw [aeval_mul', aeval_C, Module.algebraMap_end_apply]

theorem fractions_apply (hΔ : Δ ≠ 0) (hα : α ∉ s) (y : Sm) :
    (1 / (Q Δ s).eval α) • aeval D (Q Δ s) y
      - ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) • aeval D ((X - C α) * Q Δ s) y
      + ∑ γ ∈ s, (1 / (derivative (P Δ α s)).eval γ) • aeval D ((X - C α) ^ 2 * R Δ s γ) y
      = y := by
  have h := congrArg (fun p => aeval D p y) (fractions hΔ hα)
  simp only [map_add, map_sub, map_sum, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, aeval_C_mul, map_one, one_apply_eq_self] at h
  rw [sum_congr rfl fun γ hγ => by rw [derivative_P hγ]]
  exact h

theorem P_missing (c : ℝ) (f : Sm) : aeval D (P Δ α s) (missing Δ α s c f) =
    ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) • aeval D ((X - C α) * Q Δ s) f := by
  rw [missing, map_smul, show P Δ α s = (X - C α) * Q Δ s * (X - C α) by rw [P]; ring,
    aeval_mul', part_spec]

/-- With the missing term the sum is a solution, whatever the constants. -/
theorem solution (hΔ : Δ ≠ 0) (hα : α ∉ s) (c c' : ℝ) (d : ℝ → ℝ) (f : Sm) :
    aeval D (P Δ α s) (eulerSum Δ α s c c' d f - missing Δ α s c f) = f := by
  have h1 : aeval D (P Δ α s) (part α c' (part α c f)) = aeval D (Q Δ s) f := by
    rw [show P Δ α s = Q Δ s * (X - C α) * (X - C α) by rw [P]; ring, aeval_mul', part_spec,
      aeval_mul', part_spec]
  have h2 (γ : ℝ) (hγ : γ ∈ s) :
      aeval D (P Δ α s) (part γ (d γ) f) = aeval D ((X - C α) ^ 2 * R Δ s γ) f := by
    rw [show P Δ α s = (X - C α) ^ 2 * R Δ s γ * (X - C γ) by rw [P, ← mul_R hγ]; ring,
      aeval_mul', part_spec]
  rw [map_sub, P_missing, eulerSum, map_add, map_smul, h1, map_sum,
    sum_congr rfl fun γ hγ => by rw [map_smul, h2 γ hγ]]
  conv_rhs => rw [← fractions_apply hΔ hα f]
  abel

/-- **The rule corrected.** If `P = (z - α)² Q`, the integral of `X = A y + B y' + C y'' + …` is the
sum of Euler's parts less `Q'(α)/Q(α)² · e^{αx} ∫ e^{-αx} X dx`, and there is no other. The inner
integral has the same constant in the part of `(z - α)²` and in the new term. -/
@[euler "E188, 24"]
theorem corrected (hΔ : Δ ≠ 0) (hα : α ∉ s) (y f : Sm) : aeval D (P Δ α s) y = f ↔
    ∃ (c c' : ℝ) (d : ℝ → ℝ), y = eulerSum Δ α s c c' d f - missing Δ α s c f := by
  constructor
  · intro h
    have hu := eq_part (k := α) (y := aeval D ((X - C α) * Q Δ s) y) (f := f) (by
      rw [← aeval_mul', ← h, P]; congr 2; ring)
    have hv := eq_part (k := α) (y := aeval D (Q Δ s) y) (aeval_mul' _ _ _).symm
    have hw (γ : ℝ) (hγ : γ ∈ s) := eq_part (k := γ)
      (y := aeval D ((X - C α) ^ 2 * R Δ s γ) y) (f := f) (by
        rw [← aeval_mul', ← h, P, ← mul_R hγ]; congr 2; ring)
    refine ⟨(aeval D ((X - C α) * Q Δ s) y : ℝ → ℝ) 0, (aeval D (Q Δ s) y : ℝ → ℝ) 0,
      fun γ => (aeval D ((X - C α) ^ 2 * R Δ s γ) y : ℝ → ℝ) 0, ?_⟩
    rw [eulerSum, missing, ← hu, ← hv, sum_congr rfl fun γ hγ => by rw [← hw γ hγ]]
    conv_lhs => rw [← fractions_apply hΔ hα y]
    abel
  · rintro ⟨c, c', d, rfl⟩
    exact solution hΔ hα c c' d f

/-- **What Euler's sum gives**, put into the equation: `X + Q'(α)/Q(α)² · Q(d/dx)(X' - α X)`. -/
@[euler "E188, 24"]
theorem euler_error (hΔ : Δ ≠ 0) (hα : α ∉ s) (c c' : ℝ) (d : ℝ → ℝ) (f : Sm) :
    aeval D (P Δ α s) (eulerSum Δ α s c c' d f) = f +
      ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) • aeval D (Q Δ s) (D f - α • f) := by
  have h := solution hΔ hα c c' d f
  rw [map_sub, P_missing, sub_eq_iff_eq_add] at h
  rw [h, mul_comm (X - C α), aeval_mul', aeval_linear]

/-- **When Euler's rule is right**: only if `Q'(α) = 0`, or if `X' - α X` is annulled by `Q`. -/
@[euler "E188, 24"]
theorem euler_iff (hΔ : Δ ≠ 0) (hα : α ∉ s) (c c' : ℝ) (d : ℝ → ℝ) (f : Sm) :
    aeval D (P Δ α s) (eulerSum Δ α s c c' d f) = f ↔
      (derivative (Q Δ s)).eval α = 0 ∨ aeval D (Q Δ s) (D f - α • f) = 0 := by
  rw [euler_error hΔ hα, add_eq_left, smul_eq_zero, div_eq_zero_iff]
  simp [eval_Q_ne hΔ hα]

/-- If `P` has no factor but `(z - α)²`, the rule is right. -/
@[euler "E188, 24"]
theorem euler_square (hΔ : Δ ≠ 0) (α c c' : ℝ) (d : ℝ → ℝ) (f : Sm) :
    aeval D (P Δ α ∅) (eulerSum Δ α ∅ c c' d f) = f :=
  (euler_iff hΔ (notMem_empty α) c c' d f).2 (Or.inl (by simp [Q]))

/-! ### An example -/

theorem iteratedDeriv_exp2 (a : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => a * exp (2 * x)) = fun x => 2 ^ n * (a * exp (2 * x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have h : HasDerivAt (fun x : ℝ => exp (2 * x)) (exp (2 * x) * 2) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).exp
    rw [((h.const_mul a).const_mul (2 ^ n)).deriv, pow_succ]
    ring

/-- `y = 1/2 e^{2x}` satisfies `y''' - 2y'' + y' = e^{2x}`. -/
@[euler "E188, 24"]
theorem example_right (x : ℝ) : let y : ℝ → ℝ := fun x => 1 / 2 * exp (2 * x)
    iteratedDeriv 3 y x - 2 * iteratedDeriv 2 y x + iteratedDeriv 1 y x = exp (2 * x) := by
  simp only [iteratedDeriv_exp2]; ring

/-- For `y''' - 2y'' + y' = e^{2x}`, where `P = z (z - 1)²`, the parts of Euler's rules are
`1/2 e^{2x}` for `z` and `e^x ∫ dx ∫ e^x dx = e^{2x}` for `(z - 1)²`. -/
@[euler "E188, 24"]
theorem example_parts (x : ℝ) :
    exp (0 * x) * (1 / 2 + ∫ t in (0 : ℝ)..x, exp (-(0 * t)) * exp (2 * t)) = 1 / 2 * exp (2 * x) ∧
    exp (1 * x) * (1 + ∫ u in (0 : ℝ)..x, (1 + ∫ t in (0 : ℝ)..u, exp (-(1 * t)) * exp (2 * t)))
      = exp (2 * x) := by
  have h1 (u : ℝ) : ∫ t in (0 : ℝ)..u, exp (-(1 * t)) * exp (2 * t) = exp u - 1 := by
    rw [intervalIntegral.integral_congr (g := exp) fun t _ => by
      simp only [← exp_add]; congr 1; ring, integral_exp, exp_zero]
  constructor
  · have h2 : ∫ t in (0 : ℝ)..x, exp (-(0 * t)) * exp (2 * t) = 1 / 2 * exp (2 * x) - 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun t => exp (2 * t)) fun t _ => by simp,
        intervalIntegral.integral_comp_mul_left (fun t => exp t) two_ne_zero, integral_exp]
      simp; ring
    rw [h2, zero_mul, exp_zero]; ring
  · rw [intervalIntegral.integral_congr (g := exp) fun u _ => by simp only [h1]; ring, integral_exp,
      exp_zero, add_sub_cancel, ← exp_add]
    congr 1; ring

/-- Their sum, `3/2 e^{2x}`, satisfies the equation for no `x`: it gives `3 e^{2x}`. -/
@[euler "E188, 24"]
theorem example_euler (x : ℝ) : let y : ℝ → ℝ := fun x => 3 / 2 * exp (2 * x)
    iteratedDeriv 3 y x - 2 * iteratedDeriv 2 y x + iteratedDeriv 1 y x = 3 * exp (2 * x) ∧
    3 * exp (2 * x) ≠ exp (2 * x) := by
  have := exp_pos (2 * x)
  constructor
  · simp only [iteratedDeriv_exp2]; ring
  · intro h; linarith

theorem iteratedDeriv_exp (a c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => a * exp (c * x)) = fun x => c ^ n * (a * exp (c * x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have h : HasDerivAt (fun x : ℝ => exp (c * x)) (exp (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).exp
    rw [((h.const_mul a).const_mul (c ^ n)).deriv, pow_succ]
    ring

/-- **Rule III**, for `y'''' - 2y''' + 2y' - y = e^{2x}`: `A = -1`, `B = 2`, `C = 0`, `D = -2`,
`E = 1`. The `K` of Rule I for `z + 1` is `B + 2Ck + 3Dkk + 4Ek³ = -8` at `k = -1`, the `K` of
Rule III for `(z - 1)³` is `D + 4Ek = 2` at `k = 1`. The parts: `e^{-x}/(-8) · e^{3x}/3` for the
first, and for the second `e^{x}/2 · u`, where `u = e^{x}` has `u''' = e^{-x} e^{2x}`, so that
`u` is one value of `∫ dx ∫ dx ∫ e^{-x} X dx`. -/
@[euler "E188, 32"]
theorem rule_three_parts (x : ℝ) :
    (2 + 2 * 0 * (-1) + 3 * (-2) * (-1) ^ 2 + 4 * 1 * (-1) ^ 3 : ℝ) = -8 ∧
    (-2 + 4 * 1 * 1 : ℝ) = 2 ∧
    iteratedDeriv 3 (fun x => 1 * exp (1 * x)) x = exp (-(1 * x)) * exp (2 * x) ∧
    exp ((-1) * x) / (-8) * (exp (3 * x) / 3) = -1 / 24 * exp (2 * x) ∧
    exp (1 * x) / 2 * (1 * exp (1 * x)) = 1 / 2 * exp (2 * x) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_exp, ← exp_add, show -(1 * x) + 2 * x = 1 * x by ring]; ring
  · have h : exp ((-1) * x) * exp (3 * x) = exp (2 * x) := by rw [← exp_add]; ring_nf
    rw [show exp ((-1) * x) / (-8) * (exp (3 * x) / 3) = exp ((-1) * x) * exp (3 * x) / (-24) by
      ring, h]
    ring
  · rw [show 2 * x = 1 * x + 1 * x by ring, exp_add]; ring

/-- **Rule III**: the sum of the parts, `11/24 e^{2x}`, gives `11/8 e^{2x}`, not `e^{2x}`; the
solution is `1/3 e^{2x}`. -/
@[euler "E188, 32"]
theorem rule_three_example (x : ℝ) :
    iteratedDeriv 4 (fun x => 11 / 24 * exp (2 * x)) x -
        2 * iteratedDeriv 3 (fun x => 11 / 24 * exp (2 * x)) x +
        2 * iteratedDeriv 1 (fun x => 11 / 24 * exp (2 * x)) x - 11 / 24 * exp (2 * x) =
      11 / 8 * exp (2 * x) ∧ 11 / 8 * exp (2 * x) ≠ exp (2 * x) ∧
    iteratedDeriv 4 (fun x => 1 / 3 * exp (2 * x)) x -
        2 * iteratedDeriv 3 (fun x => 1 / 3 * exp (2 * x)) x +
        2 * iteratedDeriv 1 (fun x => 1 / 3 * exp (2 * x)) x - 1 / 3 * exp (2 * x) =
      exp (2 * x) := by
  have := exp_pos (2 * x)
  refine ⟨?_, ?_, ?_⟩
  · simp only [iteratedDeriv_exp2]; ring
  · intro h; linarith
  · simp only [iteratedDeriv_exp2]; ring

/-- **Rule IV**, for `P = (z − 1)⁴(z + 1) = z⁵ − 3z⁴ + 2z³ + 2zz − 3z + 1` and `X = e^{2x}`: the `K`
of Rule I for `z + 1` is `B + 2Ck + 3Dkk + 4Ek³ + 5Fk⁴ = 16` at `k = −1`, the `K` of Rule IV for
`(z − 1)⁴` is `E + 5Fk = 2` at `k = 1`. The parts: `e^{−x}/16 · e^{3x}/3` and `e^{x}/2 · u`, where
`u = e^{x}` has `u'''' = e^{−x} e^{2x}`. -/
@[euler "E188, 32"]
theorem rule_four_parts (x : ℝ) :
    (-3 + 2 * 2 * (-1) + 3 * 2 * (-1) ^ 2 + 4 * (-3) * (-1) ^ 3 + 5 * 1 * (-1) ^ 4 : ℝ) = 16 ∧
    (-3 + 5 * 1 * 1 : ℝ) = 2 ∧
    iteratedDeriv 4 (fun x => 1 * exp (1 * x)) x = exp (-(1 * x)) * exp (2 * x) ∧
    exp ((-1) * x) / 16 * (exp (3 * x) / 3) = 1 / 48 * exp (2 * x) ∧
    exp (1 * x) / 2 * (1 * exp (1 * x)) = 1 / 2 * exp (2 * x) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_exp, ← exp_add, show -(1 * x) + 2 * x = 1 * x by ring]; ring
  · have h : exp ((-1) * x) * exp (3 * x) = exp (2 * x) := by rw [← exp_add]; ring_nf
    rw [show exp ((-1) * x) / 16 * (exp (3 * x) / 3) = exp ((-1) * x) * exp (3 * x) / 48 by
      ring, h]
    ring
  · rw [show 2 * x = 1 * x + 1 * x by ring, exp_add]; ring

/-- **Rule IV**: the sum of the parts, `25/48 e^{2x}`, gives `25/16 e^{2x}`, not `e^{2x}`; the
solution is `1/3 e^{2x}`. -/
@[euler "E188, 32"]
theorem rule_four_example (x : ℝ) :
    let L : (ℝ → ℝ) → ℝ := fun y => iteratedDeriv 5 y x - 3 * iteratedDeriv 4 y x +
      2 * iteratedDeriv 3 y x + 2 * iteratedDeriv 2 y x - 3 * iteratedDeriv 1 y x + y x
    L (fun x => 25 / 48 * exp (2 * x)) = 25 / 16 * exp (2 * x) ∧
      25 / 16 * exp (2 * x) ≠ exp (2 * x) ∧ L (fun x => 1 / 3 * exp (2 * x)) = exp (2 * x) := by
  have := exp_pos (2 * x)
  refine ⟨?_, ?_, ?_⟩
  · simp only [iteratedDeriv_exp2]; ring
  · intro h; linarith
  · simp only [iteratedDeriv_exp2]; ring

theorem hasDerivAt_exp_sin (x : ℝ) :
    HasDerivAt (fun x => exp x * sin x) (exp x * sin x + exp x * cos x) x :=
  (hasDerivAt_exp x).mul (hasDerivAt_sin x)

theorem hasDerivAt_exp_cos (x : ℝ) :
    HasDerivAt (fun x => exp x * cos x) (exp x * cos x - exp x * sin x) x := by
  refine ((hasDerivAt_exp x).mul (hasDerivAt_cos x)).congr_deriv ?_
  ring

theorem deriv_exp_sin : deriv (fun x => exp x * sin x) = fun x => exp x * sin x + exp x * cos x :=
  funext fun x => (hasDerivAt_exp_sin x).deriv

theorem deriv_exp_cos : deriv (fun x => exp x * cos x) = fun x => exp x * cos x - exp x * sin x :=
  funext fun x => (hasDerivAt_exp_cos x).deriv

/-- The two double integrals of Rule VI for `X = e^{x}`, `k = 1`, `Φ = 90°`: `e^{x} sin x / 2`
has the second derivative `e^{x} cos x`, and `−e^{x} cos x / 2` has `e^{x} sin x`. -/
theorem rule_six_integrals :
    iteratedDeriv 2 (fun x => exp x * sin x / 2) = (fun x => exp x * cos x) ∧
    iteratedDeriv 2 (fun x => -(exp x * cos x) / 2) = (fun x => exp x * sin x) := by
  have e1 : deriv (fun x => exp x * sin x / 2) = fun x => (exp x * sin x + exp x * cos x) / 2 :=
    funext fun x => ((hasDerivAt_exp_sin x).div_const 2).deriv
  have e2 : deriv (fun x => -(exp x * cos x) / 2) =
      fun x => -(exp x * cos x - exp x * sin x) / 2 :=
    funext fun x => ((hasDerivAt_exp_cos x).neg.div_const 2).deriv
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, e1]
    funext x
    have h : HasDerivAt (fun x => (exp x * sin x + exp x * cos x) / 2)
        ((exp x * sin x + exp x * cos x + (exp x * cos x - exp x * sin x)) / 2) x :=
      ((hasDerivAt_exp_sin x).add (hasDerivAt_exp_cos x)).div_const 2
    rw [h.deriv]
    ring
  · rw [iteratedDeriv_succ, iteratedDeriv_one, e2]
    funext x
    have h : HasDerivAt (fun x => -(exp x * cos x - exp x * sin x) / 2)
        (-(exp x * cos x - exp x * sin x - (exp x * sin x + exp x * cos x)) / 2) x :=
      ((hasDerivAt_exp_cos x).sub (hasDerivAt_exp_sin x)).neg.div_const 2
    rw [h.deriv]
    ring

/-- **Rule VI**, for `P = (zz + 1)²(z + 1) = z⁵ + z⁴ + 2z³ + 2zz + z + 1` and `X = e^{x}`: `k = 1`,
`Φ = 90°`, so `M = C + 3Dk cos Φ + 6Ekk cos 2Φ + 10Fk³ cos 3Φ = −4` and
`N = 3Dk sin Φ + 6Ekk sin 2Φ + 10Fk³ sin 3Φ = −4`. With the double integrals of
`rule_six_integrals` the part of Rule VI is `−e^{x}/8`; that of Rule I for `z + 1`, with `K = 4`,
is `e^{−x}/4 · e^{2x}/2 = e^{x}/8`. Their sum is `0`, which is no solution; `e^{x}/8` is one. -/
@[euler "E188, 33"]
theorem rule_six_example (x : ℝ) :
    (2 + 3 * 2 * cos (π / 2) + 6 * 1 * cos π + 10 * 1 * cos (3 * π / 2) : ℝ) = -4 ∧
    (3 * 2 * sin (π / 2) + 6 * 1 * sin π + 10 * 1 * sin (3 * π / 2) : ℝ) = -4 ∧
    2 / ((-4) ^ 2 + (-4) ^ 2) * ((-4 * cos x + -4 * sin x) * (exp x * sin x / 2) +
      (-4 * sin x - -4 * cos x) * (-(exp x * cos x) / 2)) = -(exp x / 8) ∧
    (1 + 2 * 2 * (-1) + 3 * 2 * (-1) ^ 2 + 4 * 1 * (-1) ^ 3 + 5 * 1 * (-1) ^ 4 : ℝ) = 4 ∧
    exp (-x) / 4 * (exp (2 * x) / 2) = exp x / 8 ∧
    (let L : (ℝ → ℝ) → ℝ := fun y => iteratedDeriv 5 y x + iteratedDeriv 4 y x +
      2 * iteratedDeriv 3 y x + 2 * iteratedDeriv 2 y x + iteratedDeriv 1 y x + y x
    L (fun _ => 0) = 0 ∧ L (fun x => 1 / 8 * exp (1 * x)) = exp x) := by
  have c3 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have s3 : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [cos_pi_div_two, cos_pi, c3]; norm_num
  · rw [sin_pi_div_two, sin_pi, s3]; norm_num
  · have := sin_sq_add_cos_sq x
    linear_combination (-(exp x) / 8) * this
  · rw [show exp (-x) / 4 * (exp (2 * x) / 2) = exp (-x) * exp (2 * x) / 8 by ring, ← exp_add]
    ring_nf
  · simp
  · simp only [iteratedDeriv_exp]
    ring_nf

theorem deriv_ab (a b : ℝ) :
    deriv (fun x => a * (exp x * sin x) + b * (exp x * cos x)) =
      fun x => (a - b) * (exp x * sin x) + (a + b) * (exp x * cos x) :=
  funext fun x => (((hasDerivAt_exp_sin x).const_mul a).add
    ((hasDerivAt_exp_cos x).const_mul b)).deriv.trans (by ring)

/-- The two triple integrals of Rule VII for `X = e^{x}`, `k = 1`, `Φ = 90°`:
`e^{x}(sin x − cos x)/4` has the third derivative `e^{x} cos x`, and `−e^{x}(sin x + cos x)/4` has
`e^{x} sin x`. -/
theorem rule_seven_integrals :
    iteratedDeriv 3 (fun x => 1 / 4 * (exp x * sin x) + -1 / 4 * (exp x * cos x)) =
      (fun x => exp x * cos x) ∧
    iteratedDeriv 3 (fun x => -1 / 4 * (exp x * sin x) + -1 / 4 * (exp x * cos x)) =
      (fun x => exp x * sin x) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, deriv_ab, deriv_ab, deriv_ab]
    funext x
    ring

/-- **Rule VII**, for `P = (zz + 1)³(z + 1) = z⁷ + z⁶ + 3z⁵ + 3z⁴ + 3z³ + 3zz + z + 1` and
`X = e^{x}`: `k = 1`, `Φ = 90°`, so `M = D + 4Ek cos Φ + 10Fkk cos 2Φ + 20Gk³ cos 3Φ +
35Hk⁴ cos 4Φ = 8` and `N = 4Ek sin Φ + 10Fkk sin 2Φ + 20Gk³ sin 3Φ + 35Hk⁴ sin 4Φ = −8`. With the
triple integrals of `rule_seven_integrals` the part of Rule VII is `−e^{x}/16`; that of Rule I for
`z + 1`, with `K = 8`, is `e^{x}/16`. Their sum is again `0`; `e^{x}/16` is the solution. -/
@[euler "E188, 33"]
theorem rule_seven_example (x : ℝ) :
    (3 + 4 * 3 * cos (π / 2) + 10 * 3 * cos π + 20 * 1 * cos (3 * π / 2) +
      35 * 1 * cos (2 * π) : ℝ) = 8 ∧
    (4 * 3 * sin (π / 2) + 10 * 3 * sin π + 20 * 1 * sin (3 * π / 2) +
      35 * 1 * sin (2 * π) : ℝ) = -8 ∧
    2 / (8 ^ 2 + (-8) ^ 2) * ((8 * cos x + -8 * sin x) *
        (1 / 4 * (exp x * sin x) + -1 / 4 * (exp x * cos x)) +
      (8 * sin x - -8 * cos x) * (-1 / 4 * (exp x * sin x) + -1 / 4 * (exp x * cos x))) =
        -(exp x / 16) ∧
    (1 + 2 * 3 * (-1) + 3 * 3 * (-1) ^ 2 + 4 * 3 * (-1) ^ 3 + 5 * 3 * (-1) ^ 4 +
      6 * 1 * (-1) ^ 5 + 7 * 1 * (-1) ^ 6 : ℝ) = 8 ∧
    exp (-x) / 8 * (exp (2 * x) / 2) = exp x / 16 ∧
    (let L : (ℝ → ℝ) → ℝ := fun y => iteratedDeriv 7 y x + iteratedDeriv 6 y x +
      3 * iteratedDeriv 5 y x + 3 * iteratedDeriv 4 y x + 3 * iteratedDeriv 3 y x +
      3 * iteratedDeriv 2 y x + iteratedDeriv 1 y x + y x
    L (fun x => 1 / 16 * exp (1 * x)) = exp x) := by
  have c3 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have s3 : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [cos_pi_div_two, cos_pi, c3, cos_two_pi]; norm_num
  · rw [sin_pi_div_two, sin_pi, s3, sin_two_pi]; norm_num
  · have := sin_sq_add_cos_sq x
    linear_combination (-(exp x) / 16) * this
  · rw [show exp (-x) / 8 * (exp (2 * x) / 2) = exp (-x) * exp (2 * x) / 16 by ring, ← exp_add]
    ring_nf
  · simp only [iteratedDeriv_exp]
    ring_nf


/-! ### Rule V -/

section RuleV

/-- Euler's `M = B + 2Ck cos Φ + 3Dkk cos 2Φ + 4Ek³ cos 3Φ + …` for `P = A + Bz + Czz + Dz³ + …`. -/
noncomputable def eulerM (p : ℝ[X]) (k Φ : ℝ) : ℝ :=
  ∑ n ∈ range (p.natDegree + 1), (n + 1) * p.coeff (n + 1) * k ^ n * cos (n * Φ)

/-- Euler's `N = 2Ck sin Φ + 3Dkk sin 2Φ + 4Ek³ sin 3Φ + …`. -/
noncomputable def eulerN (p : ℝ[X]) (k Φ : ℝ) : ℝ :=
  ∑ n ∈ range (p.natDegree + 1), (n + 1) * p.coeff (n + 1) * k ^ n * sin (n * Φ)

/-- `M + N √−1 = P'(α)` for `α = k(cos Φ + √−1 sin Φ)` (**§ 19**). -/
theorem eulerM_add_eulerN (p : ℝ[X]) (k Φ : ℝ) :
    (eulerM p k Φ : ℂ) + eulerN p k Φ * Complex.I =
      aeval ((k : ℂ) * (Complex.cos Φ + Complex.sin Φ * Complex.I)) (derivative p) := by
  rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℝ ℂ) (n := p.natDegree + 1)
    (natDegree_derivative_le p |>.trans_lt (by omega))]
  simp only [eulerM, eulerN, Complex.ofReal_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_derivative, mul_pow, Complex.cos_add_sin_mul_I_pow, Complex.coe_algebraMap]
  push_cast
  ring

theorem contDiff_integral_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => ∫ t in (0 : ℝ)..x, exp (-(a * t)) * f t * g (b * t) :=
  contDiff_integral (by fun_prop)

/-- `e^{ax}((M cos bx + N sin bx) ∫ e^{-ax} X cos bx dx
+ (M sin bx − N cos bx) ∫ e^{-ax} X sin bx dx)`, with the constants `c₁`, `c₂` of the two
integrations. -/
noncomputable def pairU (a b M N c₁ c₂ : ℝ) (f : Sm) : Sm :=
  ⟨fun x => exp (a * x) *
    ((M * cos (b * x) + N * sin (b * x)) *
        (c₁ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * cos (b * t)) +
      (M * sin (b * x) - N * cos (b * x)) *
        (c₂ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * sin (b * t))), by
    have h1 := contDiff_integral_mul (smooth f) a b contDiff_cos
    have h2 := contDiff_integral_mul (smooth f) a b contDiff_sin
    exact mem_Sm.2 (by fun_prop)⟩

/-- Its companion, `e^{ax}((N cos bx − M sin bx) ∫ e^{-ax} X cos bx dx
+ (M cos bx + N sin bx) ∫ e^{-ax} X sin bx dx)`. -/
noncomputable def pairW (a b M N c₁ c₂ : ℝ) (f : Sm) : Sm :=
  ⟨fun x => exp (a * x) *
    ((N * cos (b * x) - M * sin (b * x)) *
        (c₁ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * cos (b * t)) +
      (M * cos (b * x) + N * sin (b * x)) *
        (c₂ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * sin (b * t))), by
    have h1 := contDiff_integral_mul (smooth f) a b contDiff_cos
    have h2 := contDiff_integral_mul (smooth f) a b contDiff_sin
    exact mem_Sm.2 (by fun_prop)⟩

theorem hasDerivAt_pair (a b c₁ c₂ : ℝ) (f : Sm) {g₁ g₂ : ℝ → ℝ} {g₁' g₂' x : ℝ}
    (h₁ : HasDerivAt g₁ g₁' x) (h₂ : HasDerivAt g₂ g₂' x) :
    HasDerivAt (fun x => exp (a * x) *
      (g₁ x * (c₁ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * cos (b * t)) +
        g₂ x * (c₂ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * sin (b * t))))
      (a * (exp (a * x) *
        (g₁ x * (c₁ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * cos (b * t)) +
          g₂ x * (c₂ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * sin (b * t)))) +
        exp (a * x) *
        (g₁' * (c₁ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * cos (b * t)) +
          g₂' * (c₂ + ∫ t in (0 : ℝ)..x, exp (-(a * t)) * (f : ℝ → ℝ) t * sin (b * t))) +
        (f : ℝ → ℝ) x * (g₁ x * cos (b * x) + g₂ x * sin (b * x))) x := by
  have hf := (smooth f).continuous
  have hc : Continuous fun t => exp (-(a * t)) * (f : ℝ → ℝ) t * cos (b * t) := by fun_prop
  have hs : Continuous fun t => exp (-(a * t)) * (f : ℝ → ℝ) t * sin (b * t) := by fun_prop
  have he : HasDerivAt (fun x => exp (a * x)) (exp (a * x) * a) x := by
    simpa using ((hasDerivAt_id x).const_mul a).exp
  have h := he.mul ((h₁.mul ((hasDerivAt_integral _ hc x).const_add c₁)).add
    (h₂.mul ((hasDerivAt_integral _ hs x).const_add c₂)))
  have h3 : exp (a * x) * exp (-(a * x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  simp only [Pi.add_apply, Pi.mul_apply] at h
  refine h.congr_deriv ?_
  linear_combination ((f : ℝ → ℝ) x * (g₁ x * cos (b * x) + g₂ x * sin (b * x))) * h3

theorem hasDerivAt_cos_mul (b x : ℝ) : HasDerivAt (fun x => cos (b * x)) (-sin (b * x) * b) x := by
  simpa using ((hasDerivAt_id x).const_mul b).cos

theorem hasDerivAt_sin_mul (b x : ℝ) : HasDerivAt (fun x => sin (b * x)) (cos (b * x) * b) x := by
  simpa using ((hasDerivAt_id x).const_mul b).sin

theorem D_pairU (a b M N c₁ c₂ : ℝ) (f : Sm) :
    D (pairU a b M N c₁ c₂ f) = a • pairU a b M N c₁ c₂ f + b • pairW a b M N c₁ c₂ f + M • f := by
  ext x
  have h : HasDerivAt (pairU a b M N c₁ c₂ f : ℝ → ℝ) _ x := hasDerivAt_pair a b c₁ c₂ f
    (((hasDerivAt_cos_mul b x).const_mul M).add ((hasDerivAt_sin_mul b x).const_mul N))
    (((hasDerivAt_sin_mul b x).const_mul M).sub ((hasDerivAt_cos_mul b x).const_mul N))
  rw [D_apply, h.deriv]
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pairU, pairW]
  have := sin_sq_add_cos_sq (b * x)
  linear_combination (M * (f : ℝ → ℝ) x) * this

theorem D_pairW (a b M N c₁ c₂ : ℝ) (f : Sm) :
    D (pairW a b M N c₁ c₂ f) = a • pairW a b M N c₁ c₂ f - b • pairU a b M N c₁ c₂ f + N • f := by
  ext x
  have h : HasDerivAt (pairW a b M N c₁ c₂ f : ℝ → ℝ) _ x := hasDerivAt_pair a b c₁ c₂ f
    (((hasDerivAt_cos_mul b x).const_mul N).sub ((hasDerivAt_sin_mul b x).const_mul M))
    (((hasDerivAt_cos_mul b x).const_mul M).add ((hasDerivAt_sin_mul b x).const_mul N))
  rw [D_apply, h.deriv]
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, pairU, pairW]
  have := sin_sq_add_cos_sq (b * x)
  linear_combination (N * (f : ℝ → ℝ) x) * this

/-- Euler's trinomial factor `zz − 2kz cos Φ + kk`. -/
noncomputable def trinomial (k Φ : ℝ) : ℝ[X] := X ^ 2 - C (2 * k * cos Φ) * X + C (k ^ 2)

theorem aeval_trinomial (k Φ : ℝ) (y : Sm) :
    aeval D (trinomial k Φ) y = D (D y) - (2 * k * cos Φ) • D y + k ^ 2 • y := by
  simp [trinomial, aeval_C, Module.algebraMap_end_apply, pow_two]
  module

/-- The part of Rule V, `2e^{kx cos Φ}/(MM + NN) · {…}`; see `ruleV_apply`. -/
noncomputable def ruleV (k Φ M N c₁ c₂ : ℝ) (f : Sm) : Sm :=
  (2 / (M ^ 2 + N ^ 2)) • pairU (k * cos Φ) (k * sin Φ) M N c₁ c₂ f

/-- The numerator `L` of the partial fraction `L/(zz − 2kz cos Φ + kk)` that Rule V integrates. -/
noncomputable def ruleVnum (k Φ M N : ℝ) : ℝ[X] :=
  C (2 / (M ^ 2 + N ^ 2)) * (C M * (X - C (k * cos Φ)) + C (N * (k * sin Φ)))

theorem trinomial_ruleV (k Φ M N c₁ c₂ : ℝ) (f : Sm) :
    aeval D (trinomial k Φ) (ruleV k Φ M N c₁ c₂ f) = aeval D (ruleVnum k Φ M N) f := by
  rw [aeval_trinomial, ruleV, map_smul, map_smul, ruleVnum, aeval_C_mul]
  simp only [map_add, map_mul, aeval_C, aeval_X, map_sub, Module.algebraMap_end_apply,
    LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply]
  have hU := D_pairU (k * cos Φ) (k * sin Φ) M N c₁ c₂ f
  have hW := D_pairW (k * cos Φ) (k * sin Φ) M N c₁ c₂ f
  have hDU := congrArg D hU
  simp only [map_add, map_smul] at hDU
  have hk : k ^ 2 = (k * cos Φ) ^ 2 + (k * sin Φ) ^ 2 := by
    have := sin_sq_add_cos_sq Φ
    linear_combination (-k ^ 2) * this
  rw [hDU, hW, hU]
  linear_combination (norm := module)
    (2 / (M ^ 2 + N ^ 2)) • hk • pairU (k * cos Φ) (k * sin Φ) M N c₁ c₂ f

/-- **Rule V (§ 22, p. 33; § 20, p. 30)**, the part of a factor `zz − 2kz cos Φ + kk` as printed:
`2e^{kx cos Φ}/(MM + NN) · {(M cos(kx sin Φ) + N sin(kx sin Φ)) ∫ e^{-kx cos Φ} X dx cos(kx sin Φ)
+ (M sin(kx sin Φ) − N cos(kx sin Φ)) ∫ e^{-kx cos Φ} X dx sin(kx sin Φ)}`, with the constants
`c₁`, `c₂` of the two integrations. -/
@[euler "E188, 33"]
theorem ruleV_apply (k Φ M N c₁ c₂ : ℝ) (f : Sm) (x : ℝ) : (ruleV k Φ M N c₁ c₂ f : ℝ → ℝ) x =
    2 * exp (k * cos Φ * x) / (M ^ 2 + N ^ 2) *
      ((M * cos (k * sin Φ * x) + N * sin (k * sin Φ * x)) *
          (c₁ + ∫ t in (0 : ℝ)..x, exp (-(k * cos Φ * t)) * (f : ℝ → ℝ) t * cos (k * sin Φ * t)) +
        (M * sin (k * sin Φ * x) - N * cos (k * sin Φ * x)) *
          (c₂ + ∫ t in (0 : ℝ)..x,
            exp (-(k * cos Φ * t)) * (f : ℝ → ℝ) t * sin (k * sin Φ * t))) := by
  simp only [ruleV, pairU, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

variable {k Φ : ℝ}

/-- `P = (zz − 2kz cos Φ + kk) Q`, with `Q = Δ (z − γ)(z − δ)…` as in Rule II. -/
noncomputable def PV (Δ k Φ : ℝ) (s : Finset ℝ) : ℝ[X] := trinomial k Φ * Q Δ s

theorem eval_trinomial_pos (hb : k * sin Φ ≠ 0) (γ : ℝ) : 0 < (trinomial k Φ).eval γ := by
  have h : (trinomial k Φ).eval γ = (γ - k * cos Φ) ^ 2 + (k * sin Φ) ^ 2 := by
    simp only [trinomial, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    have := sin_sq_add_cos_sq Φ
    linear_combination (-k ^ 2) * this
  rw [h]
  have := pow_pos (abs_pos.2 hb) 2
  rw [sq_abs] at this
  positivity

/-- Euler's `K` of Rule I for a factor `z − γ` of `Q`. -/
theorem derivative_PV {γ : ℝ} (hγ : γ ∈ s) :
    (derivative (PV Δ k Φ s)).eval γ = (trinomial k Φ).eval γ * (R Δ s γ).eval γ := by
  rw [PV, ← mul_R hγ]
  simp [derivative_mul]

theorem natDegree_trinomial_le : (trinomial k Φ).natDegree ≤ 2 := by
  rw [trinomial]; compute_degree

theorem natDegree_ruleVnum_le (M N : ℝ) : (ruleVnum k Φ M N).natDegree ≤ 1 := by
  rw [ruleVnum]; compute_degree

theorem aeval_root_trinomial :
    aeval ((k * cos Φ : ℝ) + (k * sin Φ : ℝ) * Complex.I : ℂ) (trinomial k Φ) = 0 := by
  have h' : ((sin Φ : ℝ) : ℂ) ^ 2 + ((cos Φ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast sin_sq_add_cos_sq Φ
  simp only [trinomial, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Complex.coe_algebraMap]
  push_cast at h' ⊢
  linear_combination (-(k : ℂ) ^ 2) * h' + ((k : ℂ) * Complex.sin Φ) ^ 2 * Complex.I_sq

theorem derivative_trinomial : derivative (trinomial k Φ) = C 2 * X - C (2 * k * cos Φ) := by
  rw [trinomial]
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_C]
  simp

theorem aeval_root_derivative_trinomial :
    aeval ((k * cos Φ : ℝ) + (k * sin Φ : ℝ) * Complex.I : ℂ) (derivative (trinomial k Φ)) =
      2 * (k * sin Φ : ℝ) * Complex.I := by
  simp only [derivative_trinomial, map_sub, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
  push_cast
  ring

theorem aeval_root_Q_ne (hΔ : Δ ≠ 0) (hb : k * sin Φ ≠ 0) :
    aeval ((k * cos Φ : ℝ) + (k * sin Φ : ℝ) * Complex.I : ℂ) (Q Δ s) ≠ 0 := by
  simp only [Q, map_mul, aeval_C, map_prod, map_sub, aeval_X, Complex.coe_algebraMap]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 hΔ) (prod_ne_zero_iff.2 fun γ _ h => hb ?_)
  have := congrArg Complex.im h
  simpa only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero, mul_one, zero_add,
    add_zero, sub_zero] using this


/-- `M + N √−1` is `P'(α)`, and `P'(α) = 2k sin Φ √−1 · Q(α)` (**§§ 19–20**). -/
theorem eulerMN_PV :
    (eulerM (PV Δ k Φ s) k Φ : ℂ) + eulerN (PV Δ k Φ s) k Φ * Complex.I =
      2 * (k * sin Φ : ℝ) * Complex.I *
        aeval ((k * cos Φ : ℝ) + (k * sin Φ : ℝ) * Complex.I : ℂ) (Q Δ s) := by
  rw [eulerM_add_eulerN, show (k : ℂ) * (Complex.cos Φ + Complex.sin Φ * Complex.I) =
    (k * cos Φ : ℝ) + (k * sin Φ : ℝ) * Complex.I by push_cast; ring, PV, derivative_mul, map_add,
    map_mul, map_mul, aeval_root_trinomial, aeval_root_derivative_trinomial, zero_mul, add_zero]

theorem eulerMN_ne (hΔ : Δ ≠ 0) (hb : k * sin Φ ≠ 0) :
    eulerM (PV Δ k Φ s) k Φ ^ 2 + eulerN (PV Δ k Φ s) k Φ ^ 2 ≠ 0 := by
  intro h
  have hMN := eulerMN_PV (Δ := Δ) (k := k) (Φ := Φ) (s := s)
  have hM : eulerM (PV Δ k Φ s) k Φ = 0 := by nlinarith
  have hN : eulerN (PV Δ k Φ s) k Φ = 0 := by nlinarith
  rw [hM, hN] at hMN
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hMN
  have h2 : (2 : ℂ) * (k * sin Φ : ℝ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hb)) Complex.I_ne_zero
  exact aeval_root_Q_ne (s := s) hΔ hb ((mul_eq_zero.1 hMN.symm).resolve_left h2)

theorem aeval_root_ruleVnum (hΔ : Δ ≠ 0) (hb : k * sin Φ ≠ 0) :
    aeval ((k * cos Φ : ℝ) + (k * sin Φ : ℝ) * Complex.I : ℂ)
        (ruleVnum k Φ (eulerM (PV Δ k Φ s) k Φ) (eulerN (PV Δ k Φ s) k Φ)) *
      aeval ((k * cos Φ : ℝ) + (k * sin Φ : ℝ) * Complex.I : ℂ) (Q Δ s) = 1 := by
  have hMN := eulerMN_PV (Δ := Δ) (k := k) (Φ := Φ) (s := s)
  have hz := aeval_root_Q_ne (s := s) hΔ hb
  simp only [ruleVnum, map_mul, map_add, map_sub, aeval_C, aeval_X, Complex.coe_algebraMap]
  set M := eulerM (PV Δ k Φ s) k Φ
  set N := eulerN (PV Δ k Φ s) k Φ
  set z := aeval ((k * cos Φ : ℝ) + (k * sin Φ : ℝ) * Complex.I : ℂ) (Q Δ s)
  set b := k * sin Φ
  have hMN0 : M ^ 2 + N ^ 2 ≠ 0 := eulerMN_ne hΔ hb
  have hMN0' : (M : ℂ) ^ 2 + (N : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hMN0
  have key : (2 : ℂ) * (M * (b * Complex.I) + N * b) * z = M ^ 2 + N ^ 2 := by
    linear_combination (Complex.I * (M * Complex.I + N)) * hMN -
      (M * N * Complex.I + M ^ 2 + N ^ 2 - 2 * b * z * (M * Complex.I + N)) * Complex.I_sq
  push_cast
  rw [add_sub_cancel_left]
  field_simp
  have hb' : (b : ℂ) = k * Complex.sin Φ := by simp [b]
  linear_combination key - (2 * N * z) * hb'

/-- The decomposition of `1/P` into the fractions of Rules I and V, multiplied by `P`. -/
theorem fractionsV (hΔ : Δ ≠ 0) (hb : k * sin Φ ≠ 0) :
    Q Δ s * ruleVnum k Φ (eulerM (PV Δ k Φ s) k Φ) (eulerN (PV Δ k Φ s) k Φ) +
      ∑ γ ∈ s, C (1 / (derivative (PV Δ k Φ s)).eval γ) * (trinomial k Φ * R Δ s γ) = 1 := by
  set L := ruleVnum k Φ (eulerM (PV Δ k Φ s) k Φ) (eulerN (PV Δ k Φ s) k Φ) with hL
  set F := Q Δ s * L +
      ∑ γ ∈ s, C (1 / (derivative (PV Δ k Φ s)).eval γ) * (trinomial k Φ * R Δ s γ) - 1 with hF
  rw [← sub_eq_zero, ← hF]
  set α : ℂ := (k * cos Φ : ℝ) + (k * sin Φ : ℝ) * Complex.I with hα
  have hαF : aeval α F = 0 := by
    have h := aeval_root_ruleVnum (s := s) hΔ hb
    rw [← hα, ← hL] at h
    have hT0 : aeval α (trinomial k Φ) = 0 := aeval_root_trinomial
    simp only [hF, map_sub, map_add, map_mul, map_sum, aeval_C, hT0, zero_mul, mul_zero,
      sum_const_zero, add_zero, map_one]
    rw [mul_comm, h, sub_self]
  have hre (γ : ℝ) : α ≠ (γ : ℂ) := fun h => hb (by
    have := congrArg Complex.im h
    simpa only [hα, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] using this)
  have hcj : α ≠ (starRingEnd ℂ) α := fun h => hb (by
    have := congrArg Complex.im h
    simp only [hα, Complex.conj_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at this
    linarith)
  have hcre (γ : ℝ) : (starRingEnd ℂ) α ≠ (γ : ℂ) := fun h =>
    hre γ (by rw [← Complex.conj_conj α, h, Complex.conj_ofReal])
  refine (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).1
    (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      (insert α (insert ((starRingEnd ℂ) α) (s.image ((↑) : ℝ → ℂ)))) ?_ ?_)
  · intro z hz
    rw [eval_map_algebraMap]
    simp only [mem_insert, mem_image] at hz
    rcases hz with rfl | rfl | ⟨γ, hγ, rfl⟩
    · exact hαF
    · rw [← Complex.conjAe_coe, aeval_algHom_apply, hαF, map_zero]
    · rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _
        (algebraMap ℝ ℂ).injective]
      have hT := (eval_trinomial_pos hb γ).ne'
      have hR := eval_R_ne (s := s) hΔ γ
      simp only [hF, eval_sub, eval_add, eval_mul, eval_finsetSum, eval_C, eval_one,
        eval_Q_root hγ, zero_mul]
      rw [sum_eq_single_of_mem γ hγ fun δ _ hδ => by
        rw [eval_R_of_ne hγ hδ.symm, mul_zero, mul_zero], derivative_PV hγ]
      field_simp
      ring
  · rw [natDegree_map, card_insert_of_notMem, card_insert_of_notMem,
      card_image_of_injective _ Complex.ofReal_injective]
    · have hQ := natDegree_Q_le (Δ := Δ) (s := s)
      have hL1 : L.natDegree ≤ 1 := natDegree_ruleVnum_le _ _
      have hT := natDegree_trinomial_le (k := k) (Φ := Φ)
      suffices F.natDegree ≤ #s + 1 by omega
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (by omega)) ?_)) (by simp))
      refine natDegree_sum_le_of_forall_le _ _ fun γ hγ => (natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans ?_)
      have := natDegree_R_le (Δ := Δ) hγ
      omega
    · simp only [mem_image, not_exists, not_and]
      exact fun γ _ h => hcre γ h.symm
    · simp only [mem_insert, mem_image, not_or, not_exists, not_and]
      exact ⟨hcj, fun γ _ h => hre γ h.symm⟩

/-- The sum of the parts that Rules I and V give for `P = (zz − 2kz cos Φ + kk) Q`; `c₁`, `c₂` and
`d γ` are the constants of integration. -/
@[euler "E188, 33"]
noncomputable def eulerSumV (Δ k Φ : ℝ) (s : Finset ℝ) (c₁ c₂ : ℝ) (d : ℝ → ℝ) (f : Sm) : Sm :=
  ruleV k Φ (eulerM (PV Δ k Φ s) k Φ) (eulerN (PV Δ k Φ s) k Φ) c₁ c₂ f
    + ∑ γ ∈ s, (1 / (derivative (PV Δ k Φ s)).eval γ) • part γ (d γ) f

/-- **Rule V (§ 22, p. 33).** If `P = A + Bz + Czz + … = (zz − 2kz cos Φ + kk) Q`, where
`k sin Φ ≠ 0` and `Q` has distinct real roots, the part of Rule V, with
`M = B + 2Ck cos Φ + 3Dkk cos 2Φ + …` and `N = 2Ck sin Φ + 3Dkk sin 2Φ + …`, added to the parts of
Rule I for the factors of `Q`, satisfies `X = A y + B y' + C y'' + …`, whatever the constants of
integration. The rule is right as printed. -/
@[euler "E188, 33"]
theorem rule_five (hΔ : Δ ≠ 0) (hb : k * sin Φ ≠ 0) (c₁ c₂ : ℝ) (d : ℝ → ℝ) (f : Sm) :
    aeval D (PV Δ k Φ s) (eulerSumV Δ k Φ s c₁ c₂ d f) = f := by
  have hV : aeval D (PV Δ k Φ s)
      (ruleV k Φ (eulerM (PV Δ k Φ s) k Φ) (eulerN (PV Δ k Φ s) k Φ) c₁ c₂ f) =
      aeval D (Q Δ s * ruleVnum k Φ (eulerM (PV Δ k Φ s) k Φ) (eulerN (PV Δ k Φ s) k Φ)) f := by
    rw [PV, mul_comm, aeval_mul', trinomial_ruleV, aeval_mul']
  have hI (γ : ℝ) (hγ : γ ∈ s) :
      aeval D (PV Δ k Φ s) (part γ (d γ) f) = aeval D (trinomial k Φ * R Δ s γ) f := by
    rw [show PV Δ k Φ s = trinomial k Φ * R Δ s γ * (X - C γ) by rw [PV, ← mul_R hγ]; ring,
      aeval_mul', part_spec]
  have h := congrArg (fun p => aeval D p f) (fractionsV (s := s) hΔ hb)
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, aeval_C_mul, map_one,
    one_apply_eq_self] at h
  rw [eulerSumV, map_add, hV, map_sum, sum_congr rfl fun γ hγ => by rw [map_smul, hI γ hγ]]
  exact h

theorem hasDerivAt_D (w : Sm) (x : ℝ) : HasDerivAt (w : ℝ → ℝ) ((D w : ℝ → ℝ) x) x := by
  rw [D_apply]; exact (diff w x).hasDerivAt

/-- The solutions of `y'' − 2k cos Φ · y' + kk y = 0` are `e^{kx cos Φ}(A cos(kx sin Φ) +
B sin(kx sin Φ))`. -/
theorem trinomial_homogeneous (hb : k * sin Φ ≠ 0) {w : Sm} (hw : aeval D (trinomial k Φ) w = 0) :
    ∃ A B : ℝ, ∀ x, (w : ℝ → ℝ) x =
      exp (k * cos Φ * x) * (A * cos (k * sin Φ * x) + B * sin (k * sin Φ * x)) := by
  set a := k * cos Φ with ha
  set b := k * sin Φ with hb'
  have hk : k ^ 2 = a ^ 2 + b ^ 2 := by
    have := sin_sq_add_cos_sq Φ
    rw [ha, hb']
    linear_combination (-k ^ 2) * this
  have hw' (x : ℝ) : (D (D w) : ℝ → ℝ) x = 2 * a * (D w : ℝ → ℝ) x - k ^ 2 * (w : ℝ → ℝ) x := by
    have := congrArg (fun g : Sm => (g : ℝ → ℝ) x) hw
    simp only [aeval_trinomial, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
      Pi.zero_apply] at this
    linear_combination this
  set h₁ : ℝ → ℝ := fun x => exp (-(a * x)) * ((w : ℝ → ℝ) x * cos (b * x) -
    ((D w : ℝ → ℝ) x - a * (w : ℝ → ℝ) x) / b * sin (b * x)) with hh₁
  set h₂ : ℝ → ℝ := fun x => exp (-(a * x)) * ((w : ℝ → ℝ) x * sin (b * x) +
    ((D w : ℝ → ℝ) x - a * (w : ℝ → ℝ) x) / b * cos (b * x)) with hh₂
  have he (x : ℝ) : HasDerivAt (fun x => exp (-(a * x))) (exp (-(a * x)) * -a) x := by
    simpa using ((hasDerivAt_id x).const_mul a).neg.exp
  have d₁ (x : ℝ) : HasDerivAt h₁ 0 x := by
    have h := (he x).mul (((hasDerivAt_D w x).mul (hasDerivAt_cos_mul b x)).sub
      ((((hasDerivAt_D (D w) x).sub ((hasDerivAt_D w x).const_mul a)).div_const b).mul
        (hasDerivAt_sin_mul b x)))
    simp only [Pi.sub_apply, Pi.mul_apply] at h
    refine h.congr_deriv ?_
    rw [hw', hk]
    field_simp
    ring
  have d₂ (x : ℝ) : HasDerivAt h₂ 0 x := by
    have h := (he x).mul (((hasDerivAt_D w x).mul (hasDerivAt_sin_mul b x)).add
      ((((hasDerivAt_D (D w) x).sub ((hasDerivAt_D w x).const_mul a)).div_const b).mul
        (hasDerivAt_cos_mul b x)))
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at h
    refine h.congr_deriv ?_
    rw [hw', hk]
    field_simp
    ring
  refine ⟨h₁ 0, h₂ 0, fun x => ?_⟩
  rw [← is_const_of_deriv_eq_zero (fun x => (d₁ x).differentiableAt) (fun x => (d₁ x).deriv) x 0,
    ← is_const_of_deriv_eq_zero (fun x => (d₂ x).differentiableAt) (fun x => (d₂ x).deriv) x 0]
  have h3 : exp (a * x) * exp (-(a * x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have := sin_sq_add_cos_sq (b * x)
  simp only [hh₁, hh₂]
  linear_combination (-(w : ℝ → ℝ) x * (sin (b * x) ^ 2 + cos (b * x) ^ 2)) * h3 -
    (w : ℝ → ℝ) x * this

/-- **Rule V, the complete integral (§ 22, p. 33).** If `P = (zz − 2kz cos Φ + kk) Q`, where
`k sin Φ ≠ 0` and `Q` has distinct real roots, `y` satisfies `X = A y + B y' + C y'' + …` if and
only if it is the sum of the part of Rule V and of the parts of Rule I, for some values of the
constants of integration. -/
@[euler "E188, 33"]
theorem rule_five_iff (hΔ : Δ ≠ 0) (hb : k * sin Φ ≠ 0) (y f : Sm) :
    aeval D (PV Δ k Φ s) y = f ↔ ∃ (c₁ c₂ : ℝ) (d : ℝ → ℝ), y = eulerSumV Δ k Φ s c₁ c₂ d f := by
  refine ⟨fun h => ?_, fun ⟨c₁, c₂, d, hy⟩ => hy ▸ rule_five hΔ hb c₁ c₂ d f⟩
  set M := eulerM (PV Δ k Φ s) k Φ with hM
  set N := eulerN (PV Δ k Φ s) k Φ with hN
  have hMN := eulerMN_ne (s := s) hΔ hb
  rw [← hM, ← hN] at hMN
  have hy := congrArg (fun p => aeval D p y) (fractionsV (s := s) hΔ hb)
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, aeval_C_mul, map_one,
    one_apply_eq_self] at hy
  rw [← hM, ← hN] at hy
  have hw (γ : ℝ) (hγ : γ ∈ s) := eq_part (k := γ)
    (y := aeval D (trinomial k Φ * R Δ s γ) y) (f := f) (by
      rw [← aeval_mul', ← h, PV, ← mul_R hγ]; congr 2; ring)
  set u := aeval D (Q Δ s * ruleVnum k Φ M N) y with hu
  have hT : aeval D (trinomial k Φ) (u - ruleV k Φ M N 0 0 f) = 0 := by
    rw [map_sub, trinomial_ruleV, hu, ← aeval_mul', ← h, PV, ← aeval_mul', sub_eq_zero,
      show trinomial k Φ * (Q Δ s * ruleVnum k Φ M N) =
        ruleVnum k Φ M N * (trinomial k Φ * Q Δ s) by ring]
  obtain ⟨A, B, hAB⟩ := trinomial_homogeneous hb hT
  refine ⟨(M * A + N * B) / 2, (M * B - N * A) / 2,
    fun γ => (aeval D (trinomial k Φ * R Δ s γ) y : ℝ → ℝ) 0, ?_⟩
  have hV : u = ruleV k Φ M N ((M * A + N * B) / 2) ((M * B - N * A) / 2) f := by
    ext x
    have h1 := hAB x
    simp only [Submodule.coe_sub, Pi.sub_apply, ruleV_apply, zero_add] at h1 ⊢
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    field_simp
    ring
  rw [eulerSumV, ← hM, ← hN, ← hV, sum_congr rfl fun γ hγ => by rw [← hw γ hγ]]
  exact hy.symm

end RuleV

/-! ### Rules II, III, IV when `P` is a pure power -/

/-- `e^{kx} ∫ dx ∫ dx … ∫ e^{-kx} X dx`, with `m` integrations and the constants `c 0`, `c 1`, …;
`partIter k c 2 = part k (c 1) (part k (c 0) X)` is the part of Rule II. -/
noncomputable def partIter (k : ℝ) (c : ℕ → ℝ) : ℕ → Sm → Sm
  | 0, f => f
  | m + 1, f => part k (c m) (partIter k c m f)

theorem partIter_spec (k : ℝ) (c : ℕ → ℝ) (m : ℕ) (f : Sm) :
    aeval D ((X - C k) ^ m) (partIter k c m f) = f := by
  induction m with
  | zero => simp [partIter]
  | succ m ih => rw [pow_succ, aeval_mul', partIter, part_spec, ih]

/-- Euler's `K` for a factor `(z − k)^m`: `K = B + 2Ck + 3Dkk + …` for `m = 1`,
`K = C + 3Dk + 6Ekk + …` for `m = 2`, `K = D + 4Ek + 10Fkk + …` for `m = 3`,
`K = E + 5Fk + 15Gkk + …` for `m = 4`: the coefficients are the binomial numbers. -/
noncomputable def eulerK (p : ℝ[X]) (m : ℕ) (k : ℝ) : ℝ :=
  ∑ n ∈ range (p.natDegree + 1), (n.choose m) * p.coeff n * k ^ (n - m)

theorem eulerK_pow (hΔ : Δ ≠ 0) (m : ℕ) (k : ℝ) : eulerK (C Δ * (X - C k) ^ m) m k = Δ := by
  have hdeg : (C Δ * (X - C k) ^ m).natDegree = m := by
    rw [natDegree_C_mul hΔ, natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [eulerK, hdeg, sum_eq_single_of_mem m (self_mem_range_succ m) fun n _ hn => ?_]
  · rw [coeff_C_mul, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
    simp
  · rw [coeff_C_mul, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
    rcases lt_or_gt_of_ne hn with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [Nat.choose_eq_zero_of_lt h]

/-- **Rules II, III, IV when `P` has no other factor (§ 22, p. 32).** If `P = Δ (z − k)^m`, the
part `e^{kx}/K ∫ dx ∫ dx … ∫ e^{-kx} X dx`, with `m` integrations and Euler's `K`, satisfies
`X = A y + B y' + C y'' + …`, whatever the constants. -/
@[euler "E188, 32"]
theorem rule_pure_power (hΔ : Δ ≠ 0) (m : ℕ) (k : ℝ) (c : ℕ → ℝ) (f : Sm) :
    aeval D (C Δ * (X - C k) ^ m) ((1 / eulerK (C Δ * (X - C k) ^ m) m k) • partIter k c m f) =
      f := by
  rw [eulerK_pow hΔ, map_smul, aeval_C_mul, partIter_spec, smul_smul, one_div_mul_cancel hΔ,
    one_smul]

/-! ### A repeated factor `(z − α)^m` put right -/

/-- `b i`, the coefficient of `(z − α)^i` in the expansion of `1/Q(z)` about `z = α`. -/
noncomputable def invCoeff (q : ℝ[X]) (α : ℝ) (i : ℕ) : ℝ :=
  PowerSeries.coeff i ((taylor α q : PowerSeries ℝ)⁻¹)

/-- `G = b₀ + b₁ (z − α) + … + b_{m−1} (z − α)^{m−1}`, so that `G Q ≡ 1` modulo `(z − α)^m`. -/
noncomputable def invPoly (q : ℝ[X]) (α : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ i ∈ range m, C (invCoeff q α i) * (X - C α) ^ i

theorem invCoeff_zero (q : ℝ[X]) (α : ℝ) : invCoeff q α 0 = 1 / q.eval α := by
  simp only [invCoeff, PowerSeries.coeff_inv, ↓reduceIte, Polynomial.constantCoeff_coe,
    taylor_coeff_zero, one_div]

theorem dvd_mul_invPoly {q : ℝ[X]} {α : ℝ} (hq : q.eval α ≠ 0) (m : ℕ) :
    (X - C α) ^ m ∣ q * invPoly q α m - 1 := by
  set φ : PowerSeries ℝ := (taylor α q : PowerSeries ℝ)
  have hφ : PowerSeries.constantCoeff φ ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe, taylor_coeff_zero]
  have ht : taylor α (invPoly q α m) = PowerSeries.trunc m φ⁻¹ := by
    rw [invPoly, map_sum, PowerSeries.trunc_apply, ← range_eq_Ico]
    refine sum_congr rfl fun i _ => ?_
    rw [taylor_mul, taylor_C, taylor_pow, taylor_X_sub_C, invCoeff, ← C_mul_X_pow_eq_monomial]
  have hX : X ^ m ∣ taylor α (q * invPoly q α m - 1) := by
    rw [X_pow_dvd_iff]
    intro d hd
    have h1 : (taylor α q * PowerSeries.trunc m φ⁻¹).coeff d = PowerSeries.coeff d 1 := by
      rw [← Polynomial.coeff_coe, Polynomial.coe_mul, ← PowerSeries.coeff_coe_trunc_of_lt hd,
        PowerSeries.trunc_mul_trunc, PowerSeries.mul_inv_cancel _ hφ,
        PowerSeries.coeff_coe_trunc_of_lt hd]
    rw [map_sub, taylor_mul, ht, taylor_one, map_one, coeff_sub, h1, PowerSeries.coeff_one,
      Polynomial.coeff_one, sub_eq_zero]
  obtain ⟨S, hS⟩ := hX
  refine ⟨taylor (-α) S, ?_⟩
  have h := congrArg (taylor (-α)) hS
  rwa [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, taylor_X, C_neg,
    ← sub_eq_add_neg] at h

theorem natDegree_invPoly_le (q : ℝ[X]) (α : ℝ) (m : ℕ) : (invPoly q α m).natDegree ≤ m - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have := mem_range.1 hi
  omega

/-- The decomposition of `1/P`, `P = (z − α)^m Q`, into the fractions of the factor `(z − α)^m`
and of the factors `z − γ` of `Q`, multiplied by `P`. -/
theorem fractions_pow (hΔ : Δ ≠ 0) (hα : α ∉ s) {m : ℕ} (hm : 0 < m) :
    Q Δ s * invPoly (Q Δ s) α m +
      ∑ γ ∈ s, C (1 / ((γ - α) ^ m * (R Δ s γ).eval γ)) * ((X - C α) ^ m * R Δ s γ) = 1 := by
  obtain ⟨S, hS⟩ := dvd_mul_invPoly (eval_Q_ne hΔ hα) m
  set T := ∑ γ ∈ s, C (1 / ((γ - α) ^ m * (R Δ s γ).eval γ)) * R Δ s γ with hT
  have hsum : ∑ γ ∈ s, C (1 / ((γ - α) ^ m * (R Δ s γ).eval γ)) * ((X - C α) ^ m * R Δ s γ)
      = (X - C α) ^ m * T := by
    rw [hT, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hsum]
  have hG : Q Δ s * invPoly (Q Δ s) α m - 1 + (X - C α) ^ m * T = (X - C α) ^ m * (S + T) := by
    rw [hS]; ring
  suffices h : S + T = 0 by rw [h, mul_zero] at hG; linear_combination hG
  by_contra hne
  have hTdeg : T = 0 ∨ T.natDegree + 1 ≤ #s := by
    rcases s.eq_empty_or_nonempty with h | h
    · left; rw [hT, h, sum_empty]
    · right
      have : T.natDegree ≤ #s - 1 := natDegree_sum_le_of_forall_le _ _ fun γ hγ =>
        (natDegree_C_mul_le _ _).trans (by have := natDegree_R_le (Δ := Δ) hγ; omega)
      have := h.card_pos
      omega
  have hQ := natDegree_Q_le (Δ := Δ) (s := s)
  have hGd := natDegree_invPoly_le (Q Δ s) α m
  have hxm : ((X - C α) ^ m : ℝ[X]).natDegree = m := by simp
  have hdeg : ((X - C α) ^ m * (S + T)).natDegree ≤ #s + m - 1 := by
    rw [← hG]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by simp))) ?_)
    rcases hTdeg with h | h
    · simp [h]
    · exact natDegree_mul_le.trans (by omega)
  rw [natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero α)) hne, hxm] at hdeg
  refine hne (eq_zero_of_degree_lt_of_eval_finset_eq_zero s
    ((degree_eq_natDegree hne).trans_lt (by exact_mod_cast (by omega : (S + T).natDegree < #s)))
    fun γ hγ => ?_)
  have hγα : γ - α ≠ 0 := fun h => hα (by rwa [← sub_eq_zero.1 h])
  have h := congrArg (eval γ) hG
  have hTγ : T.eval γ = 1 / (γ - α) ^ m := by
    rw [hT, ← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom]
    rw [sum_eq_single_of_mem γ hγ fun δ _ hδ => by
      rw [eval_mul, eval_R_of_ne hγ hδ.symm, mul_zero], eval_mul, eval_C]
    have := eval_R_ne (s := s) hΔ γ
    field_simp
  have h0 : (γ - α) ^ m * (S + T).eval γ = 0 := by
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_one, eval_Q_root hγ,
      hTγ] at h ⊢
    rw [← h]; field_simp; ring
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero m hγα)

theorem partIter_congr (k : ℝ) {c c' : ℕ → ℝ} (m : ℕ) (h : ∀ j < m, c j = c' j) (f : Sm) :
    partIter k c m f = partIter k c' m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [partIter, partIter, h m (Nat.lt_succ_self m), ih fun j hj => h j (by omega)]

theorem aeval_pow_partIter (k : ℝ) (c : ℕ → ℝ) {i m : ℕ} (him : i ≤ m) (f : Sm) :
    aeval D ((X - C k) ^ i) (partIter k c m f) = partIter k c (m - i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨j, hj⟩ : ∃ j, m - i = j + 1 := ⟨m - i - 1, by omega⟩
    rw [pow_succ', aeval_mul', ih (by omega), hj, partIter, part_spec,
      show m - (i + 1) = j by omega]

/-- Every solution of `(d/dx − k)^m y = X` is `e^{kx} ∫ dx ∫ dx … ∫ e^{-kx} X dx`, for some values
of the constants. -/
theorem eq_partIter {k : ℝ} {m : ℕ} {v f : Sm} (h : aeval D ((X - C k) ^ m) v = f) :
    ∃ c : ℕ → ℝ, v = partIter k c m f := by
  induction m generalizing v with
  | zero => exact ⟨0, by simpa [partIter] using h⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih (v := aeval D (X - C k) v) (by rw [← aeval_mul', ← pow_succ, h])
    refine ⟨Function.update c m ((v : ℝ → ℝ) 0), ?_⟩
    rw [partIter, Function.update_self,
      partIter_congr k m (fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _), ← hc]
    exact eq_part rfl

/-- The part of a factor `(z − α)^m` put right: `b₀ e^{αx} ∫^m e^{-αx} X dx + b₁ e^{αx} ∫^{m−1} …
+ … + b_{m−1} e^{αx} ∫ e^{-αx} X dx`, the `b i` being the coefficients of `1/Q` in powers of
`z − α`, the constants `c` of the integrations being the same in every term. -/
noncomputable def partPow (q : ℝ[X]) (α : ℝ) (m : ℕ) (c : ℕ → ℝ) (f : Sm) : Sm :=
  ∑ i ∈ range m, invCoeff q α i • partIter α c (m - i) f

theorem aeval_partPow (q : ℝ[X]) (α : ℝ) (m : ℕ) (c : ℕ → ℝ) (f : Sm) :
    aeval D ((X - C α) ^ m) (partPow q α m c f) = aeval D (invPoly q α m) f := by
  rw [partPow, invPoly, map_sum, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [map_smul, aeval_C_mul, show m = i + (m - i) by omega, pow_add, aeval_mul',
    show i + (m - i) - i = m - i by omega, partIter_spec]

/-- `P = (z − α)^m Q`. -/
noncomputable def Ppow (Δ α : ℝ) (m : ℕ) (s : Finset ℝ) : ℝ[X] := (X - C α) ^ m * Q Δ s

/-- Euler's `K` of Rule I for a factor `z − γ` of `Q`. -/
theorem derivative_Ppow {m : ℕ} {γ : ℝ} (hγ : γ ∈ s) :
    (derivative (Ppow Δ α m s)).eval γ = (γ - α) ^ m * (R Δ s γ).eval γ := by
  rw [Ppow, ← mul_R hγ]
  simp [derivative_mul]

/-- Euler's `K` is the coefficient of `(z − k)^m` in `P`. -/
theorem eulerK_eq (p : ℝ[X]) (m : ℕ) (k : ℝ) : eulerK p m k = (taylor k p).coeff m := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum, taylor_mul, taylor_C, taylor_X_pow, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, eulerK]
  exact sum_congr rfl fun n _ => by ring

/-- For `P = (z − α)^m Q` Euler's `K` is `Q(α)`, so that his part is the term `i = 0` of
`partPow`. -/
theorem invCoeff_zero_eq (m : ℕ) : invCoeff (Q Δ s) α 0 = 1 / eulerK (Ppow Δ α m s) m α := by
  rw [invCoeff_zero, eulerK_eq, Ppow, taylor_mul, taylor_pow, taylor_X_sub_C, coeff_X_pow_mul',
    Nat.sub_self, taylor_coeff_zero]
  simp

/-- The sum of the part of `(z − α)^m` put right and of the parts of Rule I for the factors of
`Q`. -/
noncomputable def sumPow (Δ α : ℝ) (m : ℕ) (s : Finset ℝ) (c : ℕ → ℝ) (d : ℝ → ℝ) (f : Sm) : Sm :=
  partPow (Q Δ s) α m c f + ∑ γ ∈ s, (1 / (derivative (Ppow Δ α m s)).eval γ) • part γ (d γ) f

theorem fractions_pow_apply (hΔ : Δ ≠ 0) (hα : α ∉ s) {m : ℕ} (hm : 0 < m) (y : Sm) :
    aeval D (Q Δ s * invPoly (Q Δ s) α m) y +
      ∑ γ ∈ s, (1 / (derivative (Ppow Δ α m s)).eval γ) • aeval D ((X - C α) ^ m * R Δ s γ) y
      = y := by
  have h := congrArg (fun p => aeval D p y) (fractions_pow hΔ hα hm)
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, aeval_C_mul, map_one,
    one_apply_eq_self] at h
  rw [sum_congr rfl fun γ hγ => by rw [derivative_Ppow hγ]]
  exact h

/-- **Rules II, III, IV put right (§ 22, p. 32).** If `P = (z − α)^m Q`, where `m ≥ 1` and `Q` has
distinct real roots, all different from `α`, `y` satisfies `X = A y + B y' + C y'' + …` if and only
if it is the sum of the parts of Rule I for the factors of `Q` and of
`b₀ e^{αx} ∫^m e^{-αx} X dx + b₁ e^{αx} ∫^{m−1} e^{-αx} X dx + … + b_{m−1} e^{αx} ∫ e^{-αx} X dx`,
where `1/Q(z) = b₀ + b₁ (z − α) + b₂ (z − α)² + …`, for some values of the constants. Euler's part
is the first term alone, `b₀ = 1/K` (`invCoeff_zero_eq`); the other terms are the ones he loses. -/
@[euler "E188, 32"]
theorem rule_pow_corrected (hΔ : Δ ≠ 0) (hα : α ∉ s) {m : ℕ} (hm : 0 < m) (y f : Sm) :
    aeval D (Ppow Δ α m s) y = f ↔
      ∃ (c : ℕ → ℝ) (d : ℝ → ℝ), y = sumPow Δ α m s c d f := by
  have hI (d : ℝ → ℝ) (γ : ℝ) (hγ : γ ∈ s) :
      aeval D (Ppow Δ α m s) (part γ (d γ) f) = aeval D ((X - C α) ^ m * R Δ s γ) f := by
    rw [show Ppow Δ α m s = (X - C α) ^ m * R Δ s γ * (X - C γ) by rw [Ppow, ← mul_R hγ]; ring,
      aeval_mul', part_spec]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := eq_partIter (k := α) (m := m) (v := aeval D (Q Δ s) y) (f := f) (by
      rw [← aeval_mul', ← h, Ppow])
    have hw (γ : ℝ) (hγ : γ ∈ s) := eq_part (k := γ)
      (y := aeval D ((X - C α) ^ m * R Δ s γ) y) (f := f) (by
        rw [← aeval_mul', ← h, Ppow, ← mul_R hγ]; congr 2; ring)
    have hV : aeval D (Q Δ s * invPoly (Q Δ s) α m) y = partPow (Q Δ s) α m c f := by
      rw [mul_comm, aeval_mul', hc, invPoly, partPow, map_sum, LinearMap.sum_apply]
      refine sum_congr rfl fun i hi => ?_
      rw [aeval_C_mul, aeval_pow_partIter α c (mem_range.1 hi).le]
    refine ⟨c, fun γ => (aeval D ((X - C α) ^ m * R Δ s γ) y : ℝ → ℝ) 0, ?_⟩
    rw [sumPow, ← hV, sum_congr rfl fun γ hγ => by rw [← hw γ hγ]]
    exact (fractions_pow_apply hΔ hα hm y).symm
  · rintro ⟨c, d, rfl⟩
    have hV : aeval D (Ppow Δ α m s) (partPow (Q Δ s) α m c f) =
        aeval D (Q Δ s * invPoly (Q Δ s) α m) f := by
      rw [show Ppow Δ α m s = Q Δ s * (X - C α) ^ m by rw [Ppow]; ring, aeval_mul',
        aeval_partPow, ← aeval_mul']
    rw [sumPow, map_add, hV, map_sum, sum_congr rfl fun γ hγ => by rw [map_smul, hI d γ hγ]]
    exact fractions_pow_apply hΔ hα hm f

end Euler.E188
