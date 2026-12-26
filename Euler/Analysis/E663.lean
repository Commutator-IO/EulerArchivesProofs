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
# Euler, E663: a term that does not vanish at `x = 1` (§ 24, p. 54)

Leonhard Euler, « Plenior expositio serierum illarum memorabilium, quae ex unciis potestatum binomii
formantur », Nova Acta academiae scientiarum imperialis Petropolitanae 8 (1794), pp. 32–68.

**What the page states.** For a negative `a` with `a + b > 0` the term
`(1/a) x^a (1 − x^b)^(−a/b) [(1 − x^b)^(−α/b) − 1]` vanishes for `x = 0` and also for `x = 1`.

**What this file proves.** With `a = −1`, `b = 2`, `α = 3/2` it tends to `−∞` as `x` tends to `1`
(`page_54`). The condition that is wanting is `a + α < 0`.
-/

open Real Filter Topology

namespace Euler.E663

/-- The term of § 24. -/
noncomputable def term (a b α x : ℝ) : ℝ :=
  1 / a * x ^ a * (1 - x ^ b) ^ (-a / b) * ((1 - x ^ b) ^ (-α / b) - 1)

/-- **§ 24, p. 54**: `a = −1`, `b = 2`, `α = 3/2`. -/
@[euler "E663, 54"]
theorem page_54 : (-1 : ℝ) + 2 > 0 ∧ Tendsto (term (-1) 2 (3 / 2)) (𝓝[<] 1) atBot := by
  refine ⟨by norm_num, ?_⟩
  have h0 : Tendsto (fun x : ℝ ↦ 1 - x ^ (2 : ℝ)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun x : ℝ ↦ 1 - x ^ (2 : ℝ)) 1 :=
        continuousAt_const.sub (continuousAt_id.rpow_const (Or.inl one_ne_zero))
      have h := this.tendsto
      simp only [one_rpow, sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      have := rpow_lt_one hx.1.le hx.2 (show (0 : ℝ) < 2 by norm_num)
      simpa using this
  have h1 : Tendsto (fun x : ℝ ↦ (1 - x ^ (2 : ℝ)) ^ (-(1 / 4) : ℝ)) (𝓝[<] 1) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(1 / 4) : ℝ) < 0)).comp h0
  have h2 : Tendsto (fun x : ℝ ↦ -(1 - x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    have : ContinuousAt (fun y : ℝ ↦ -y ^ (1 / 2 : ℝ)) 0 :=
      (continuousAt_id.rpow_const (Or.inr (by norm_num))).neg
    have h := this.tendsto
    rw [zero_rpow (by norm_num), neg_zero] at h
    exact (h.mono_left nhdsWithin_le_nhds).comp h0
  have h3 : Tendsto (fun x : ℝ ↦ -x ^ (-1 : ℝ)) (𝓝[<] 1) (𝓝 (-1)) := by
    have : ContinuousAt (fun x : ℝ ↦ -x ^ (-1 : ℝ)) 1 :=
      (continuousAt_id.rpow_const (Or.inl one_ne_zero)).neg
    have h := this.tendsto
    simp only [one_rpow] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine (h3.neg_mul_atTop (by norm_num) (h1.atTop_add h2)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have p : 0 < 1 - x ^ (2 : ℝ) := by
    have := rpow_lt_one hx.1.le hx.2 (show (0 : ℝ) < 2 by norm_num)
    linarith
  have e : (1 - x ^ (2 : ℝ)) ^ (-(1 / 4) : ℝ) =
      (1 - x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (1 - x ^ (2 : ℝ)) ^ (-(3 / 4) : ℝ) := by
    rw [← rpow_add p]; norm_num
  unfold term
  rw [show (- -1 / 2 : ℝ) = 1 / 2 by norm_num, show (-(3 / 2) / 2 : ℝ) = -(3 / 4) by norm_num, e]
  ring

end Euler.E663
