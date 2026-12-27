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
# Euler, E97: the figure of a rotating homogeneous planet (Problem IV, pp. 112-114)

Leonhard Euler, « De attractione corporum sphaeroidico-ellipticorum », Commentarii academiae
scientiarum Petropolitanae 10 (1738, printed 1747), pp. 102–115. Pages are those of that printing.

**What the page states.** A homogeneous fluid planet has polar semi-axis `n` and equatorial
semi-axis `m = n + z`; the centrifugal force takes away the part `1/k` of the gravity at the
equator. The columns of fluid from the pole and from the equator to the centre must balance:
`γ m (k - 1) = g n k`, where `g : γ`, the ratio of the attractions at pole and equator, is
`n + 4z/5 - 2z²/(7n) : n + 3z/5 - 9z²/(35n)`. Euler expands this into
`4nkz/5 - 2kz²/35 = n² - 8nz/5 + 12z²/35`, whence `z = 5n/(4(k + 2))` nearly, and for the earth,
`k = 289`, axes as 234 to 233, « pro qua ratione Newton inuenit ut 230 ad 229 ».

**What this file proves.** Two signs are wrong in the expansion. The balance is equivalent to
`4nkz/5 + 22kz²/35 = n² + 8nz/5 + 12z²/35` up to a term in `z³` (`balanced_iff`), and the first
approximation is `z = 5n/(4(k - 2))` (`first_approx`). For `k = 289` Euler's own condition has
exactly one solution with `0 < z ≤ n`, and `n/z` lies between 230.38 and 230.39 (`earth`): the axes
are nearly as 231.4 to 230.4, and 234 to 233 does not balance (`printed_not_balanced`). The balance
with the closed formulas for the attractions of the spheroid has exactly one solution at all, in the
same interval (`earth_exact`), so that Euler's method, without the slip, is right to within one part
in five million of the axis (`earth_agree`).

**Limits.** The closed formulas (`attrPole`, `attrEquator`, up to the common factor `2π`) are taken
from the classical theory and not derived here from the law of the inverse square; nor are Euler's
approximations of their ratio. The leading term `5n/(4k)` is not touched by the slip, which moves the
result by about one per cent. I have not seen the notes of the Opera Omnia (II.6) on this page.
-/

namespace Euler.E097

open Real

/-! ### Euler's condition -/

/-- The attraction at the pole, as Euler approximates it (p. 113), up to a common factor. -/
noncomputable def g (n z : ℝ) : ℝ := n + 4 * z / 5 - 2 * z ^ 2 / (7 * n)

/-- The attraction at the equator, as Euler approximates it (p. 113), up to the same factor. -/
noncomputable def γ (n z : ℝ) : ℝ := n + 3 * z / 5 - 9 * z ^ 2 / (35 * n)

/-- The two columns balance: `γ m (k - 1) = g n k`, with `m = n + z` (p. 114). -/
def Balanced (k n z : ℝ) : Prop := γ n z * (n + z) * (k - 1) = g n z * n * k

/-- The product of p. 114 with its right signs: `+ 12kz²/35` and `- 12z²/35`, printed `-` and `+`. -/
theorem expansion {n : ℝ} (hn : n ≠ 0) (k z : ℝ) :
    γ n z * (n + z) * (k - 1) = n ^ 2 * k + 8 * n * k * z / 5 + 12 * k * z ^ 2 / 35 - n ^ 2
      - 8 * n * z / 5 - 12 * z ^ 2 / 35 - 9 * (k - 1) * z ^ 3 / (35 * n) := by
  unfold γ; field_simp; ring

/-- The equation of p. 114 with its signs put right, and the term in `z³` that Euler neglects. -/
@[euler "E97, 114"]
theorem balanced_iff {n : ℝ} (hn : n ≠ 0) (k z : ℝ) :
    Balanced k n z ↔ 4 * n * k * z / 5 + 22 * k * z ^ 2 / 35
      = n ^ 2 + 8 * n * z / 5 + 12 * z ^ 2 / 35 + 9 * (k - 1) * z ^ 3 / (35 * n) := by
  have hg : g n z * n * k = n ^ 2 * k + 4 * n * k * z / 5 - 2 * k * z ^ 2 / 7 := by
    unfold g; field_simp
  rw [Balanced, expansion hn, hg]
  constructor <;> intro h <;> linarith

/-- To the first order the right equation gives `z = 5n/(4(k - 2))`, the printed one
`z = 5n/(4(k + 2))`. -/
@[euler "E97, 114"]
theorem first_approx {k : ℝ} (hk : 2 < k) (n z : ℝ) :
    (4 * n * k * z / 5 = n ^ 2 + 8 * n * z / 5 ↔ n = 0 ∨ z = 5 * n / (4 * (k - 2))) ∧
    (4 * n * k * z / 5 = n ^ 2 - 8 * n * z / 5 ↔ n = 0 ∨ z = 5 * n / (4 * (k + 2))) := by
  have h1 : 4 * (k - 2) ≠ 0 := by linarith
  have h2 : 4 * (k + 2) ≠ 0 := by linarith
  rw [eq_div_iff h1, eq_div_iff h2]
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · rcases eq_or_ne n 0 with hn | hn
    · exact .inl hn
    · exact .inr (mul_left_cancel₀ hn (by linarith))
  · rintro (rfl | h)
    · ring
    · linear_combination n / 5 * h
  · rcases eq_or_ne n 0 with hn | hn
    · exact .inl hn
    · exact .inr (mul_left_cancel₀ hn (by linarith))
  · rintro (rfl | h)
    · ring
    · linear_combination n / 5 * h

/-- The excess of the equatorial column for the earth, `k = 289`, with `n = 1` and `z = u`. -/
noncomputable def excess (u : ℝ) : ℝ :=
  4 * 289 * u / 5 + 22 * 289 * u ^ 2 / 35 - (1 + 8 * u / 5 + 12 * u ^ 2 / 35 + 9 * 288 * u ^ 3 / 35)

theorem balanced_earth_iff {n : ℝ} (hn : n ≠ 0) (z : ℝ) :
    Balanced 289 n z ↔ excess (z / n) = 0 := by
  rw [balanced_iff hn, ← sub_eq_zero]
  have : 4 * n * 289 * z / 5 + 22 * 289 * z ^ 2 / 35 - (n ^ 2 + 8 * n * z / 5 + 12 * z ^ 2 / 35
      + 9 * (289 - 1) * z ^ 3 / (35 * n)) = n ^ 2 * excess (z / n) := by
    unfold excess; field_simp; ring
  rw [this, mul_eq_zero, or_iff_right (pow_ne_zero 2 hn)]

theorem excess_strictMono {u w : ℝ} (hu : 0 ≤ u) (huw : u < w) (hw : w ≤ 1) :
    excess u < excess w := by
  have h : excess w - excess u = (w - u) * (4 * 289 / 5 - 8 / 5 + (22 * 289 - 12) / 35 * (w + u)
      - 9 * 288 / 35 * (w ^ 2 + w * u + u ^ 2)) := by unfold excess; ring
  have : 0 < excess w - excess u := by
    rw [h]
    refine mul_pos (by linarith) ?_
    nlinarith [mul_nonneg hu (hu.trans huw.le)]
  linarith

/-- **The figure of the earth by Euler's own condition** (p. 114, Coroll. 1), `k = 289`: the columns
balance for exactly one `z` with `0 < z ≤ n`, and `230.38 < n/z < 230.39`. Euler prints 234 to 233,
that is `n/z = 233`. -/
@[euler "E97, 114"]
theorem earth {n : ℝ} (hn : 0 < n) :
    ∃ z, Balanced 289 n z ∧ n / 230.39 < z ∧ z < n / 230.38 ∧
      ∀ z', 0 < z' → z' ≤ n → Balanced 289 n z' → z' = z := by
  have hc : ContinuousOn excess (Set.Icc (1 / 230.39) (1 / 230.38)) := by
    unfold excess; fun_prop
  obtain ⟨u, ⟨h1, h2⟩, hu⟩ := intermediate_value_Ioo (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num [excess])
  refine ⟨n * u, ?_, ?_, ?_, fun z' h0 hz' hb => ?_⟩
  · rw [balanced_earth_iff hn.ne', mul_div_cancel_left₀ _ hn.ne', hu]
  · rw [div_eq_mul_one_div]; gcongr
  · rw [div_eq_mul_one_div]; gcongr
  · rw [balanced_earth_iff hn.ne'] at hb
    have a0 : 0 < z' / n := by positivity
    have a1 : z' / n ≤ 1 := (div_le_one hn).2 hz'
    have b0 : 0 < u := lt_trans (by norm_num) h1
    have b1 : u ≤ 1 := h2.le.trans (by norm_num)
    have : z' / n = u := by
      rcases lt_trichotomy (z' / n) u with h | h | h
      · exact absurd (excess_strictMono a0.le h b1) (by rw [hb, hu]; exact lt_irrefl _)
      · exact h
      · exact absurd (excess_strictMono b0.le h a1) (by rw [hb, hu]; exact lt_irrefl _)
    rw [← this]; field_simp

/-- With the axes as 234 to 233, as printed, the columns do not balance. -/
@[euler "E97, 114"]
theorem printed_not_balanced {n : ℝ} (hn : 0 < n) : ¬ Balanced 289 n (n / 233) := by
  rw [balanced_earth_iff hn.ne']
  have : n / 233 / n = 1 / 233 := by field_simp
  rw [this]; norm_num [excess]

/-! ### The same balance with the closed formulas for the attractions

The spheroid has polar semi-axis `1` and equatorial semi-axis `√(1 + t²)`. -/

/-- The attraction of the homogeneous spheroid at its pole, over `2π` (density `1`). -/
noncomputable def attrPole (t : ℝ) : ℝ := 2 * (1 + t ^ 2) * (t - arctan t) / t ^ 3

/-- The attraction of the homogeneous spheroid at its equator, over `2π` (density `1`). -/
noncomputable def attrEquator (t : ℝ) : ℝ :=
  √(1 + t ^ 2) * ((1 + t ^ 2) * arctan t - t) / t ^ 3

/-- The balance of the columns with the closed formulas. -/
def BalancedExact (k t : ℝ) : Prop :=
  attrEquator t * √(1 + t ^ 2) * (k - 1) = attrPole t * 1 * k

/-- The balance for `k = 289`, brought to one arc tangent. -/
noncomputable def h (t : ℝ) : ℝ := arctan t - 433 * t / (433 + 144 * t ^ 2)

theorem balancedExact_iff {t : ℝ} (ht : 0 < t) : BalancedExact 289 t ↔ h t = 0 := by
  have hs : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := mul_self_sqrt (by positivity)
  have e : attrEquator t * √(1 + t ^ 2) * (289 - 1) - attrPole t * 1 * 289
      = 2 * (1 + t ^ 2) * (433 + 144 * t ^ 2) / t ^ 3 * h t := by
    have : attrEquator t * √(1 + t ^ 2) = (1 + t ^ 2) * ((1 + t ^ 2) * arctan t - t) / t ^ 3 := by
      unfold attrEquator
      linear_combination ((1 + t ^ 2) * arctan t - t) / t ^ 3 * hs
    rw [this]; unfold attrPole h; field_simp; ring
  rw [BalancedExact, ← sub_eq_zero, e, mul_eq_zero, or_iff_right (by positivity)]

theorem hasDerivAt_h (t : ℝ) : HasDerivAt h
    (t ^ 2 * (83088 * t ^ 2 - 433) / ((1 + t ^ 2) * (433 + 144 * t ^ 2) ^ 2)) t := by
  have hd : 433 + 144 * t ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 433 * t) 433 t := by
    simpa using (hasDerivAt_id t).const_mul 433
  have h2 : HasDerivAt (fun t : ℝ => 433 + 144 * t ^ 2) (144 * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul 144).const_add 433
  refine ((hasDerivAt_arctan t).fun_sub (h1.fun_div h2 hd)).congr_deriv ?_
  have : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp; ring

theorem continuous_h : Continuous h :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_h t).continuousAt

/-- `h` decreases as far as `τ = √(433/83088)`. -/
theorem h_strictAntiOn : StrictAntiOn h (Set.Icc 0 √(433 / 83088)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_h.continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  have : t ^ 2 < 433 / 83088 := (lt_sqrt ht.1.le).1 ht.2
  have h0 := ht.1
  rw [(hasDerivAt_h t).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)

/-- `h` increases from `τ` on. -/
theorem h_strictMonoOn : StrictMonoOn h (Set.Ici √(433 / 83088)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) continuous_h.continuousOn fun t ht => ?_
  rw [interior_Ici] at ht
  have h0 : 0 < t := (sqrt_nonneg _).trans_lt ht
  have : 433 / 83088 < t ^ 2 := (sqrt_lt' h0).1 ht
  rw [(hasDerivAt_h t).deriv]
  exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)

/-- `h` has at most one positive zero. -/
theorem h_zero_unique {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : h s = 0) (h2 : h t = 0) :
    s = t := by
  have far : ∀ u, 0 < u → h u = 0 → √(433 / 83088) ≤ u := fun u hu h0 => by
    by_contra! hlt
    have := h_strictAntiOn ⟨le_rfl, sqrt_nonneg _⟩ ⟨hu.le, hlt.le⟩ hu
    rw [h0] at this
    simp [h] at this
  exact h_strictMonoOn.injOn (far s hs h1) (far t ht h2) (h1.trans h2.symm)

theorem arctan_le_series {t : ℝ} (ht : 0 ≤ t) :
    arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 := by
  have hm : Monotone fun t : ℝ => t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - arctan t := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun t => t ^ 10 / (1 + t ^ 2)) (fun t => ?_)
      fun t => by positivity
    refine (((((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 3)).fun_add
      ((hasDerivAt_pow 5 t).div_const 5)).fun_sub ((hasDerivAt_pow 7 t).div_const 7)).fun_add
      ((hasDerivAt_pow 9 t).div_const 9)).fun_sub (hasDerivAt_arctan t) |>.congr_deriv ?_
    have : 1 + t ^ 2 ≠ 0 := by positivity
    norm_num; field_simp; ring
  have := hm ht
  norm_num at this; linarith

theorem series_le_arctan {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 ≤ arctan t := by
  have hm : Monotone fun t : ℝ =>
      arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11) := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun t => t ^ 12 / (1 + t ^ 2)) (fun t => ?_)
      fun t => by positivity
    refine (hasDerivAt_arctan t).fun_sub ((((((hasDerivAt_id t).fun_sub
      ((hasDerivAt_pow 3 t).div_const 3)).fun_add ((hasDerivAt_pow 5 t).div_const 5)).fun_sub
      ((hasDerivAt_pow 7 t).div_const 7)).fun_add ((hasDerivAt_pow 9 t).div_const 9)).fun_sub
      ((hasDerivAt_pow 11 t).div_const 11)) |>.congr_deriv ?_
    have : 1 + t ^ 2 ≠ 0 := by positivity
    norm_num; field_simp; ring
  have := hm ht
  norm_num at this; linarith

theorem h_neg_left : h √((1 + 1 / 230.39) ^ 2 - 1) < 0 := by
  set t := √((1 + 1 / 230.39) ^ 2 - 1) with ht
  have h0 : 0 < t := sqrt_pos.2 (by norm_num)
  have h2 : t ^ 2 = (1 + 1 / 230.39) ^ 2 - 1 := sq_sqrt (by norm_num)
  have e : t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - 433 * t / (433 + 144 * t ^ 2)
      = t * (1 - t ^ 2 / 3 + (t ^ 2) ^ 2 / 5 - (t ^ 2) ^ 3 / 7 + (t ^ 2) ^ 4 / 9
        - 433 / (433 + 144 * t ^ 2)) := by ring
  have : t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - 433 * t / (433 + 144 * t ^ 2) < 0 := by
    rw [e]
    refine mul_neg_of_pos_of_neg h0 ?_
    rw [h2]; norm_num
  have := arctan_le_series h0.le
  unfold h; linarith

theorem h_pos_right : 0 < h √((1 + 1 / 230.38) ^ 2 - 1) := by
  set t := √((1 + 1 / 230.38) ^ 2 - 1) with ht
  have h0 : 0 < t := sqrt_pos.2 (by norm_num)
  have h2 : t ^ 2 = (1 + 1 / 230.38) ^ 2 - 1 := sq_sqrt (by norm_num)
  have e : t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11
      - 433 * t / (433 + 144 * t ^ 2)
      = t * (1 - t ^ 2 / 3 + (t ^ 2) ^ 2 / 5 - (t ^ 2) ^ 3 / 7 + (t ^ 2) ^ 4 / 9 - (t ^ 2) ^ 5 / 11
        - 433 / (433 + 144 * t ^ 2)) := by ring
  have : 0 < t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11
      - 433 * t / (433 + 144 * t ^ 2) := by
    rw [e]
    refine mul_pos h0 ?_
    rw [h2]; norm_num
  have := series_le_arctan h0.le
  unfold h; linarith

/-- **The figure of the earth with the closed formulas**, `k = 289`: the columns balance for exactly
one spheroid flattened at the poles, and the equatorial semi-axis exceeds the polar one, taken as
`1`, by a part between `1/230.39` and `1/230.38`. -/
@[euler "E97, 114"]
theorem earth_exact :
    ∃ t, 0 < t ∧ BalancedExact 289 t ∧ 1 + 1 / 230.39 < √(1 + t ^ 2) ∧
      √(1 + t ^ 2) < 1 + 1 / 230.38 ∧ ∀ t', 0 < t' → BalancedExact 289 t' → t' = t := by
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := intermediate_value_Ioo
    (sqrt_le_sqrt (by norm_num : (1 + 1 / 230.39 : ℝ) ^ 2 - 1 ≤ (1 + 1 / 230.38) ^ 2 - 1))
    continuous_h.continuousOn ⟨h_neg_left, h_pos_right⟩
  have h0 : 0 < t := (sqrt_nonneg _).trans_lt h1
  refine ⟨t, h0, (balancedExact_iff h0).2 ht, ?_, ?_, fun t' h0' hb =>
    h_zero_unique h0' h0 ((balancedExact_iff h0').1 hb) ht⟩
  · have := (sqrt_lt' h0).1 h1
    exact lt_sqrt_of_sq_lt (by linarith)
  · have := (lt_sqrt h0.le).1 h2
    exact (sqrt_lt' (by norm_num)).2 (by linarith)

/-- Euler's condition and the balance with the closed formulas give the same figure of the earth, to
within one part in five million of the axis. -/
@[euler "E97, 114"]
theorem earth_agree {n z t : ℝ} (hn : 0 < n) (hz : 0 < z) (hzn : z ≤ n) (h1 : Balanced 289 n z)
    (ht : 0 < t) (h2 : BalancedExact 289 t) : |(n + z) / n - √(1 + t ^ 2)| < 1 / 5000000 := by
  obtain ⟨z', -, a, b, hu⟩ := earth hn
  obtain ⟨t', -, -, c, d, hv⟩ := earth_exact
  obtain rfl := hu z hz hzn h1
  obtain rfl := hv t ht h2
  have e : (n + z) / n = 1 + z / n := by field_simp
  have a' : 1 / 230.39 < z / n := by rw [lt_div_iff₀ hn]; linarith [div_eq_mul_one_div n 230.39]
  have b' : z / n < 1 / 230.38 := by rw [div_lt_iff₀ hn]; linarith [div_eq_mul_one_div n 230.38]
  rw [e, abs_lt]
  constructor <;> norm_num at * <;> linarith

end Euler.E097
