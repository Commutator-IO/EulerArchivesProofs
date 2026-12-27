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
# Euler, E98: Theorem 9 and its corollaries (pp. 143–144)

Leonhard Euler, « Theorematum quorundam arithmeticorum demonstrationes », Commentarii academiae
scientiarum Petropolitanae 10 (1738, printed 1747), pp. 125–146.

**What the pages state.** Page 143, Theorem 9: if `a⁴ + kb⁴` is never a square, then
`2kαβ³y⁴ − 2α³βx⁴` is never a square. Corollary 1 (p. 143): then `x⁴ − 4ky⁴` and
`2α³βx⁴ + 8kαβ³y⁴` are never squares; Corollary 2 (p. 143) reaches the same two conclusions
another way. Corollary 3 (p. 144): then `α³βx⁴ + kαβ³y⁴` is never a square.

**What is proved.** Theorem 9 for the squares other than `0` (`theorem_nine`). The three
corollaries for every `k ≠ 0` such that `4k` is not a fourth power (`corollary_one_first`,
`corollary_one`, `corollary_three`), through the identity
`(x⁴ − 4ky⁴)² + k(2xy)⁴ = (x⁴ + 4ky⁴)²` (`key_identity`).
Corollary 3 also has a direct proof, by one identity (`corollary_three_direct`).

**Where they differ.**
* The variables are integers other than `0`, as Euler supposes without saying it, and the square
  `0` is set apart: `2kαβ³y⁴ − 2α³βx⁴` is `0` for `k = α = β = x = y = 1`.
* Corollaries 1, 2 and 3 are false for `k = 4`, though `a⁴ + 4b⁴` is never a square
  (`four_never`): `x⁴ − 16y⁴` is `0` for `x = 2`, `y = 1`, and `2 · 2⁴ + 32 = 8²`, `8 + 8 = 4²`
  are squares other than `0` (`corollaries_fail`). They fail in the same way for every `k = 4t⁴`
  (`corollaries_fail_family`), and for no other `k` (`corollary_three_iff`).
* Left out: the other theorems of the work, and Corollaries 4–6 (`k = 1`, `−1`, `2`).
-/

namespace Euler.E098

/-- `a⁴ + kb⁴` is never a square, for `a` and `b` other than `0`: Euler's hypothesis. -/
def Never (k : ℤ) : Prop :=
  ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ¬ IsSquare (a ^ 4 + k * b ^ 4)

/-- The identity behind Corollary 1. -/
@[euler "E98, 143"]
theorem key_identity (k x y : ℤ) :
    (x ^ 4 - 4 * k * y ^ 4) ^ 2 + k * (2 * x * y) ^ 4 = (x ^ 4 + 4 * k * y ^ 4) ^ 2 := by
  ring

/-- **Theorem 9**, for the squares other than `0`. -/
@[euler "E98, 143"]
theorem theorem_nine {k : ℤ} (h : Never k) {α β x y : ℤ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h0 : 2 * k * α * β ^ 3 * y ^ 4 - 2 * α ^ 3 * β * x ^ 4 ≠ 0) :
    ¬ IsSquare (2 * k * α * β ^ 3 * y ^ 4 - 2 * α ^ 3 * β * x ^ 4) := by
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hz)
  -- `a = z`, `b = 2αβxy`: `z⁴ + k(2αβxy)⁴ = (2kαβ³y⁴ + 2α³βx⁴)²`
  refine h z (2 * α * β * x * y) hz0 (by positivity)
    ⟨2 * k * α * β ^ 3 * y ^ 4 + 2 * α ^ 3 * β * x ^ 4, ?_⟩
  have : z ^ 4 = (2 * k * α * β ^ 3 * y ^ 4 - 2 * α ^ 3 * β * x ^ 4) ^ 2 := by rw [hz]; ring
  rw [this]; ring

/-! ### The corollaries, when `4k` is not a fourth power -/

/-- **Corollary 1**, first form: `x⁴ − 4ky⁴` is not a square other than `0`. -/
@[euler "E98, 143"]
theorem corollary_one_first {k : ℤ} (h : Never k) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h0 : x ^ 4 - 4 * k * y ^ 4 ≠ 0) : ¬ IsSquare (x ^ 4 - 4 * k * y ^ 4) := by
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hz)
  refine h z (2 * x * y) hz0 (by simp [hx, hy]) ⟨x ^ 4 + 4 * k * y ^ 4, ?_⟩
  have : z ^ 4 = (x ^ 4 - 4 * k * y ^ 4) ^ 2 := by rw [hz]; ring
  rw [this]; ring

/-- **Corollaries 1 and 2**, second form, when `4k` is not a fourth power. -/
@[euler "E98, 143"]
theorem corollary_one {k : ℤ} (h : Never k) (hk : ∀ t : ℤ, 4 * k ≠ t ^ 4) {α β x y : ℤ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h0 : 2 * α ^ 3 * β * x ^ 4 + 8 * k * α * β ^ 3 * y ^ 4 ≠ 0) :
    ¬ IsSquare (2 * α ^ 3 * β * x ^ 4 + 8 * k * α * β ^ 3 * y ^ 4) := by
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hz)
  have hd : 2 * α * β * x * y ≠ 0 := by simp [hα, hβ, hx, hy]
  have hz4 : z ^ 4 = (2 * α ^ 3 * β * x ^ 4 + 8 * k * α * β ^ 3 * y ^ 4) ^ 2 := by rw [hz]; ring
  have key : z ^ 4 - 4 * k * (2 * α * β * x * y) ^ 4 =
      (2 * α ^ 3 * β * x ^ 4 - 8 * k * α * β ^ 3 * y ^ 4) ^ 2 := by rw [hz4]; ring
  refine corollary_one_first h hz0 hd (fun h1 ↦ ?_) ⟨_, by rw [key, sq]⟩
  -- the square `0`: then `4k` is a fourth power
  have h2 : z ^ 4 = 4 * k * (2 * α * β * x * y) ^ 4 := by linarith
  obtain ⟨t, rfl⟩ : 2 * α * β * x * y ∣ z :=
    (Int.pow_dvd_pow_iff (by norm_num : (4 : ℕ) ≠ 0)).1 ⟨4 * k, by rw [h2]; ring⟩
  refine hk t (mul_right_cancel₀ (pow_ne_zero 4 hd) ?_)
  rw [← h2]; ring

/-- **Corollary 3**, second form, when `4k` is not a fourth power. -/
@[euler "E98, 144"]
theorem corollary_three {k : ℤ} (h : Never k) (hk : ∀ t : ℤ, 4 * k ≠ t ^ 4) {α β x y : ℤ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h0 : α ^ 3 * β * x ^ 4 + k * α * β ^ 3 * y ^ 4 ≠ 0) :
    ¬ IsSquare (α ^ 3 * β * x ^ 4 + k * α * β ^ 3 * y ^ 4) := by
  rintro ⟨z, hz⟩
  have e : 2 * (2 * α) ^ 3 * β * x ^ 4 + 8 * k * (2 * α) * β ^ 3 * y ^ 4 =
      16 * (α ^ 3 * β * x ^ 4 + k * α * β ^ 3 * y ^ 4) := by ring
  refine corollary_one h hk (α := 2 * α) (by simp [hα]) hβ hx hy ?_ ⟨4 * z, ?_⟩
  · rw [e]; exact mul_ne_zero (by norm_num) h0
  · rw [e, hz]; ring

/-- The identity behind the direct proof of Corollary 3. -/
theorem direct_identity (U V : ℤ) :
    (U - V) ^ 4 + 16 * U * V * (U + V) ^ 2 = (U ^ 2 + 6 * U * V + V ^ 2) ^ 2 := by
  ring

/-- **Corollary 3, proved directly**: one use of the hypothesis, with `a = α²x⁴ − kβ²y⁴` and
`b = 2xyz`, in place of Euler's two uses of Theorem 9. -/
@[euler "E98, 144"]
theorem corollary_three_direct {k : ℤ} (h : Never k) (hk : ∀ t : ℤ, 4 * k ≠ t ^ 4) {α β x y : ℤ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h0 : α ^ 3 * β * x ^ 4 + k * α * β ^ 3 * y ^ 4 ≠ 0) :
    ¬ IsSquare (α ^ 3 * β * x ^ 4 + k * α * β ^ 3 * y ^ 4) := by
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hz)
  have hz4 : z ^ 4 = (α ^ 3 * β * x ^ 4 + k * α * β ^ 3 * y ^ 4) ^ 2 := by rw [hz]; ring
  by_cases ha : α ^ 2 * x ^ 4 - k * β ^ 2 * y ^ 4 = 0
  · -- `a = 0`: then `4k` is a fourth power
    have hd : α * β * x * y ≠ 0 := by simp [hα, hβ, hx, hy]
    have h2 : z ^ 4 = 4 * k * (α * β * x * y) ^ 4 := by
      rw [hz4]
      linear_combination α ^ 2 * β ^ 2 * (α ^ 2 * x ^ 4 - k * β ^ 2 * y ^ 4) * ha
    obtain ⟨t, rfl⟩ : α * β * x * y ∣ z :=
      (Int.pow_dvd_pow_iff (by norm_num : (4 : ℕ) ≠ 0)).1 ⟨4 * k, by rw [h2]; ring⟩
    refine hk t (mul_right_cancel₀ (pow_ne_zero 4 hd) ?_)
    rw [← h2]; ring
  · refine h _ (2 * x * y * z) ha (by simp [hx, hy, hz0]) ⟨(α ^ 2 * x ^ 4) ^ 2 +
      6 * (α ^ 2 * x ^ 4) * (k * β ^ 2 * y ^ 4) + (k * β ^ 2 * y ^ 4) ^ 2, ?_⟩
    rw [← sq, ← direct_identity]
    linear_combination 16 * k * x ^ 4 * y ^ 4 * hz4

/-! ### The exceptions `k = 4t⁴` -/

/-- If `ab` is a square, `a` and `b` coprime and `a` positive, then `a` is a square. -/
private theorem sq_of_coprime_pos {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) : ∃ r : ℤ, a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime h heq
  · exact ⟨r, hr⟩
  · nlinarith [sq_nonneg r]

/-- One step of the descent: coprime `a`, `b` with `a` odd give a smaller solution. -/
private theorem descent_step {a b c : ℤ} (hb : b ≠ 0) (hodd : a % 2 = 1)
    (hcop : IsCoprime a b) (hc : 0 < c) (h : a ^ 4 + 4 * b ^ 4 = c ^ 2) :
    ∃ v u r : ℤ, v ≠ 0 ∧ u ≠ 0 ∧ 0 < r ∧ r < c ∧ v ^ 4 + 4 * u ^ 4 = r ^ 2 := by
  have h2 : IsCoprime a 2 := ⟨1, -(a / 2), by omega⟩
  -- the triple `a²`, `2b²`, `c`
  have ht : PythagoreanTriple (a ^ 2) (2 * b ^ 2) c := by
    unfold PythagoreanTriple; linear_combination h
  have hg : Int.gcd (a ^ 2) (2 * b ^ 2) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.1 (h2.mul_right hcop.pow_right).pow_left
  have ho : a ^ 2 % 2 = 1 := by
    rw [sq, Int.mul_emod, hodd]; norm_num
  obtain ⟨m, n, h1, h3, h4, hmn, -, hm0⟩ := ht.coprime_classification' hg ho hc
  have hbmn : m * n = b ^ 2 := by linarith
  have hb2 : 0 < b ^ 2 := by positivity
  have hm : 0 < m := hm0.lt_of_ne (by rintro rfl; exact hb2.ne (by simpa using hbmn))
  have hn : 0 < n := by
    by_contra hn
    nlinarith
  have hmn' := Int.isCoprime_iff_gcd_eq_one.2 hmn
  obtain ⟨r, hr⟩ := sq_of_coprime_pos hmn' hbmn hm
  obtain ⟨s, hs⟩ := sq_of_coprime_pos hmn'.symm (by rw [mul_comm]; exact hbmn) hn
  -- the triple `a`, `n`, `m`
  have ht' : PythagoreanTriple a n m := by
    unfold PythagoreanTriple; linear_combination h1
  have hg' : Int.gcd a n = 1 := by
    refine Int.isCoprime_iff_gcd_eq_one.1 ?_
    exact hcop.pow_right.of_isCoprime_of_dvd_right ⟨m, by rw [← hbmn]; ring⟩
  obtain ⟨p, q, -, h5, h6, hpq, hpar, hp0⟩ := ht'.coprime_classification' hg' hodd hm
  have hp : 0 < p := hp0.lt_of_ne (by rintro rfl; simp at h5; omega)
  have hq : 0 < q := by
    by_contra hq
    nlinarith
  have hpq' := Int.isCoprime_iff_gcd_eq_one.2 hpq
  have hs2 : s ^ 2 = 2 * p * q := by rw [← hs, h5]
  have hse : (2 : ℤ) ∣ s :=
    Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨p * q, by rw [hs2]; ring⟩
  obtain ⟨w, rfl⟩ := hse
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
  have hrc : |r| < c := by
    have : 0 < |r| := abs_pos.2 hr0
    have h7 : |r| ^ 2 = m := by rw [sq_abs, hr]
    nlinarith
  rcases hpar with ⟨he, -⟩ | ⟨-, he⟩
  · obtain ⟨p', rfl⟩ : (2 : ℤ) ∣ p := Int.dvd_of_emod_eq_zero he
    have hc' : IsCoprime p' q := hpq'.of_mul_left_right
    have hw : p' * q = w ^ 2 := by linarith [hs2, mul_pow 2 w 2]
    obtain ⟨u, hu⟩ := sq_of_coprime_pos hc' hw (by omega)
    obtain ⟨v, hv⟩ := sq_of_coprime_pos hc'.symm (by rw [mul_comm]; exact hw) hq
    refine ⟨v, u, |r|, ?_, ?_, abs_pos.2 hr0, hrc, ?_⟩
    · rintro rfl; simp at hv; omega
    · rintro rfl; simp at hu; omega
    · rw [sq_abs, ← hr, h6, hu, hv]; ring
  · obtain ⟨q', rfl⟩ : (2 : ℤ) ∣ q := Int.dvd_of_emod_eq_zero he
    have hc' : IsCoprime p q' := hpq'.of_mul_right_right
    have hw : p * q' = w ^ 2 := by linarith [hs2, mul_pow 2 w 2]
    obtain ⟨v, hv⟩ := sq_of_coprime_pos hc' hw hp
    obtain ⟨u, hu⟩ := sq_of_coprime_pos hc'.symm (by rw [mul_comm]; exact hw) (by omega)
    refine ⟨v, u, |r|, ?_, ?_, abs_pos.2 hr0, hrc, ?_⟩
    · rintro rfl; simp at hv; omega
    · rintro rfl; simp at hu; omega
    · rw [sq_abs, ← hr, h6, hu, hv]; ring

/-- The descent for `a⁴ + 4b⁴ = c²`. -/
private theorem four_descent (N : ℕ) : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → 0 < c → c < N →
    a ^ 4 + 4 * b ^ 4 ≠ c ^ 2 := by
  induction N with
  | zero => intro a b c _ _ hc hN; simp at hN; omega
  | succ N ih =>
    intro a b c ha hb hc hN h
    push_cast at hN
    by_cases hcop : IsCoprime a b
    · rcases Int.emod_two_eq_zero_or_one a with he | ho
      · -- `a = 2a'`: divide by `4`
        obtain ⟨a', rfl⟩ : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero he
        obtain ⟨c', rfl⟩ : (2 : ℤ) ∣ c :=
          Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨8 * a' ^ 4 + 2 * b ^ 4, by rw [← h]; ring⟩
        exact ih b a' c' hb (by simpa using ha) (by omega) (by omega) (by linarith)
      · obtain ⟨v, u, r, hv, hu, hr, hrc, h'⟩ := descent_step hb ho hcop hc h
        exact ih v u r hv hu hr (by omega) h'
    · -- a common prime factor
      obtain ⟨p, hp, ⟨a', rfl⟩, ⟨b', rfl⟩⟩ : ∃ p : ℤ, Prime p ∧ p ∣ a ∧ p ∣ b := by
        by_contra hno
        push Not at hno
        exact hcop (isCoprime_of_prime_dvd (fun h ↦ ha h.1) hno)
      obtain ⟨c', rfl⟩ : p ^ 2 ∣ c :=
        (Int.pow_dvd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).1
          ⟨a' ^ 4 + 4 * b' ^ 4, by rw [← h]; ring⟩
      have hp0 : p ≠ 0 := hp.ne_zero
      have hp1 : 1 < p ^ 2 := by
        have := Int.prime_iff_natAbs_prime.1 hp
        have h3 : 1 < |p| := by rw [Int.abs_eq_natAbs]; exact_mod_cast this.one_lt
        rw [← sq_abs]; nlinarith
      have hc' : 0 < c' := (pos_iff_pos_of_mul_pos hc).1 (by positivity)
      refine ih a' b' c' (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hb) hc' (by nlinarith) ?_
      exact mul_left_cancel₀ (pow_ne_zero 4 hp0) (by linear_combination h)

/-- `a⁴ + 4b⁴` is never a square: Euler has it on p. 134, Theorem 2, Corollary 4. -/
@[euler "E98, 134"]
theorem four_never : Never 4 := by
  rintro a b ha hb ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : 0 < a ^ 4 := by positivity
    have : 0 < b ^ 4 := by positivity
    linarith
  refine four_descent (c.natAbs + 1) a b |c| ha hb (abs_pos.2 hc0) (by push_cast; omega) ?_
  rw [sq_abs, hc, sq]

/-- `a⁴ + 4t⁴b⁴` is never a square, for `t ≠ 0`. -/
@[euler "E98, 143-144"]
theorem four_mul_pow_never {t : ℤ} (ht : t ≠ 0) : Never (4 * t ^ 4) := fun a b ha hb h ↦
  four_never a (t * b) ha (mul_ne_zero ht hb) (by convert h using 1; ring)

/-- **Corollaries 1, 2 and 3 are false for `k = 4`**, though the hypothesis holds: with
`α = β = 1`, `x = 2`, `y = 1` the form of Corollary 1 is `64 = 8²`; with `α = 2`,
`β = x = y = 1` that of Corollary 3 is `16 = 4²`. -/
@[euler "E98, 143-144"]
theorem corollaries_fail : Never 4 ∧
    IsSquare (2 * 1 ^ 3 * 1 * 2 ^ 4 + 8 * 4 * 1 * 1 ^ 3 * 1 ^ 4 : ℤ) ∧
    IsSquare (2 ^ 3 * 1 * 1 ^ 4 + 4 * 2 * 1 ^ 3 * 1 ^ 4 : ℤ) :=
  ⟨four_never, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩⟩

/-- The same failure for every `k = 4t⁴`: `α = 2`, `β = y = 1`, `x = t` give `(4t²)²`. -/
@[euler "E98, 143-144"]
theorem corollaries_fail_family {t : ℤ} (ht : t ≠ 0) : Never (4 * t ^ 4) ∧
    2 ^ 3 * 1 * t ^ 4 + (4 * t ^ 4) * 2 * 1 ^ 3 * 1 ^ 4 = (4 * t ^ 2) ^ 2 :=
  ⟨four_mul_pow_never ht, by ring⟩

/-- **Corollary 3 corrected.** When `a⁴ + kb⁴` is never a square, `α³βx⁴ + kαβ³y⁴` is never a
square other than `0` if and only if `k` is not of the form `4t⁴`. -/
@[euler "E98, 144"]
theorem corollary_three_iff {k : ℤ} (h : Never k) :
    (∀ α β x y : ℤ, α ≠ 0 → β ≠ 0 → x ≠ 0 → y ≠ 0 →
      α ^ 3 * β * x ^ 4 + k * α * β ^ 3 * y ^ 4 ≠ 0 →
      ¬ IsSquare (α ^ 3 * β * x ^ 4 + k * α * β ^ 3 * y ^ 4)) ↔ ∀ t : ℤ, k ≠ 4 * t ^ 4 := by
  constructor
  · rintro H t rfl
    have ht : t ≠ 0 := by
      rintro rfl
      exact h 1 1 one_ne_zero one_ne_zero ⟨1, by norm_num⟩
    have e : 2 ^ 3 * 1 * t ^ 4 + 4 * t ^ 4 * 2 * 1 ^ 3 * 1 ^ 4 = 4 * t ^ 2 * (4 * t ^ 2) := by
      ring
    exact H 2 1 t 1 two_ne_zero one_ne_zero ht one_ne_zero (by rw [e]; positivity) ⟨_, e⟩
  · intro hk α β x y hα hβ hx hy h0
    refine corollary_three h (fun t ht ↦ ?_) hα hβ hx hy h0
    obtain ⟨s, rfl⟩ : (2 : ℤ) ∣ t :=
      Int.prime_two.dvd_of_dvd_pow (n := 4) ⟨2 * k, by rw [← ht]; ring⟩
    exact hk s (by linarith)

end Euler.E098
