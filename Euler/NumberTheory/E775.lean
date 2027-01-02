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
# Euler, E775: two numbers whose sum, more or less the square of either, is a square (§ 1, p. 46)

Leonhard Euler, « De binis numeris quorum summa sive aucta sive minuta tam unius quam alterius
quadrato producat quadrata », Mémoires de l'Académie Impériale des Sciences de St. Pétersbourg 11
(presented 1780, printed 1830), pp. 46–48.

**What the page states.** Two numbers `x/z`, `y/z` are sought such that `(x + y)z ± xx` and
`(x + y)z ± yy` are squares. Euler gives `x = 9028`, `y = 3124`, `z = 5·37²·61²/(2·49·31)`, « which
are without doubt the least ».

**What this file proves.** His numbers are a solution (`euler_solution`), but not the least:
`x = 2448`, `y = 4032`, `z = 3757` is another (`smaller_solution`), and the terms of its fractions
are much smaller than those of his, whose least common denominator is `25470245` (`euler_lowest`,
`smaller_lowest`). It is the least: for two different positive numbers `x/z`, `y/z` that satisfy
the four conditions, `z ≥ 3757` and the greatest of `x`, `y`, `z` is at least `4032`
(`least_solution`, with Euler's integer form `least_nat`); so the least common denominator of
two such numbers is at least `3757` (`least_common_denominator`). The proof follows § 2: if
`N ± xx` are both squares then `xx = 2AB` and `N = AA + BB`, whence `x = 2dpq` and
`N = d²(4p⁴ + q⁴)` with `q` odd (`shape_of_squares`); the pairs `(N, x)` with `z < 4032` are
listed, sorted by `N`, and the kernel checks that no two with the same `N` give a solution other
than `2448/3757`, `4032/3757` (`check_entries`, by `decide +kernel`). That the two numbers
must differ is needed: `8/5` and `8/5`, the « solutio incongrua » of § 4, satisfy the conditions
(`equal_solution`).

**Limits.** Only positive numbers are considered (Euler's are positive); whether a negative
number with a positive one gives a smaller solution is not examined (a search up to denominator
400 found none). The minimality is in the two measures above, the common denominator `z` and the
greatest of `x`, `y`, `z`; other measures (e.g. the height of each fraction separately) are not
treated. The kernel check of `check_entries` takes about a minute and a half.
-/

namespace Euler.E775

/-- The four conditions of **§ 1**, for the numbers `a = x/z` and `b = y/z`. -/
def Solution (a b : ℚ) : Prop :=
  IsSquare (a + b + a ^ 2) ∧ IsSquare (a + b - a ^ 2) ∧
    IsSquare (a + b + b ^ 2) ∧ IsSquare (a + b - b ^ 2)

/-- Euler's two numbers. -/
def eulerZ : ℚ := 5 * 37 ^ 2 * 61 ^ 2 / (2 * 49 * 31)

/-- Euler's solution is right. -/
@[euler "E775, 46"]
theorem euler_solution : Solution (9028 / eulerZ) (3124 / eulerZ) := by
  refine ⟨⟨6 * 37 * 61 / eulerZ, ?_⟩, ⟨2 * 37 * 61 / eulerZ, ?_⟩, ⟨10566 / eulerZ, ?_⟩,
    ⟨9598 / eulerZ, ?_⟩⟩ <;> norm_num [eulerZ]

/-- A solution in smaller numbers. -/
@[euler "E775, 46"]
theorem smaller_solution : Solution (2448 / 3757) (4032 / 3757) :=
  ⟨⟨5508 / 3757, by norm_num⟩, ⟨4284 / 3757, by norm_num⟩, ⟨6372 / 3757, by norm_num⟩,
    ⟨2844 / 3757, by norm_num⟩⟩

/-- Euler's two numbers with their least common denominator, `25470245`. -/
@[euler "E775, 46"]
theorem euler_lowest : 9028 / eulerZ = 27427064 / 25470245 ∧
    3124 / eulerZ = 9490712 / 25470245 ∧
    Nat.gcd (Nat.gcd 27427064 9490712) 25470245 = 1 := by
  norm_num [eulerZ]

/-- The three terms `2448`, `4032`, `3757` are smaller than each of Euler's. -/
@[euler "E775, 46"]
theorem smaller_lowest : Nat.gcd (Nat.gcd 2448 4032) 3757 = 1 ∧
    max 2448 (max 4032 3757) < min 27427064 (min 9490712 25470245) := by
  decide

/-- If `g² ∣ 2m²` then `g ∣ m`. -/
theorem dvd_of_sq_dvd_two_mul_sq {g m : ℕ} (hg : 0 < g) (h : g ^ 2 ∣ 2 * m ^ 2) : g ∣ m := by
  obtain ⟨k, g', m', hk, hco, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left m hg)
  have h' : g' ^ 2 ∣ 2 * m' ^ 2 := by
    have : g' ^ 2 * k ^ 2 ∣ 2 * m' ^ 2 * k ^ 2 := by
      convert h using 1 <;> ring
    exact Nat.dvd_of_mul_dvd_mul_right (by positivity) this
  have h2 : g' ^ 2 ∣ 2 := (Nat.Coprime.pow 2 2 hco).dvd_of_dvd_mul_right h'
  have hg' : 0 < g' := by rcases Nat.eq_zero_or_pos g' with h0 | h0 <;> simp_all
  have : g' ^ 2 ≤ 2 := Nat.le_of_dvd two_pos h2
  have : g' = 1 := by nlinarith
  subst this
  simp

/-- A coprime product equal to a square: the first factor is a square. -/
theorem sq_of_coprime_mul {a b c : ℕ} (hab : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ p, a = p ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hab) h

/-- The shape of two squares differing by twice a square, as Euler's § 2 uses it. -/
theorem shape_of_squares {N x P Q : ℕ} (hx : 0 < x) (h1 : N + x ^ 2 = P ^ 2)
    (hle : x ^ 2 ≤ N) (h2 : N - x ^ 2 = Q ^ 2) :
    ∃ d p q, 0 < d ∧ 0 < p ∧ q % 2 = 1 ∧ x = 2 * d * p * q ∧
      N = d ^ 2 * (4 * p ^ 4 + q ^ 4) := by
  have hN : N = x ^ 2 + Q ^ 2 := by omega
  subst hN
  have hQP : Q ≤ P := by nlinarith
  have hev : Even (P + Q) := by
    have : Even ((P + Q) ^ 2) := ⟨x ^ 2 + Q ^ 2 + P * Q, by nlinarith⟩
    exact (Nat.even_pow' two_ne_zero).mp this
  obtain ⟨u, hu⟩ := hev
  obtain ⟨v, hv⟩ : ∃ v, P = u + v := ⟨P - u, by omega⟩
  have hQ : Q + v = u := by omega
  have huv : x ^ 2 = 2 * u * v := by
    subst hv; rw [← hQ] at h1; nlinarith
  have hxe : Even x := by
    have : Even (x ^ 2) := ⟨u * v, by rw [huv]; ring⟩
    exact (Nat.even_pow' two_ne_zero).mp this
  obtain ⟨m, rfl⟩ := hxe
  have hm : 0 < m := by omega
  have huv' : u * v = 2 * m ^ 2 := by nlinarith
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · simp [h] at huv'; omega
    · exact h
  obtain ⟨g, a, b, hg, hab, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left v hu0)
  obtain ⟨c, rfl⟩ : g ∣ m := dvd_of_sq_dvd_two_mul_sq hg ⟨a * b, by rw [← huv']; ring⟩
  have habc : a * b = 2 * c ^ 2 := by
    have : a * b * g ^ 2 = 2 * c ^ 2 * g ^ 2 :=
      calc a * b * g ^ 2 = a * g * (b * g) := by ring
        _ = 2 * (g * c) ^ 2 := huv'
        _ = 2 * c ^ 2 * g ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hQz : (Q : ℤ) = a * g - b * g := by
    have : (Q : ℤ) + b * g = a * g := by exact_mod_cast hQ
    linarith
  rcases Nat.even_or_odd a with ⟨a', rfl⟩ | hao
  · -- `a` even, `b` odd
    have hbo : Odd b := by
      rcases Nat.even_or_odd b with ⟨b', rfl⟩ | h
      · have := Nat.Coprime.gcd_eq_one hab
        have h2 : 2 ∣ Nat.gcd (a' + a') (b' + b') := Nat.dvd_gcd ⟨a', by ring⟩ ⟨b', by ring⟩
        omega
      · exact h
    have hab' : Nat.Coprime a' b := Nat.Coprime.coprime_dvd_left ⟨2, by ring⟩ hab
    have h3 : a' * b = c ^ 2 := by nlinarith
    obtain ⟨p, rfl⟩ := sq_of_coprime_mul hab' h3
    obtain ⟨q, rfl⟩ := sq_of_coprime_mul hab'.symm (by rw [mul_comm]; exact h3)
    have hcpq : c = p * q := by
      have : c ^ 2 = (p * q) ^ 2 := by rw [← h3]; ring
      exact (Nat.pow_left_injective two_ne_zero) this
    subst hcpq
    refine ⟨g, p, q, hg, ?_, ?_, by ring, ?_⟩
    · rcases Nat.eq_zero_or_pos p with h | h
      · simp [h] at hc
      · exact h
    · exact Nat.odd_iff.mp (Nat.Odd.of_mul_right (by simpa [sq] using hbo))
    · zify at hQz ⊢; rw [hQz]; ring
  · -- `a` odd, `b` even
    obtain ⟨b', rfl⟩ : Even b := by
      have : Even (a * b) := ⟨c ^ 2, by rw [habc]; ring⟩
      rcases Nat.even_mul.mp this with h | h
      · exact absurd h (Nat.not_even_iff_odd.mpr hao)
      · exact h
    have hab' : Nat.Coprime a b' := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hab
    have h3 : a * b' = c ^ 2 := by nlinarith
    obtain ⟨q, rfl⟩ := sq_of_coprime_mul hab' h3
    obtain ⟨p, rfl⟩ := sq_of_coprime_mul hab'.symm (by rw [mul_comm]; exact h3)
    have hcpq : c = p * q := by
      have : c ^ 2 = (p * q) ^ 2 := by rw [← h3]; ring
      exact (Nat.pow_left_injective two_ne_zero) this
    subst hcpq
    refine ⟨g, p, q, hg, ?_, ?_, by ring, ?_⟩
    · rcases Nat.eq_zero_or_pos p with h | h
      · simp [h] at hc
      · exact h
    · exact Nat.odd_iff.mp (Nat.Odd.of_mul_right (by simpa [sq] using hao))
    · zify at hQz ⊢; rw [hQz]; ring
/-- Every pair `(N, x)` with `N = d²(4p⁴ + q⁴)`, `x = 2dpq`, `q` odd, `dpq ≤ 4031` and
`N ≤ 4·4031²`. -/
def entries : List (ℕ × ℕ) :=
  (List.range' 1 63).flatMap fun p =>
    (List.range 45).flatMap fun k =>
      (List.range' 1 (4031 / (p * (2 * k + 1)))).filterMap fun d =>
        if d ^ 2 * (4 * p ^ 4 + (2 * k + 1) ^ 4) ≤ 64995844 then
          some (d ^ 2 * (4 * p ^ 4 + (2 * k + 1) ^ 4), 2 * d * p * (2 * k + 1))
        else none

/-- Two entries `(N, x)`, `(N, y)` give no solution with `z < 4032`, except one with
`3757 ≤ z` and `4032 ≤ max x y`. -/
def harmless (e f : ℕ × ℕ) : Bool :=
  e.2 == f.2 || e.1 % (e.2 + f.2) != 0 || 4032 ≤ e.1 / (e.2 + f.2) ||
    (3757 ≤ e.1 / (e.2 + f.2) && 4032 ≤ max e.2 f.2)

/-- `e` against the entries that follow it with the same `N`. -/
def grp (e : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | f :: t => if f.1 = e.1 then harmless e f && grp e t else true

/-- Every entry against those that follow it with the same `N`. -/
def chk : List (ℕ × ℕ) → Bool
  | [] => true
  | e :: t => grp e t && chk t

/-- The list is sorted by its first coordinate. -/
def sortedB : List (ℕ × ℕ) → Bool
  | a :: b :: t => a.1 ≤ b.1 && sortedB (b :: t)
  | _ => true

/-- Merging two lists, with fuel. -/
def merge : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l₂ => l₂
  | _ + 1, a :: s, [] => a :: s
  | n + 1, a :: s, b :: t =>
    if a.1 ≤ b.1 then a :: merge n s (b :: t) else b :: merge n (a :: s) t

/-- Merge sort by the first coordinate, with fuel. -/
def msort : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l => l
  | n + 1, l => if l.length ≤ 1 then l else
      merge l.length (msort n (l.take (l.length / 2))) (msort n (l.drop (l.length / 2)))

/-- Merging keeps every entry. -/
theorem mem_merge (n : ℕ) (l₁ l₂ : List (ℕ × ℕ)) (e : ℕ × ℕ) (h : e ∈ l₁ ∨ e ∈ l₂) :
    e ∈ merge n l₁ l₂ := by
  induction n generalizing l₁ l₂ with
  | zero => simpa [merge] using h
  | succ n ih =>
    match l₁, l₂ with
    | [], l₂ => simpa [merge] using h
    | a :: s, [] => simpa [merge] using h
    | a :: s, b :: t =>
      simp only [merge]
      split_ifs
      · rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih _ _ (Or.inl h))
        · exact List.mem_cons_of_mem _ (ih _ _ (Or.inr h))
      · rcases h with h | h
        · exact List.mem_cons_of_mem _ (ih _ _ (Or.inl h))
        · rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih _ _ (Or.inr h))

/-- Sorting keeps every entry. -/
theorem mem_msort (n : ℕ) (l : List (ℕ × ℕ)) (e : ℕ × ℕ) (h : e ∈ l) : e ∈ msort n l := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih =>
    simp only [msort]
    split_ifs
    · exact h
    · apply mem_merge
      rw [← List.take_append_drop (l.length / 2) l, List.mem_append] at h
      exact h.imp (ih _) (ih _)

/-- What `sortedB` checks. -/
theorem pairwise_of_sortedB (l : List (ℕ × ℕ)) (h : sortedB l = true) :
    l.Pairwise (fun a b => a.1 ≤ b.1) := by
  have hc : l.IsChain (fun a b => a.1 ≤ b.1) := by
    induction l with
    | nil => exact List.isChain_nil
    | cons a t ih =>
      match t, h, ih with
      | [], _, _ => exact List.isChain_singleton a
      | b :: t, h, ih =>
        simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
        exact List.isChain_cons_cons.mpr ⟨h.1, ih h.2⟩
  exact List.isChain_iff_pairwise.mp hc

/-- What `grp` checks, in a sorted list. -/
theorem grp_spec (e : ℕ × ℕ) (t : List (ℕ × ℕ))
    (hs : (e :: t).Pairwise (fun a b => a.1 ≤ b.1)) (hg : grp e t = true) (f : ℕ × ℕ)
    (hf : f ∈ t) (he : f.1 = e.1) : harmless e f = true := by
  induction t with
  | nil => simp at hf
  | cons b t ih =>
    simp only [grp] at hg
    split_ifs at hg with hb
    · simp only [Bool.and_eq_true] at hg
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hg.1
      · exact ih (List.Pairwise.sublist (List.Sublist.cons_cons _ (List.sublist_cons_self _ _))
          hs) hg.2 hf
    · exfalso
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hb he
      · have h1 : e.1 ≤ b.1 := List.rel_of_pairwise_cons hs List.mem_cons_self
        have h2 : b.1 ≤ f.1 := List.rel_of_pairwise_cons (List.Pairwise.of_cons hs) hf
        omega

/-- What `chk` checks, in a sorted list: any two entries with the same `N`. -/
theorem chk_spec (l : List (ℕ × ℕ)) (hs : l.Pairwise (fun a b => a.1 ≤ b.1))
    (hc : chk l = true) (e f : ℕ × ℕ) (he : e ∈ l) (hf : f ∈ l) (hef : e.1 = f.1) :
    harmless e f = true ∨ harmless f e = true := by
  induction l with
  | nil => simp at he
  | cons a t ih =>
    simp only [chk, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp he with rfl | he' <;> rcases List.mem_cons.mp hf with rfl | hf'
    · simp [harmless]
    · exact Or.inl (grp_spec _ _ hs hc.1 f hf' hef.symm)
    · exact Or.inr (grp_spec _ _ hs hc.1 e he' hef)
    · exact ih (List.Pairwise.of_cons hs) hc.2 he' hf'


/-- The list `entries` holds every pair it is meant to hold. -/
theorem mem_entries {d p k : ℕ} (hd : 0 < d) (hp : 0 < p) (hb : d * p * (2 * k + 1) ≤ 4031)
    (hN : d ^ 2 * (4 * p ^ 4 + (2 * k + 1) ^ 4) ≤ 64995844) :
    (d ^ 2 * (4 * p ^ 4 + (2 * k + 1) ^ 4), 2 * d * p * (2 * k + 1)) ∈ entries := by
  have hp63 : p < 64 := by
    by_contra h
    have : 64 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h4 := (Nat.le_add_right (4 * p ^ 4) ((2 * k + 1) ^ 4)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < d ^ 2)).trans hN)
    linarith
  have hk : k < 45 := by
    by_contra h
    have : 91 ^ 4 ≤ (2 * k + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h4 := (Nat.le_add_left ((2 * k + 1) ^ 4) (4 * p ^ 4)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < d ^ 2)).trans hN)
    linarith
  have hd' : d < 1 + 4031 / (p * (2 * k + 1)) := by
    have : d ≤ 4031 / (p * (2 * k + 1)) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [← mul_assoc]; exact hb)
    omega
  simp only [entries, List.mem_flatMap, List.mem_range'_1, List.mem_range, List.mem_filterMap]
  exact ⟨p, ⟨hp, by omega⟩, k, hk, d, ⟨hd, hd'⟩, by simp [hN]⟩
/-- The kernel check: the entries, sorted by `N`, have no two with the same `N` that give a
solution with `z < 4032`, save one with `3757 ≤ z` and `4032 ≤ max x y`. -/
theorem check_entries :
    (sortedB (msort 20 entries) && chk (msort 20 entries)) = true := by
  decide +kernel

/-- If `N ± xx` are squares, with `x ≤ 8062` and `N ≤ 4·4031²`, then `(N, x)` is in the
sorted list. -/
theorem mem_of_squares {N x : ℕ} (hx : 0 < x) (h1 : IsSquare (N + x ^ 2)) (hle : x ^ 2 ≤ N)
    (h2 : IsSquare (N - x ^ 2)) (hxb : x ≤ 8062) (hN : N ≤ 64995844) :
    (N, x) ∈ msort 20 entries := by
  obtain ⟨P, hP⟩ := h1
  obtain ⟨Q, hQ⟩ := h2
  obtain ⟨d, p, q, hd, hp, hq, rfl, rfl⟩ :=
    shape_of_squares hx (by rw [hP]; ring) hle (by rw [hQ]; ring)
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  exact mem_msort _ _ _ (mem_entries hd hp (by linarith) hN)

/-- **§ 1, p. 46**, in Euler's integer form: if `x ≠ y` are positive and `(x + y)z ± xx`,
`(x + y)z ± yy` are squares with `z < 4032`, then `z ≥ 3757` and `x` or `y` is at least `4032`. -/
@[euler "E775, 46"]
theorem least_nat {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hz : z < 4032)
    (h1 : IsSquare ((x + y) * z + x ^ 2)) (h2 : x ^ 2 ≤ (x + y) * z)
    (h3 : IsSquare ((x + y) * z - x ^ 2)) (h4 : IsSquare ((x + y) * z + y ^ 2))
    (h5 : y ^ 2 ≤ (x + y) * z) (h6 : IsSquare ((x + y) * z - y ^ 2)) :
    3757 ≤ z ∧ 4032 ≤ max x y := by
  have hxz : x ≤ 2 * z ∧ y ≤ 2 * z := by
    rcases le_total y x with h | h <;> constructor <;> nlinarith
  have hN : (x + y) * z ≤ 64995844 := by nlinarith
  have hs := check_entries
  simp only [Bool.and_eq_true] at hs
  have := chk_spec _ (pairwise_of_sortedB _ hs.1) hs.2 _ _
    (mem_of_squares hx h1 h2 h3 (by omega) hN) (mem_of_squares hy h4 h5 h6 (by omega) hN) rfl
  have hm : (x + y) * z % (x + y) = 0 := Nat.mul_mod_right _ _
  have hd : (x + y) * z / (x + y) = z := Nat.mul_div_cancel_left _ (by omega)
  have hm' : (x + y) * z % (y + x) = 0 := by rw [add_comm y x]; exact hm
  have hd' : (x + y) * z / (y + x) = z := by rw [add_comm y x]; exact hd
  simp only [harmless, add_comm y x, hm, hd] at this
  simp only [beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, or_false] at this
  rcases this with ((h | h) | h) | ((h | h) | h) <;> omega
/-- From the numbers `x/z`, `y/z` back to the integer formulas of **§ 1**. -/
theorem conds_of_solution {x y z w : ℕ} (hz : 0 < z)
    (hp : IsSquare ((x : ℚ) / z + y / z + (w / z) ^ 2))
    (hm : IsSquare ((x : ℚ) / z + y / z - (w / z) ^ 2)) :
    IsSquare ((x + y) * z + w ^ 2) ∧ w ^ 2 ≤ (x + y) * z ∧ IsSquare ((x + y) * z - w ^ 2) := by
  have hz' : (z : ℚ) ≠ 0 := by positivity
  have key : ∀ A : ℕ, IsSquare ((A : ℚ) / z ^ 2) → IsSquare A := by
    rintro A ⟨r, hr⟩
    rw [← Rat.isSquare_natCast_iff]
    refine ⟨r * z, ?_⟩
    rw [div_eq_iff (by positivity)] at hr
    rw [hr]; ring
  have hle : w ^ 2 ≤ (x + y) * z := by
    have h0 := hm.nonneg
    have : ((w : ℚ)) ^ 2 ≤ ((x + y) * z : ℚ) := by
      have e : (x : ℚ) / z + y / z - (w / z) ^ 2 = (((x + y) * z : ℚ) - w ^ 2) / z ^ 2 := by
        field_simp
      rw [e] at h0
      have := (div_nonneg_iff.mp h0)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · have : (0 : ℚ) < z ^ 2 := by positivity
        linarith
    exact_mod_cast this
  refine ⟨key _ ?_, hle, key _ ?_⟩
  · convert hp using 1; push_cast; field_simp
  · convert hm using 1; push_cast [hle]; field_simp

/-- **§ 1, p. 46.** No solution is smaller than `x = 2448`, `y = 4032`, `z = 3757`: if `x/z` and
`y/z` are two different positive numbers, then `z ≥ 3757` and the greatest of `x`, `y`, `z` is at
least `4032`. -/
@[euler "E775, 46"]
theorem least_solution {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : x ≠ y)
    (h : Solution (x / z) (y / z)) : 3757 ≤ z ∧ 4032 ≤ max x (max y z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨a1, a2, a3⟩ := conds_of_solution hz h1 h2
  obtain ⟨b1, b2, b3⟩ := conds_of_solution hz h3 h4
  by_cases hz' : z < 4032
  · have := least_nat hx hy hxy hz' a1 a2 a3 b1 b2 b3
    omega
  · omega

/-- **§ 1, p. 46.** In lowest terms: two different positive numbers that satisfy the four
conditions have a least common denominator of at least `3757`, that of `2448/3757` and
`4032/3757`. -/
@[euler "E775, 46"]
theorem least_common_denominator {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h : Solution a b) : 3757 ≤ Nat.lcm a.den b.den := by
  set D := Nat.lcm a.den b.den
  have hD0 : 0 < D := Nat.lcm_pos a.den_pos b.den_pos
  have nat_of : ∀ c : ℚ, 0 < c → c.den ∣ D → ∃ n : ℕ, 0 < n ∧ c = n / D := by
    intro c hc ⟨k, hk⟩
    refine ⟨c.num.toNat * k, ?_, ?_⟩
    · have := Rat.num_pos.mpr hc
      have : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
      have : 0 < c.num.toNat := by omega
      positivity
    · rw [eq_div_iff (by positivity), hk]
      have e : ((c.num.toNat : ℕ) : ℚ) = (c.num : ℚ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.mpr hc).le]
      push_cast
      rw [e, ← Rat.mul_den_eq_num]
      ring
  obtain ⟨x, hx, hxa⟩ := nat_of a ha (Nat.dvd_lcm_left _ _)
  obtain ⟨y, hy, hyb⟩ := nat_of b hb (Nat.dvd_lcm_right _ _)
  rw [hxa, hyb] at h
  exact (least_solution hx hy hD0 (by rintro rfl; exact hab (hxa.trans hyb.symm)) h).1

/-- **§ 4, p. 48.** The « solutio incongrua » `f = 1`: the two numbers equal, `8/5` and `8/5`.
This is why the numbers are taken different above. -/
@[euler "E775, 48"]
theorem equal_solution : Solution (8 / 5) (8 / 5) :=
  ⟨⟨12 / 5, by norm_num⟩, ⟨4 / 5, by norm_num⟩, ⟨12 / 5, by norm_num⟩, ⟨4 / 5, by norm_num⟩⟩

end Euler.E775
