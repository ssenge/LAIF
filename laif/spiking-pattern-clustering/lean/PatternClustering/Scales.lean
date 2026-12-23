import Mathlib

/-!
# Few scales

Numbers `v q = ∑ i, y q i * z i` with coefficients in `{-1, 0, 1}` that shrink at least by the factor `2`
from one to the next: if there are `r` of them and `z` has `d` entries, then `2 ^ r ≤ (2 r + 1) ^ d`,
so `r = O(d log d)`.
-/

namespace PatternClustering

open Finset

/-- In a sequence that halves in every step, each term is larger than the sum of all later ones. -/
theorem tail_le {v : ℕ → ℝ} {r : ℕ} (hh : ∀ q, q + 1 < r → 2 * v (q + 1) ≤ v q) (a : ℕ) :
    ∀ n, a + n < r → ∑ q ∈ Ico (a + 1) (a + 1 + n), v q ≤ v a - v (a + n) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hh (a + n) (by omega)
    rw [← add_assoc (a + 1) n 1, sum_Ico_succ_top (by omega)]
    have e1 : a + 1 + n = a + n + 1 := by omega
    have e2 : a + (n + 1) = a + n + 1 := by omega
    rw [e1] at h1 ⊢
    rw [e2]
    linarith

theorem sum_lt_of_first {v : ℕ → ℝ} {r : ℕ} (hv : ∀ q < r, 0 < v q) (hh : ∀ q, q + 1 < r → 2 * v (q + 1) ≤ v q)
    {A B : Finset ℕ} (hA : A ⊆ range r) (hB : B ⊆ range r) {a : ℕ} (ha : a ∈ A) (hab : ∀ b ∈ B, a < b) :
    ∑ q ∈ B, v q < ∑ q ∈ A, v q := by
  have har : a < r := mem_range.1 (hA ha)
  have h1 : v a ≤ ∑ q ∈ A, v q :=
    single_le_sum (f := v) (fun q hq => (hv q (mem_range.1 (hA hq))).le) ha
  have hsub : B ⊆ Ico (a + 1) (a + 1 + (r - 1 - a)) := by
    intro b hb
    have h2 := hab b hb
    have h3 := mem_range.1 (hB hb)
    rw [mem_Ico]
    omega
  have h4 : ∑ q ∈ B, v q ≤ ∑ q ∈ Ico (a + 1) (a + 1 + (r - 1 - a)), v q := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
    rw [mem_Ico] at hq
    exact (hv q (by omega)).le
  have h5 := tail_le hh a (r - 1 - a) (by omega)
  have h6 := hv (a + (r - 1 - a)) (by omega)
  linarith

/-- Different sets of indices have different sums. -/
theorem sum_injOn {v : ℕ → ℝ} {r : ℕ} (hv : ∀ q < r, 0 < v q) (hh : ∀ q, q + 1 < r → 2 * v (q + 1) ≤ v q)
    {s t : Finset ℕ} (hs : s ⊆ range r) (ht : t ⊆ range r) (h : ∑ q ∈ s, v q = ∑ q ∈ t, v q) : s = t := by
  classical
  by_contra hne
  have hd : ∑ q ∈ s \ t, v q = ∑ q ∈ t \ s, v q := by
    have h1 := sum_inter_add_sum_sdiff s t v
    have h2 := sum_inter_add_sum_sdiff t s v
    rw [inter_comm] at h2
    linarith
  have hU : ((s \ t) ∪ (t \ s)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [union_eq_empty, sdiff_eq_empty_iff_subset, sdiff_eq_empty_iff_subset] at h0
    exact hne (Subset.antisymm h0.1 h0.2)
  have hm := min'_mem _ hU
  have hle : ∀ b ∈ (s \ t) ∪ (t \ s), ((s \ t) ∪ (t \ s)).min' hU ≤ b := fun b hb => min'_le _ b hb
  generalize ((s \ t) ∪ (t \ s)).min' hU = a at hm hle
  rcases mem_union.1 hm with ha | ha
  · refine (sum_lt_of_first hv hh (sdiff_subset.trans hs) (sdiff_subset.trans ht) ha fun b hb => ?_).ne' hd
    refine lt_of_le_of_ne (hle b (mem_union_right _ hb)) ?_
    rintro rfl
    exact (mem_sdiff.1 hb).2 (mem_sdiff.1 ha).1
  · refine (sum_lt_of_first hv hh (sdiff_subset.trans ht) (sdiff_subset.trans hs) ha fun b hb => ?_).ne hd
    refine lt_of_le_of_ne (hle b (mem_union_left _ hb)) ?_
    rintro rfl
    exact (mem_sdiff.1 hb).2 (mem_sdiff.1 ha).1

/-- `r` numbers that halve in every step and are combinations of `d` reals with coefficients in `{-1, 0, 1}`
satisfy `2 ^ r ≤ (2 r + 1) ^ d`. -/
theorem two_pow_le {d r : ℕ} (z : Fin d → ℝ) (y : ℕ → Fin d → ℤ) (hy : ∀ q i, |y q i| ≤ 1)
    (hv : ∀ q < r, 0 < ∑ i, (y q i : ℝ) * z i)
    (hh : ∀ q, q + 1 < r → 2 * ∑ i, (y (q + 1) i : ℝ) * z i ≤ ∑ i, (y q i : ℝ) * z i) :
    2 ^ r ≤ (2 * r + 1) ^ d := by
  classical
  let F : Finset ℕ → Fin d → ℤ := fun s i => ∑ q ∈ s, y q i
  have hF : ∀ s : Finset ℕ, ∑ i, (F s i : ℝ) * z i = ∑ q ∈ s, ∑ i, (y q i : ℝ) * z i := by
    intro s
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [F]
    rw [Int.cast_sum, sum_mul]
  have hmaps : ∀ s ∈ (range r).powerset, F s ∈ Fintype.piFinset (fun _ : Fin d => Icc (-(r : ℤ)) r) := by
    intro s hs
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_Icc, ← abs_le]
    have h1 : |F s i| ≤ ∑ q ∈ s, |y q i| := abs_sum_le_sum_abs _ _
    have h2 : ∑ q ∈ s, |y q i| ≤ ∑ _q ∈ s, (1 : ℤ) := sum_le_sum fun q _ => hy q i
    have h3 : s.card ≤ r := by
      have := card_le_card (mem_powerset.1 hs)
      rwa [card_range] at this
    have h4 : ∑ _q ∈ s, (1 : ℤ) = s.card := by rw [sum_const, nsmul_eq_mul, mul_one]
    have h5 : (s.card : ℤ) ≤ r := by exact_mod_cast h3
    linarith
  have hinj : Set.InjOn F ((range r).powerset : Finset (Finset ℕ)) := by
    intro s hs t ht hst
    refine sum_injOn hv hh (mem_powerset.1 (mem_coe.1 hs)) (mem_powerset.1 (mem_coe.1 ht)) ?_
    rw [← hF s, ← hF t, hst]
  have hc := card_le_card_of_injOn F hmaps hinj
  rw [card_powerset, card_range, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc] at hc
  have e : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rwa [e] at hc

/-- The hypotheses can hold: the two numbers `2` and `1`. -/
example : (∀ q < 2, 0 < ∑ i : Fin 2, ((if q = i.1 then 1 else 0 : ℤ) : ℝ) * (![2, 1] : Fin 2 → ℝ) i) ∧
    ∀ q, q + 1 < 2 → 2 * ∑ i : Fin 2, ((if q + 1 = i.1 then 1 else 0 : ℤ) : ℝ) * (![2, 1] : Fin 2 → ℝ) i ≤
      ∑ i : Fin 2, ((if q = i.1 then 1 else 0 : ℤ) : ℝ) * (![2, 1] : Fin 2 → ℝ) i := by
  constructor
  · intro q hq
    interval_cases q <;> simp [Fin.sum_univ_two]
  · intro q hq
    obtain rfl : q = 0 := by omega
    simp [Fin.sum_univ_two]

end PatternClustering
