import LegF

/-!
# Rank counts for powers and quadratics

The fibres of the power map have size at most `gcd(d,q-1)`.
For a quadratic in odd characteristic precisely one fibre is a singleton.
Writing `m` for the number of roots of `h - D`, the two surviving rank counts
have sum `q - m` and difference zero for `m = 1` and one otherwise.
-/

open Finset Polynomial LegF
noncomputable section
namespace U08Z

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The probability summed over all surviving ranks. -/
def rankSum (h : F[X]) (D : F) : ℝ :=
  ∑ j ∈ range h.natDegree, ((rankDiff h D j).card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2

/-- Within each nonempty fibre all the roots have the same `g`th power. -/
theorem power_fibre_le (d : ℕ) (hd : 1 ≤ d) (y : F) :
    (fibre (X ^ d) y).card ≤ Nat.gcd d (Fintype.card F - 1) := by
  let g := Nat.gcd d (Fintype.card F - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  rcases (fibre (X ^ d) y).eq_empty_or_nonempty with h0 | ⟨t, ht⟩
  · simp [h0]
  have ht' : t ^ d = y := by simpa [fibre] using ht
  have hs : fibre (X ^ d) y ⊆ fibre (X ^ g) (t ^ g) := by
    intro x hx
    have he : x ^ d = t ^ d := by rw [ht']; simpa [fibre] using hx
    simp only [fibre, mem_filter, mem_univ, true_and, eval_pow, eval_X]
    by_cases ht0 : t = 0
    · rw [ht0, zero_pow (by omega : d ≠ 0)] at he
      rw [eq_zero_of_pow_eq_zero he, ht0]
    have hx0 : x ≠ 0 := fun h => pow_ne_zero d ht0 (he.symm.trans (by
      rw [h, zero_pow (by omega : d ≠ 0)]))
    have h1 : (x / t) ^ d = 1 := by
      rw [div_pow, he, div_self (pow_ne_zero d ht0)]
    have h2 := FiniteField.pow_card_sub_one_eq_one (x / t) (div_ne_zero hx0 ht0)
    have h3 : (x / t) ^ g = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp
        (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2))
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero g ht0)] at h3
  have hdeg : 1 ≤ (X ^ g : F[X]).natDegree := by rw [natDegree_X_pow]; exact hg
  exact (card_le_card hs).trans ((fibre_card_le _ hdeg _).trans_eq (natDegree_X_pow g))

/-- The power map needs only `gcd(d,q-1)` ranks in the sum of squares. -/
theorem monomial_value (d : ℕ) (hd : 1 ≤ d) (hq : d < Fintype.card F) (D : F) :
    (1 - (Nat.gcd d (Fintype.card F - 1) : ℝ) / Fintype.card F) ^ 2 /
      Nat.gcd d (Fintype.card F - 1) ≤ rankSum (X ^ d) D := by
  let g := Nat.gcd d (Fintype.card F - 1)
  let h : F[X] := X ^ d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hgd : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)
  have hdeg : h.natDegree = d := natDegree_X_pow d
  let a := fun j => ((rankDiff h D j).card : ℝ)
  have hz : ∀ j, g ≤ j → a j = 0 := by
    intro j hj
    have hempty : rankDiff h D j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      simp only [rankDiff, mem_filter, mem_rankSet] at hy
      exact (not_lt_of_ge ((power_fibre_le d hd y).trans hj)) hy.1
    simp [a, hempty]
  have hsub : range g ⊆ range h.natDegree := range_mono (by omega)
  have hs : ∑ j ∈ range g, a j = (nonzeroCount h D : ℝ) := by
    rw [← sum_rankDiff h (by omega) D, Nat.cast_sum]
    exact sum_subset hsub (fun j _ hj => hz j (le_of_not_gt (mt mem_range.mpr hj)))
  have hN : (Fintype.card F : ℝ) - g ≤ nonzeroCount h D := by
    have he : (fibre h D).card + nonzeroCount h D = Fintype.card F := by
      rw [nonzeroCount_eq, fibre, ← card_univ]
      exact card_filter_add_card_filter_not (fun x => h.eval x = D)
    have hle : (fibre h D).card ≤ g := power_fibre_le d hd D
    rw [sub_le_iff_le_add]
    exact_mod_cast (show Fintype.card F ≤ nonzeroCount h D + g by omega)
  have hss : ∑ j ∈ range g, a j ^ 2 = ∑ j ∈ range h.natDegree, a j ^ 2 := by
    apply sum_subset hsub
    intro j _ hj
    rw [hz j (le_of_not_gt (mt mem_range.mpr hj)), zero_pow (by decide : 2 ≠ 0)]
  have hcs := sq_sum_le_card_mul_sum_sq (s := range g) (f := a)
  rw [card_range, hs, hss] at hcs
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hqr : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hge : (g : ℝ) ≤ Fintype.card F := by exact_mod_cast hgd.trans hq.le
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hge) hN 2
  change (1 - (g : ℝ) / Fintype.card F) ^ 2 / g ≤ rankSum h D
  unfold rankSum
  rw [← sum_div, show (1 - (g : ℝ) / Fintype.card F) ^ 2 / g =
    (((Fintype.card F : ℝ) - g) ^ 2 / g) / (Fintype.card F : ℝ) ^ 2 by field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ hgr, mul_comm]
  exact hsq.trans hcs

/-- The vertex value is the unique value with exactly one preimage. -/
theorem quadratic_vertex (h : F[X]) (hd : h.natDegree = 2) (h2 : (2 : F) ≠ 0) :
    ∃ V : F, ∀ y, (fibre h y).card = 1 ↔ y = V := by
  let a := h.coeff 2
  let b := h.coeff 1
  have ha : a ≠ 0 := by
    have hn : h ≠ 0 := fun e => by simp [e] at hd
    change h.coeff 2 ≠ 0
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have hp := h.as_sum_range_C_mul_X_pow
  rw [hd, sum_range_succ, sum_range_succ, sum_range_one, pow_zero, mul_one, pow_one] at hp
  have he : ∀ x, h.eval x = h.coeff 0 + b * x + a * x ^ 2 := by
    intro x
    conv_lhs => rw [hp]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, a, b]
  let v := -b / (2 * a)
  have hv : 2 * a * v = -b := mul_div_cancel₀ _ (mul_ne_zero h2 ha)
  have diff : ∀ x z, h.eval x - h.eval z = a * (x - z) * (x + z - 2 * v) := by
    intro x z
    rw [he, he]
    linear_combination (x - z) * hv
  refine ⟨h.eval v, fun y => ?_⟩
  rw [card_eq_one_iff_existsUnique]
  simp only [fibre, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, hu⟩
    have hr : h.eval (2 * v - x) = h.eval x := by
      rw [← sub_eq_zero, diff]
      ring
    have hfix := hu (2 * v - x) (hr.trans hx)
    have hxv : x = v := by
      apply mul_left_cancel₀ h2
      linear_combination -hfix
    rw [← hx, hxv]
  · rintro rfl
    refine ⟨v, rfl, fun x hx => ?_⟩
    have hz := sub_eq_zero.mpr hx
    rw [diff, show x + v - 2 * v = x - v by ring, mul_assoc, ← sq] at hz
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left ha))

/-- Removing the hidden value changes the difference of the two rank counts
only when the deleted fibre is the singleton. -/
theorem quadratic_ranks (h : F[X]) (hd : h.natDegree = 2) (h2 : (2 : F) ≠ 0) (D : F) :
    (rankDiff h D 0).card + (rankDiff h D 1).card + (fibre h D).card = Fintype.card F ∧
    (rankDiff h D 0).card = (rankDiff h D 1).card + (if (fibre h D).card = 1 then 0 else 1) := by
  constructor
  · have hs := sum_rankDiff h (by omega) D
    rw [hd, sum_range_succ, sum_range_one] at hs
    rw [hs, add_comm, nonzeroCount_eq, fibre, ← card_univ]
    exact card_filter_add_card_filter_not (fun x => h.eval x = D)
  · obtain ⟨V, hV⟩ := quadratic_vertex h hd h2
    by_cases hv : D = V
    · have he : rankDiff h D 0 = rankDiff h D 1 := by
        ext y
        simp only [rankDiff, mem_filter, mem_rankSet]
        rw [hv]
        exact and_congr_left fun hy => by
          have hn := mt (hV y).mp hy
          omega
      rw [he, ite_eq_left ((hV D).mpr hv), add_zero]
    · have he : rankDiff h D 0 = insert V (rankDiff h D 1) := by
        ext y
        simp only [rankDiff, mem_insert, mem_filter, mem_rankSet]
        have hy := hV y
        by_cases hyV : y = V
        · subst y
          simp [Ne.symm hv, (hV V).mpr rfl]
        · have hn := mt hy.mp hyV
          simp only [hyV, false_or]
          exact and_congr_left fun _ => by omega
      have hn : V ∉ rankDiff h D 1 := by simp [rankDiff, mem_rankSet, (hV V).mpr rfl]
      rw [he, card_insert_of_notMem hn, ite_eq_right (mt (hV D).mp hv)]

/-- For zero, one and two roots respectively the numerators over `2q²`
are `q²+1`, `(q-1)²` and `(q-2)²+1`. -/
def quadraticValue (q m : ℕ) : ℝ :=
  (((q : ℝ) - m) ^ 2 + (if m = 1 then 0 else 1)) / (2 * (q : ℝ) ^ 2)

theorem quadratic_value (h : F[X]) (hd : h.natDegree = 2) (h2 : (2 : F) ≠ 0) (D : F) :
    rankSum h D = quadraticValue (Fintype.card F) (fibre h D).card := by
  obtain ⟨hs, he⟩ := quadratic_ranks h hd h2 D
  let a := ((rankDiff h D 0).card : ℝ)
  let b := ((rankDiff h D 1).card : ℝ)
  have hsum : (Fintype.card F : ℝ) - (fibre h D).card = a + b := by
    unfold a b
    rw [sub_eq_iff_eq_add]
    exact_mod_cast hs.symm
  have hdiff : (if (fibre h D).card = 1 then (0 : ℝ) else 1) = (a - b) ^ 2 := by
    unfold a b
    rw [he, Nat.cast_add, add_sub_cancel_left]
    split <;> norm_num
  unfold rankSum quadraticValue
  rw [hd, sum_range_succ, sum_range_one, hsum, hdiff]
  unfold a b
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

end U08Z
