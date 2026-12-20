import U05M1_Harm

/-!
Second-moment bound for a weighted sum of counting statistics.
-/

namespace U05M1
open Finset

/-- Fixed `n` and `q`: variance bound for `Y = ∑ log d * N d`. -/
theorem variance_bound (n q : ℕ) (hq0 : 0 < q)
    (N : ℕ → (Fin n → Fin q) → ℕ) (mu : ℕ → ℝ)
    (hmu : ∀ d, 1 ≤ d → d ≤ n → 0 ≤ mu d ∧ mu d ≤ 1 / (d : ℝ))
    (h1 : ∀ d, 1 ≤ d → d ≤ n → ∑ x : Fin n → Fin q, (N d x : ℝ) = mu d * (q : ℝ) ^ n)
    (h2 : ∀ d d', 1 ≤ d → d ≤ n → 1 ≤ d' → d' ≤ n → d ≠ d' →
        ∑ x : Fin n → Fin q, (N d x : ℝ) * N d' x ≤ mu d * mu d' * (q : ℝ) ^ n)
    (h3 : ∀ d, 1 ≤ d → d ≤ n →
        ∑ x : Fin n → Fin q, (N d x : ℝ) * N d x ≤ (mu d ^ 2 + mu d) * (q : ℝ) ^ n) :
    (∑ d ∈ Finset.Icc 1 n, Real.log d * mu d) ≤ ∑ d ∈ Finset.Icc 1 n, Real.log d / d ∧
    ∑ x : Fin n → Fin q,
      ((∑ d ∈ Finset.Icc 1 n, Real.log d * (N d x : ℝ)) -
        ∑ d ∈ Finset.Icc 1 n, Real.log d * mu d) ^ 2 ≤
      (∑ d ∈ Finset.Icc 1 n, Real.log d ^ 2 / d) * (q : ℝ) ^ n := by
  set Q : ℝ := (q : ℝ) ^ n with hQ
  have hQ0 : 0 < Q := by positivity
  set m : ℝ := ∑ d ∈ Finset.Icc 1 n, Real.log d * mu d with hm
  set Y : (Fin n → Fin q) → ℝ := fun x => ∑ d ∈ Finset.Icc 1 n, Real.log d * (N d x : ℝ) with hY
  have hw : ∀ d : ℕ, 0 ≤ Real.log d := fun d => Real.log_natCast_nonneg d
  have hmem : ∀ d ∈ Finset.Icc 1 n, 1 ≤ d ∧ d ≤ n := fun d hd => Finset.mem_Icc.mp hd
  -- first part
  have hA : m ≤ ∑ d ∈ Finset.Icc 1 n, Real.log d / d := by
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨a, b⟩ := hmem d hd
    have := (hmu d a b).2
    calc Real.log d * mu d ≤ Real.log d * (1 / d) := mul_le_mul_of_nonneg_left this (hw d)
      _ = _ := by ring
  have hB : ∑ d ∈ Finset.Icc 1 n, Real.log d ^ 2 * mu d ≤
      ∑ d ∈ Finset.Icc 1 n, Real.log d ^ 2 / d := by
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨a, b⟩ := hmem d hd
    have := (hmu d a b).2
    calc Real.log d ^ 2 * mu d ≤ Real.log d ^ 2 * (1 / d) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring
  refine ⟨hA, ?_⟩
  -- first moment
  have hY1 : ∑ x, Y x = m * Q := by
    simp only [hY]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [hm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨a, b⟩ := hmem d hd
    rw [h1 d a b]; ring
  -- second moment
  have hY2 : ∑ x, Y x ^ 2 ≤ (m ^ 2 + ∑ d ∈ Finset.Icc 1 n, Real.log d ^ 2 * mu d) * Q := by
    have e1 : ∀ x, Y x ^ 2 = ∑ d ∈ Finset.Icc 1 n, ∑ d' ∈ Finset.Icc 1 n,
        Real.log d * Real.log d' * ((N d x : ℝ) * N d' x) := by
      intro x
      simp only [hY, sq]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro d' _
      ring
    have e2 : ∑ x, Y x ^ 2 = ∑ d ∈ Finset.Icc 1 n, ∑ d' ∈ Finset.Icc 1 n,
        Real.log d * Real.log d' * ∑ x : Fin n → Fin q, ((N d x : ℝ) * N d' x) := by
      simp only [e1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d' _
      rw [Finset.mul_sum]
    have hterm : ∀ d ∈ Finset.Icc 1 n, ∀ d' ∈ Finset.Icc 1 n,
        Real.log d * Real.log d' * ∑ x : Fin n → Fin q, ((N d x : ℝ) * N d' x) ≤
        Real.log d * Real.log d' * mu d * mu d' * Q +
          (if d = d' then Real.log d ^ 2 * mu d * Q else 0) := by
      intro d hd d' hd'
      obtain ⟨a, b⟩ := hmem d hd
      obtain ⟨a', b'⟩ := hmem d' hd'
      have hww : 0 ≤ Real.log d * Real.log d' := mul_nonneg (hw d) (hw d')
      by_cases hdd : d = d'
      · subst hdd
        rw [if_pos rfl]
        have := mul_le_mul_of_nonneg_left (h3 d a b) hww
        nlinarith
      · rw [if_neg hdd]
        have := mul_le_mul_of_nonneg_left (h2 d d' a b a' b' hdd) hww
        nlinarith
    calc ∑ x, Y x ^ 2 ≤ ∑ d ∈ Finset.Icc 1 n, ∑ d' ∈ Finset.Icc 1 n,
          (Real.log d * Real.log d' * mu d * mu d' * Q +
          (if d = d' then Real.log d ^ 2 * mu d * Q else 0)) := by
          rw [e2]
          apply Finset.sum_le_sum; intro d hd
          apply Finset.sum_le_sum; intro d' hd'
          exact hterm d hd d' hd'
      _ = (m ^ 2 + ∑ d ∈ Finset.Icc 1 n, Real.log d ^ 2 * mu d) * Q := by
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun (d d' : ℕ) => if d = d' then Real.log d ^ 2 * mu d * Q else 0)]
          have e3 : ∑ d ∈ Finset.Icc 1 n, ∑ d' ∈ Finset.Icc 1 n,
              Real.log d * Real.log d' * mu d * mu d' * Q = m ^ 2 * Q := by
            rw [hm, sq, Finset.sum_mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro d _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro d' _
            ring
          have e4 : ∑ d' ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
              (if d = d' then Real.log d ^ 2 * mu d * Q else 0) =
              (∑ d ∈ Finset.Icc 1 n, Real.log d ^ 2 * mu d) * Q := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro d' hd'
            rw [Finset.sum_ite_eq' (Finset.Icc 1 n) d', if_pos hd']
          rw [e3, e4]; ring
  -- variance
  have hcard : ∑ _x : Fin n → Fin q, (1 : ℝ) = Q := by
    simp [hQ]
  have hvar : ∑ x, (Y x - m) ^ 2 = ∑ x, Y x ^ 2 - m ^ 2 * Q := by
    have : ∀ x, (Y x - m) ^ 2 = Y x ^ 2 - 2 * m * Y x + m ^ 2 * 1 := by intro x; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard, hY1]
    ring
  show ∑ x, (Y x - m) ^ 2 ≤ _
  rw [hvar]
  have := mul_le_mul_of_nonneg_right hB hQ0.le
  nlinarith

end U05M1
