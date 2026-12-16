import Mathlib
namespace NtruThreshold
open Real

/-- Telescoping: `2 sin x * ∑_{j<M} cos((2j+1)x) = sin(2Mx)`. -/
lemma two_sin_mul_sum_cos (x : ℝ) (M : ℕ) :
    2 * Real.sin x * ∑ j ∈ Finset.range M, Real.cos ((2 * (j : ℝ) + 1) * x) = Real.sin (2 * M * x) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 2 * (M:ℝ) * x = (2 * M + 1) * x - x := by ring
    have h2 : 2 * ((M + 1 : ℕ) : ℝ) * x = (2 * M + 1) * x + x := by push_cast; ring
    rw [h2, h1, Real.sin_sub, Real.sin_add]
    ring

/-- For `n = 2m` and integers `k, l` in `[0,n)`: `∑_{j<m} cos((2j+1)(k-l)π/n) = m` if `k = l`, else `0`. -/
lemma sum_cos_odd (m : ℕ) (hm : 0 < m) (k l : ℕ) (hk : k < 2 * m) (hl : l < 2 * m) :
    ∑ j ∈ Finset.range m, Real.cos ((2 * (j : ℝ) + 1) * ((k : ℝ) - l) * Real.pi / (2 * m : ℕ))
      = if k = l then (m : ℝ) else 0 := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hn : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  split_ifs with h
  · subst h; simp
  · set x : ℝ := ((k : ℝ) - l) * Real.pi / (2 * m : ℕ) with hx
    have hsum : ∑ j ∈ Finset.range m, Real.cos ((2 * (j : ℝ) + 1) * ((k : ℝ) - l) * Real.pi / (2 * m : ℕ))
        = ∑ j ∈ Finset.range m, Real.cos ((2 * (j : ℝ) + 1) * x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx]; congr 1; ring
    rw [hsum]
    have hsin : Real.sin x ≠ 0 := by
      have hkl : (k : ℝ) - l ≠ 0 := by
        intro h'; apply h; exact_mod_cast sub_eq_zero.mp h'
      have hkR : (k:ℝ) < 2 * m := by exact_mod_cast hk
      have hlR : (l:ℝ) < 2 * m := by exact_mod_cast hl
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
      rw [hx, hn]
      intro hs
      rw [Real.sin_eq_zero_iff] at hs
      obtain ⟨z, hz⟩ := hs
      have h2m : (0:ℝ) < 2 * m := by positivity
      have hz' : ((k : ℝ) - l) = z * (2 * m) := by
        field_simp at hz
        have hpi := Real.pi_pos
        nlinarith [hz, hpi]
      have hlt1 : (z:ℝ) * (2*m) < 2 * m := by linarith
      have hlt2 : -(2*m:ℝ) < z * (2 * m) := by linarith
      have hz1 : (z:ℝ) < 1 := by
        by_contra hc; push Not at hc; nlinarith
      have hz2 : (-1:ℝ) < z := by
        by_contra hc; push Not at hc; nlinarith
      have : z = 0 := by
        have a : z < 1 := by exact_mod_cast hz1
        have b : -1 < z := by exact_mod_cast hz2
        omega
      subst this
      apply hkl; simpa using hz'
    have := two_sin_mul_sum_cos x m
    have hz : Real.sin (2 * (m:ℝ) * x) = 0 := by
      rw [hx, hn]
      have : 2 * (m:ℝ) * (((k : ℝ) - l) * Real.pi / (2 * m)) = ((k:ℤ) - l : ℤ) * Real.pi := by
        push_cast; field_simp
      rw [this]; exact Real.sin_int_mul_pi _
    rw [hz] at this
    have h2 : 2 * Real.sin x ≠ 0 := mul_ne_zero two_ne_zero hsin
    exact (mul_eq_zero.mp this).resolve_left h2

/-- (A) Parseval for the odd roots of unity, real form, for even `n`. -/
theorem embedding_parseval_even (n : ℕ) (hn : 2 ≤ n) (he : Even n) (f g : Fin n → ℝ) :
    ∑ j : Fin (n / 2), ((∑ k : Fin n, f k * Real.cos ((2 * (j : ℝ) + 1) * k * Real.pi / n)) *
        (∑ k : Fin n, g k * Real.cos ((2 * (j : ℝ) + 1) * k * Real.pi / n)) +
      (∑ k : Fin n, f k * Real.sin ((2 * (j : ℝ) + 1) * k * Real.pi / n)) *
        (∑ k : Fin n, g k * Real.sin ((2 * (j : ℝ) + 1) * k * Real.pi / n)))
      = (n / 2 : ℝ) * ∑ k : Fin n, f k * g k := by
  obtain ⟨m, rfl⟩ := he
  have hm : 0 < m := by omega
  have h2 : (m + m) / 2 = m := by omega
  have e : ∀ j : Fin ((m + m) / 2), ((∑ k : Fin (m+m), f k * Real.cos ((2 * (j : ℝ) + 1) * k * Real.pi / (m+m : ℕ))) *
        (∑ k : Fin (m+m), g k * Real.cos ((2 * (j : ℝ) + 1) * k * Real.pi / (m+m : ℕ))) +
      (∑ k : Fin (m+m), f k * Real.sin ((2 * (j : ℝ) + 1) * k * Real.pi / (m+m : ℕ))) *
        (∑ k : Fin (m+m), g k * Real.sin ((2 * (j : ℝ) + 1) * k * Real.pi / (m+m : ℕ))))
      = ∑ k : Fin (m+m), ∑ l : Fin (m+m), f k * g l *
          Real.cos ((2 * (j : ℝ) + 1) * ((k : ℝ) - l) * Real.pi / (2 * m : ℕ)) := by
    intro j
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : ((m + m : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by congr 1; ring
    rw [this, mul_sub, sub_mul, sub_div, Real.cos_sub]
    ring_nf
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_comm]
  have e2 : ∀ k : Fin (m+m), ∑ j : Fin ((m + m) / 2), ∑ l : Fin (m+m), f k * g l *
          Real.cos ((2 * (j : ℝ) + 1) * ((k : ℝ) - l) * Real.pi / (2 * m : ℕ))
        = ∑ l : Fin (m+m), f k * g l * (if (k:ℕ) = l then (m:ℝ) else 0) := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← sum_cos_odd m hm k l (by have := k.2; omega) (by have := l.2; omega)]
    have := Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.cos ((2 * (j : ℝ) + 1) * ((k : ℝ) - l) * Real.pi / (2 * m : ℕ))) ((m+m)/2)
    rw [this, h2]
  rw [Finset.sum_congr rfl (fun k _ => e2 k)]
  have e3 : ∀ k : Fin (m+m), ∑ l : Fin (m+m), f k * g l * (if (k:ℕ) = l then (m:ℝ) else 0)
      = f k * g k * m := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      have : (k:ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
      simp [this]
    · simp
  rw [Finset.sum_congr rfl (fun k _ => e3 k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

end NtruThreshold
