import Mathlib
import NtruParseval
namespace NtruThreshold
open Real

/-- angle `(2j+1) k π / (2m)` of the embedding `j` at the coefficient `k`. -/
noncomputable def ang (m : ℕ) (j k : ℕ) : ℝ := (2 * (j : ℝ) + 1) * k * π / ((m + m : ℕ) : ℝ)

/-- The real transform: row `(j, 0)` is `cos`, row `(j, 1)` is `sin`. -/
noncomputable def Tcoef (m : ℕ) (r : Fin m × Fin 2) (k : Fin (m + m)) : ℝ :=
  if r.2 = 0 then Real.cos (ang m r.1 k) else Real.sin (ang m r.1 k)

lemma TtT (m : ℕ) (hm : 0 < m) (k l : Fin (m + m)) :
    ∑ r : Fin m × Fin 2, Tcoef m r k * Tcoef m r l = if (k : ℕ) = l then (m : ℝ) else 0 := by
  have h1 : ∀ j : Fin m, ∑ e : Fin 2, Tcoef m (j, e) k * Tcoef m (j, e) l
      = Real.cos ((2 * (j : ℝ) + 1) * (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * Real.pi / (2 * m : ℕ)) := by
    intro j
    rw [Fin.sum_univ_two]
    simp only [Tcoef, ang]
    simp
    rw [show ((m:ℝ) + m) = 2 * m by ring, mul_sub, sub_mul, sub_div, Real.cos_sub]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  rw [← sum_cos_odd m hm k l (by have := k.2; omega) (by have := l.2; omega)]
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.cos ((2 * (j : ℝ) + 1) * (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * Real.pi / (2 * m : ℕ))) m)

lemma TTt (m : ℕ) (hm : 0 < m) (r r' : Fin m × Fin 2) :
    ∑ k : Fin (m + m), Tcoef m r k * Tcoef m r' k = if r = r' then (m : ℝ) else 0 := by
  classical
  set T : Matrix (Fin m × Fin 2) (Fin (m + m)) ℝ := Matrix.of (Tcoef m) with hT
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : ((1 / (m:ℝ)) • T.transpose) * T = 1 := by
    ext k l
    rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.transpose_apply, hT, Matrix.of_apply, smul_eq_mul]
    have e : ∑ x : Fin m × Fin 2, 1 / (m:ℝ) * Tcoef m x k * Tcoef m x l
        = 1 / (m:ℝ) * ∑ x : Fin m × Fin 2, Tcoef m x k * Tcoef m x l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, TtT m hm k l]
    by_cases h : k = l
    · subst h; simp [hmR]
    · have : (k : ℕ) ≠ l := fun h' => h (Fin.ext h')
      simp [this, Matrix.one_apply_ne h]
  have h2 : T * ((1 / (m:ℝ)) • T.transpose) = 1 := by
    have hc : Fintype.card (Fin (m + m)) = Fintype.card (Fin m × Fin 2) := by
      simp [Fintype.card_prod]; ring
    exact (Matrix.mul_eq_one_comm_of_card_eq (m := Fin (m + m)) (n := Fin m × Fin 2) (R := ℝ) hc).mp h1
  have h3 := congrFun (congrFun h2 r) r'
  rw [Matrix.mul_apply] at h3
  simp only [Matrix.smul_apply, Matrix.transpose_apply, hT, Matrix.of_apply, smul_eq_mul] at h3
  have h4 : ∑ k, Tcoef m r k * (1 / (m:ℝ) * Tcoef m r' k) = (1 / (m:ℝ)) * ∑ k, Tcoef m r k * Tcoef m r' k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [h4] at h3
  by_cases h : r = r'
  · subst h
    rw [Matrix.one_apply_eq] at h3
    simp only [ite_true]
    field_simp at h3
    simpa [pow_two] using h3
  · rw [Matrix.one_apply_ne h] at h3
    simp only [h, if_false]
    have : (1 / (m:ℝ)) * ∑ k, Tcoef m r k * Tcoef m r' k = 0 := h3
    rcases mul_eq_zero.mp this with h5 | h5
    · exfalso; exact (by positivity : (1 / (m:ℝ)) ≠ 0) h5
    · exact h5

/-- Coefficient matrix of the four real coordinates `(Re σ_j f, Im σ_j f, Re σ_j g, Im σ_j g)`
on the coefficient family `(f_k)_k ⊕ (g_k)_k`. -/
noncomputable def Mcoef (m : ℕ) (r : Fin m × Fin 4) : Fin (m + m) ⊕ Fin (m + m) → ℝ
  | Sum.inl k => if r.2 = 0 then Tcoef m (r.1, 0) k else if r.2 = 1 then Tcoef m (r.1, 1) k else 0
  | Sum.inr k => if r.2 = 2 then Tcoef m (r.1, 0) k else if r.2 = 3 then Tcoef m (r.1, 1) k else 0

lemma Morth (m : ℕ) (hm : 0 < m) (r r' : Fin m × Fin 4) :
    ∑ a, Mcoef m r a * Mcoef m r' a = if r = r' then (m : ℝ) else 0 := by
  obtain ⟨j, i⟩ := r
  obtain ⟨j', i'⟩ := r'
  rw [Fintype.sum_sum_type]
  have key : ∀ (e e' : Fin 2), ∑ k : Fin (m + m), Tcoef m (j, e) k * Tcoef m (j', e') k
      = if j = j' ∧ e = e' then (m : ℝ) else 0 := by
    intro e e'
    rw [TTt m hm (j, e) (j', e')]
    simp [Prod.ext_iff]
  simp only [Mcoef]
  fin_cases i <;> fin_cases i' <;> simp [key, Prod.ext_iff]

end NtruThreshold
