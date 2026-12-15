import HalfGraph.Gamma
import HalfGraph.Hilbert

/-!
# The half-graph class: inputs, queries, and the restricted adversary matrices
-/

namespace HalfGraph

open Finset Matrix

variable {n : ℕ}

/-- The hidden matrix `M[i, j] = 1` iff `i ≥ π j`, as a function of the query `(i, j)`. -/
def halfInput (π : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun q => decide (π q.2 ≤ q.1)

/-- The weight between the values `a`, `b` for a query at threshold `i`: nonzero when `i` separates them. -/
noncomputable def mfun (i a b : Fin n) : ℝ :=
  kern (i : ℕ) (a : ℕ) (b : ℕ) + kern (i : ℕ) (b : ℕ) (a : ℕ)

theorem half_double (G : Fin n → Fin n → ℝ) (j : Fin n) (hsym : ∀ a b, G a b = G b a)
    (hz : ∀ a b, a ≠ j → b ≠ j → G a b = 0) (hjj : G j j = 0) :
    (1 / 2) * ∑ a, ∑ b, G a b = ∑ k, G j k := by
  have h1 : ∀ a, a ≠ j → ∑ b, G a b = G j a := by
    intro a ha
    rw [Finset.sum_eq_single j (fun b _ hb => hz a b ha hb) (by simp), hsym]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h2 : ∑ a ∈ (Finset.univ : Finset (Fin n)).erase j, ∑ b, G a b =
      ∑ a ∈ (Finset.univ : Finset (Fin n)).erase j, G j a :=
    Finset.sum_congr rfl fun a ha => h1 a (Finset.ne_of_mem_erase ha)
  rw [h2, Finset.sum_erase_eq_sub (Finset.mem_univ j), hjj]
  ring

theorem mfun_eq (i a b : Fin n) :
    mfun i a b = if ((a : ℕ) ≤ i ∧ (i : ℕ) < b) ∨ ((b : ℕ) ≤ i ∧ (i : ℕ) < a) then wt a b else 0 := by
  unfold mfun kern wt
  by_cases h1 : (a : ℕ) ≤ i ∧ (i : ℕ) < b
  · have h2 : ¬ ((b : ℕ) ≤ i ∧ (i : ℕ) < a) := by omega
    have h3 : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast (by omega : (a : ℕ) < b)
    rw [if_pos h1, if_neg h2, if_pos (Or.inl h1), add_zero, abs_sub_comm, abs_of_pos (by linarith)]
  · by_cases h2 : (b : ℕ) ≤ i ∧ (i : ℕ) < a
    · have h3 : ((b : ℕ) : ℝ) < ((a : ℕ) : ℝ) := by exact_mod_cast (by omega : (b : ℕ) < a)
      rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), zero_add, abs_of_pos (by linarith)]
    · rw [if_neg h1, if_neg h2, if_neg (not_or.2 ⟨h1, h2⟩), add_zero]

theorem decide_ne_iff_sep (i a b : Fin n) :
    (decide (a ≤ i) ≠ decide (b ≤ i)) ↔
      (((a : ℕ) ≤ i ∧ (i : ℕ) < b) ∨ ((b : ℕ) ≤ i ∧ (i : ℕ) < a)) := by
  simp only [ne_eq, decide_eq_decide, Fin.le_def]
  omega

/-- The row of the restricted adversary matrix, as a sum over the new value of the column `j`. -/
theorem row_id (i j : Fin n) (π : Equiv.Perm (Fin n)) (y : Equiv.Perm (Fin n) → ℝ) :
    ∑ π', advRestrict halfInput (gamma n) (i, j) π π' * y π' =
      ∑ b, mfun i (π j) b * y (π * Equiv.swap j (π.symm b)) := by
  set G : Fin n → Fin n → ℝ := fun j1 j2 =>
    if halfInput π (i, j) ≠ halfInput (π * Equiv.swap j1 j2) (i, j)
    then wt (π j1) (π j2) * y (π * Equiv.swap j1 j2) else 0 with hG
  have step1 : ∑ π', advRestrict halfInput (gamma n) (i, j) π π' * y π' =
      (1 / 2) * ∑ j1, ∑ j2, G j1 j2 := by
    simp only [advRestrict, gamma, Matrix.of_apply]
    have key : ∀ π' : Equiv.Perm (Fin n),
        (if halfInput π (i, j) ≠ halfInput π' (i, j)
          then (1 / 2) * ∑ j1, ∑ j2, (if π' = π * Equiv.swap j1 j2 then wt (π j1) (π j2) else 0)
          else 0) * y π' =
        (1 / 2) * ∑ j1, ∑ j2, (if π' = π * Equiv.swap j1 j2 then G j1 j2 else 0) := by
      intro π'
      by_cases hD : halfInput π (i, j) ≠ halfInput π' (i, j)
      · rw [if_pos hD, mul_assoc]
        congr 1
        rw [Finset.sum_mul]
        refine sum_congr rfl fun j1 _ => ?_
        rw [Finset.sum_mul]
        refine sum_congr rfl fun j2 _ => ?_
        by_cases hc : π' = π * Equiv.swap j1 j2
        · subst hc
          simp [hG, hD]
        · simp [hc]
      · rw [if_neg hD, zero_mul]
        symm
        rw [mul_eq_zero]; right
        refine sum_eq_zero fun j1 _ => sum_eq_zero fun j2 _ => ?_
        by_cases hc : π' = π * Equiv.swap j1 j2
        · subst hc
          simp [hG]
          intro h; exact absurd h hD
        · simp [hc]
    simp_rw [key]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine sum_congr rfl fun j1 _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j2 _ => ?_
    simp
  have step2 : (1 / 2) * ∑ j1, ∑ j2, G j1 j2 = ∑ k, G j k := by
    refine half_double G j ?_ ?_ ?_
    · intro a b
      simp only [hG, Equiv.swap_comm a b, wt_comm]
    · intro a b ha hb
      simp only [hG]
      rw [if_neg]
      have : halfInput (π * Equiv.swap a b) (i, j) = halfInput π (i, j) := by
        simp [halfInput, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)]
      rw [this]; simp
    · simp [hG, wt_self]
  have step3 : ∑ k, G j k = ∑ b, mfun i (π j) b * y (π * Equiv.swap j (π.symm b)) := by
    rw [← Equiv.sum_comp π.symm (fun k => G j k)]
    refine sum_congr rfl fun b _ => ?_
    simp only [hG, mfun_eq]
    have e : halfInput (π * Equiv.swap j (π.symm b)) (i, j) = decide (b ≤ i) := by
      simp [halfInput, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have e2 : halfInput π (i, j) = decide (π j ≤ i) := rfl
    rw [e, e2]
    by_cases h : (decide (π j ≤ i) ≠ decide (b ≤ i))
    · rw [if_pos h, if_pos ((decide_ne_iff_sep i (π j) b).1 h)]
      simp
    · rw [if_neg h, if_neg (fun h' => h ((decide_ne_iff_sep i (π j) b).2 h'))]
      simp
  rw [step1, step2, step3]

end HalfGraph
