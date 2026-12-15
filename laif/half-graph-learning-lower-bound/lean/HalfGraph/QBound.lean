import HalfGraph.Query

/-!
# The bound `‖Γ_q‖ ≤ π`
-/

namespace HalfGraph

open Finset Matrix

variable {n : ℕ}

theorem mfun_nonneg (i a b : Fin n) : 0 ≤ mfun i a b := by
  rw [mfun_eq]
  split_ifs
  · exact wt_nonneg _ _
  · exact le_rfl

/-- The set of permutations with value `a` in column `j`. -/
def fib (j a : Fin n) : Finset (Equiv.Perm (Fin n)) := univ.filter fun π => π j = a

/-- The block map is a bijection between the fibres. -/
theorem fiber_bij (j a b : Fin n) (y : Equiv.Perm (Fin n) → ℝ) :
    ∑ π ∈ fib j a, y (π * Equiv.swap j (π.symm b)) ^ 2 = ∑ π ∈ fib j b, y π ^ 2 := by
  refine Finset.sum_nbij' (fun π => π * Equiv.swap j (π.symm b))
    (fun π => π * Equiv.swap j (π.symm a)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro π _
    simp only [fib, mem_filter, mem_univ, true_and]
    exact swap_apply_col π j b
  · intro π _
    simp only [fib, mem_filter, mem_univ, true_and]
    exact swap_apply_col π j a
  · intro π hπ
    simp only [fib, mem_filter, mem_univ, true_and] at hπ
    have := swap_swap_back π j b
    rw [hπ] at this
    exact this
  · intro π hπ
    simp only [fib, mem_filter, mem_univ, true_and] at hπ
    have := swap_swap_back π j a
    rw [hπ] at this
    exact this

/-- Extension of a function on `Fin n` by zero to `ℕ`. -/
def extN (f : Fin n → ℝ) : ℕ → ℝ := fun a => if h : a < n then f ⟨a, h⟩ else 0

theorem extN_val (f : Fin n → ℝ) (a : Fin n) : extN f a = f a := by
  simp [extN, a.2]

theorem extN_nonneg {f : Fin n → ℝ} (hf : ∀ a, 0 ≤ f a) (a : ℕ) : 0 ≤ extN f a := by
  unfold extN; split_ifs
  · exact hf _
  · exact le_rfl

theorem block_fin (hH : HilbertIneq) (i : Fin n) (X Y : Fin n → ℝ) (hX : ∀ a, 0 ≤ X a)
    (hY : ∀ a, 0 ≤ Y a) :
    ∑ a, ∑ b, mfun i a b * X a * Y b ≤
      Real.pi * Real.sqrt (∑ a, X a ^ 2) * Real.sqrt (∑ b, Y b ^ 2) := by
  have h := block_sym hH i.2 (extN X) (extN Y) (extN_nonneg hX) (extN_nonneg hY)
  have e1 : ∑ a ∈ range n, ∑ b ∈ range n, (kern i a b + kern i b a) * extN X a * extN Y b =
      ∑ a, ∑ b, mfun i a b * X a * Y b := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range n,
      (kern i a b + kern i b a) * extN X a * extN Y b) n]
    refine sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun b => (kern i a b + kern i b a) * extN X a * extN Y b) n]
    refine sum_congr rfl fun b _ => ?_
    rw [extN_val, extN_val]
    rfl
  have e2 : ∑ a ∈ range n, extN X a ^ 2 = ∑ a, X a ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => extN X a ^ 2) n]
    exact sum_congr rfl fun a _ => by rw [extN_val]
  have e3 : ∑ a ∈ range n, extN Y a ^ 2 = ∑ a, Y a ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => extN Y a ^ 2) n]
    exact sum_congr rfl fun a _ => by rw [extN_val]
  rw [e1, e2, e3] at h
  exact h

/-- The quadratic form of `Γ_q` on nonnegative vectors is at most `π ‖x‖ ‖y‖`. -/
theorem quad_nonneg (hH : HilbertIneq) (i j : Fin n) (x y : Equiv.Perm (Fin n) → ℝ)
    (hx : ∀ π, 0 ≤ x π) (hy : ∀ π, 0 ≤ y π) :
    x ⬝ᵥ (advRestrict halfInput (gamma n) (i, j)) *ᵥ y ≤
      Real.pi * Real.sqrt (∑ π, x π ^ 2) * Real.sqrt (∑ π, y π ^ 2) := by
  set Xf : Fin n → ℝ := fun a => Real.sqrt (∑ π ∈ fib j a, x π ^ 2) with hXf
  set Yf : Fin n → ℝ := fun a => Real.sqrt (∑ π ∈ fib j a, y π ^ 2) with hYf
  have h1 : x ⬝ᵥ (advRestrict halfInput (gamma n) (i, j)) *ᵥ y =
      ∑ π, x π * ∑ b, mfun i (π j) b * y (π * Equiv.swap j (π.symm b)) := by
    simp only [dotProduct, Matrix.mulVec]
    refine sum_congr rfl fun π _ => ?_
    rw [row_id]
  have h2 : ∑ π, x π * ∑ b, mfun i (π j) b * y (π * Equiv.swap j (π.symm b)) =
      ∑ a, ∑ b, mfun i a b * ∑ π ∈ fib j a, x π * y (π * Equiv.swap j (π.symm b)) := by
    rw [← Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin n))) (fun π : Equiv.Perm (Fin n) => π j)]
    refine sum_congr rfl fun a _ => ?_
    have : ∀ π ∈ fib j a, x π * ∑ b, mfun i (π j) b * y (π * Equiv.swap j (π.symm b)) =
        ∑ b, mfun i a b * (x π * y (π * Equiv.swap j (π.symm b))) := by
      intro π hπ
      have hπ' : π j = a := by simpa [fib] using hπ
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [hπ']; ring
    rw [show (∑ π ∈ univ with π j = a, x π * ∑ b, mfun i (π j) b * y (π * Equiv.swap j (π.symm b))) =
      ∑ π ∈ fib j a, x π * ∑ b, mfun i (π j) b * y (π * Equiv.swap j (π.symm b)) from rfl]
    rw [sum_congr rfl this, Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  have h3 : ∀ a b, ∑ π ∈ fib j a, x π * y (π * Equiv.swap j (π.symm b)) ≤ Xf a * Yf b := by
    intro a b
    have := Real.sum_mul_le_sqrt_mul_sqrt (fib j a) x (fun π => y (π * Equiv.swap j (π.symm b)))
    rw [fiber_bij j a b y] at this
    exact this
  have h4 : ∑ a, ∑ b, mfun i a b * ∑ π ∈ fib j a, x π * y (π * Equiv.swap j (π.symm b)) ≤
      ∑ a, ∑ b, mfun i a b * Xf a * Yf b := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3 a b) (mfun_nonneg _ _ _)
  have h5 := block_fin hH i Xf Yf (fun a => Real.sqrt_nonneg _) (fun a => Real.sqrt_nonneg _)
  have hsq : ∀ z : Equiv.Perm (Fin n) → ℝ, ∑ a, (Real.sqrt (∑ π ∈ fib j a, z π ^ 2)) ^ 2 = ∑ π, z π ^ 2 := by
    intro z
    rw [← Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin n))) (fun π : Equiv.Perm (Fin n) => π j)]
    refine sum_congr rfl fun a _ => ?_
    exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have e1 : ∑ a, Xf a ^ 2 = ∑ π, x π ^ 2 := hsq x
  have e2 : ∑ a, Yf a ^ 2 = ∑ π, y π ^ 2 := hsq y
  rw [e1, e2] at h5
  rw [h1, h2]
  exact h4.trans h5

end HalfGraph
