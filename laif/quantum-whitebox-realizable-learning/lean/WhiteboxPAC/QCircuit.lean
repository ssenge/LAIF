import Mathlib

/-!
# Query circuits with a unitary oracle

A circuit acts on the basis `A × W` (oracle register `A`, workspace `W`). Its steps are fixed unitaries and calls
to the oracle or its inverse, each controlled by a predicate on the workspace basis (a plain call is controlled by
`fun _ => true`). The oracle is a unitary on `A × N` for a finite ancilla type `N` that the circuit does not know;
fixed steps act as the identity on `N`. The number of calls is the query cost. The output is read by measuring in
the computational basis and post-processing the outcome.
-/

namespace QCircuit

open Matrix
open scoped Kronecker

variable {A W N : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] [Fintype N] [DecidableEq N]

/-- A step: a fixed unitary, or a (controlled) call to the oracle or its inverse. -/
inductive Step (A W : Type) [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  | fixed (V : Matrix.unitaryGroup (A × W) ℂ)
  | call (inv : Bool) (ctrl : W → Bool)

/-- `M` on the first factor where `ctrl` holds, the identity elsewhere. -/
def lift {B : Type} [DecidableEq B] (M : Matrix B B ℂ) (ctrl : W → Bool) : Matrix (B × W) (B × W) ℂ :=
  fun i j => if i.2 = j.2 then (if ctrl i.2 then M i.1 j.1 else (1 : Matrix B B ℂ) i.1 j.1) else 0

/-- A fixed matrix on `A × W`, as the identity on the ancilla `N`. -/
def ext (N : Type) [DecidableEq N] (V : Matrix (A × W) (A × W) ℂ) : Matrix ((A × N) × W) ((A × N) × W) ℂ :=
  fun i j => if i.1.2 = j.1.2 then V (i.1.1, i.2) (j.1.1, j.2) else 0

/-- Matrix of a step for the oracle `U`. -/
def stepMat (U : Matrix (A × N) (A × N) ℂ) : Step A W → Matrix ((A × N) × W) ((A × N) × W) ℂ
  | .fixed V => ext N V.1
  | .call false ctrl => lift U ctrl
  | .call true ctrl => lift Uᴴ ctrl

/-- Final state of a list of steps (first step applied first). -/
def evolve (U : Matrix (A × N) (A × N) ℂ) : List (Step A W) → (((A × N) × W) → ℂ) → (((A × N) × W) → ℂ)
  | [], ψ => ψ
  | s :: l, ψ => evolve U l (stepMat U s *ᵥ ψ)

/-- Number of oracle calls. -/
def calls : List (Step A W) → ℕ
  | [] => 0
  | .fixed _ :: l => calls l
  | .call _ _ :: l => calls l + 1

open Classical in
/-- Probability that the measured outcome lies in `E`. -/
noncomputable def prob {ι : Type} [Fintype ι] (ψ : ι → ℂ) (E : Set ι) : ℝ :=
  ∑ i, if i ∈ E then ‖ψ i‖ ^ 2 else 0

/-- An oracle for the state `ψ` with ancilla start `n0`: a unitary whose column at `(a0, n0)` is `ψ ⊗ |n0⟩`. -/
def Admissible (a0 : A) (ψ : A → ℂ) (n0 : N) (U : Matrix (A × N) (A × N) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (A × N) ℂ ∧ ∀ a n, U (a, n) (a0, n0) = if n = n0 then ψ a else 0

/-- A learner: its steps, the start basis element of the workspace and the output map. -/
structure Learner (A W H : Type) [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] where
  steps : List (Step A W)
  w0 : W
  out : A × W → H

/-- Probability that the output satisfies `good`, with oracle `U` on ancilla `N` started at `(a0, n0)`. -/
noncomputable def succ {H : Type} (L : Learner A W H) (a0 : A) (n0 : N) (U : Matrix (A × N) (A × N) ℂ)
    (good : H → Prop) : ℝ :=
  prob (evolve U L.steps (Pi.single ((a0, n0), L.w0) 1)) {i | good (L.out (i.1.1, i.2))}

/-! ## Basic facts -/

theorem lift_mul {B : Type} [Fintype B] [DecidableEq B] (M M' : Matrix B B ℂ) (ctrl : W → Bool) :
    lift (M * M') ctrl = lift M ctrl * lift M' ctrl := by
  ext ⟨a, w⟩ ⟨a', w'⟩
  simp only [lift, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single w (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
  by_cases hw : w = w'
  · subst hw; by_cases hc : ctrl w <;> simp [hc, Matrix.one_apply]
  · simp [hw]

theorem lift_conjTranspose {B : Type} [DecidableEq B] (M : Matrix B B ℂ) (ctrl : W → Bool) :
    (lift M ctrl)ᴴ = lift Mᴴ ctrl := by
  ext ⟨a, w⟩ ⟨a', w'⟩
  simp only [lift, conjTranspose_apply]
  by_cases hw : w' = w
  · subst hw; by_cases hc : ctrl w' <;> simp [hc, Matrix.one_apply, eq_comm]
  · simp [hw, Ne.symm hw]

theorem lift_one {B : Type} [DecidableEq B] (ctrl : W → Bool) : lift (1 : Matrix B B ℂ) ctrl = 1 := by
  ext ⟨a, w⟩ ⟨a', w'⟩
  by_cases hw : w = w' <;> by_cases ha : a = a' <;> simp [lift, Matrix.one_apply, hw, ha]

theorem lift_mem_unitary {B : Type} [Fintype B] [DecidableEq B] {M : Matrix B B ℂ}
    (hM : M ∈ Matrix.unitaryGroup B ℂ) (ctrl : W → Bool) : lift M ctrl ∈ Matrix.unitaryGroup (B × W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [star_eq_conjTranspose, lift_conjTranspose, ← lift_mul, ← star_eq_conjTranspose, hM, lift_one]

theorem submatrix_mem_unitary {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) (e : κ ≃ ι) :
    M.submatrix e e ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose, hM,
    submatrix_one_equiv]

theorem ext_mem_unitary {V : Matrix (A × W) (A × W) ℂ} (hV : V ∈ Matrix.unitaryGroup (A × W) ℂ) :
    ext N V ∈ Matrix.unitaryGroup ((A × N) × W) ℂ := by
  have h : ext N V = (V ⊗ₖ (1 : Matrix N N ℂ)).submatrix
      (fun i => ((i.1.1, i.2), i.1.2)) (fun i => ((i.1.1, i.2), i.1.2)) := by
    ext ⟨⟨a, n⟩, w⟩ ⟨⟨a', n'⟩, w'⟩
    by_cases hn : n = n' <;> simp [ext, Matrix.one_apply, hn]
  let e : ((A × N) × W) ≃ ((A × W) × N) :=
    { toFun := fun i => ((i.1.1, i.2), i.1.2), invFun := fun j => ((j.1.1, j.2), j.1.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h' : ext N V = (V ⊗ₖ (1 : Matrix N N ℂ)).submatrix e e := h
  rw [h']
  exact submatrix_mem_unitary (Matrix.kronecker_mem_unitary hV (one_mem _)) e

theorem stepMat_mem_unitary {U : Matrix (A × N) (A × N) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × N) ℂ)
    (s : Step A W) : stepMat U s ∈ Matrix.unitaryGroup ((A × N) × W) ℂ := by
  rcases s with V | ⟨_ | _, c⟩
  · exact ext_mem_unitary V.2
  · exact lift_mem_unitary hU c
  · exact lift_mem_unitary (by
      have := Unitary.star_mem hU
      simpa [star_eq_conjTranspose] using this) c

theorem calls_append (l l' : List (Step A W)) : calls (l ++ l') = calls l + calls l' := by
  induction l with
  | nil => simp [calls]
  | cons s l ih => rcases s with V | ⟨_ | _, c⟩ <;> simp [calls, ih] <;> omega

theorem evolve_append (U : Matrix (A × N) (A × N) ℂ) (l l' : List (Step A W)) (ψ : ((A × N) × W) → ℂ) :
    evolve U (l ++ l') ψ = evolve U l' (evolve U l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih => exact ih _

/-- A unitary preserves the squared norm. -/
theorem norm_sq_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ i, ‖(M *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have key : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hM, Matrix.vecMul_one]
  have hre : ∀ u : ι → ℂ, ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := by
    intro u
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.mul_conj', mul_comm]; rfl
  exact_mod_cast (hre _).trans (key.trans (hre v).symm)

theorem evolve_norm {U : Matrix (A × N) (A × N) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × N) ℂ)
    (l : List (Step A W)) (ψ : ((A × N) × W) → ℂ) :
    ∑ i, ‖evolve U l ψ i‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih => rw [evolve, ih, norm_sq_mulVec (stepMat_mem_unitary hU s)]

theorem prob_le_total {ι : Type} [Fintype ι] (ψ : ι → ℂ) (E : Set ι) : prob ψ E ≤ ∑ i, ‖ψ i‖ ^ 2 := by
  unfold prob
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> first | exact le_rfl | positivity

theorem prob_mono {ι : Type} [Fintype ι] (ψ : ι → ℂ) {E F : Set ι} (h : E ⊆ F) : prob ψ E ≤ prob ψ F := by
  unfold prob
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hE : i ∈ E
  · simp [hE, h hE]
  · by_cases hF : i ∈ F <;> simp [hE, hF]

theorem prob_add_le {ι : Type} [Fintype ι] (ψ : ι → ℂ) {E F : Set ι} (h : Disjoint E F) :
    prob ψ E + prob ψ F ≤ ∑ i, ‖ψ i‖ ^ 2 := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hE : i ∈ E
  · have hF : i ∉ F := fun hF => Set.disjoint_left.1 h hE hF
    simp [hE, hF]
  · by_cases hF : i ∈ F <;> simp [hE, hF]

/-- Probabilities transported along a bijection of outcomes. -/
theorem prob_comp_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (ψ : ι → ℂ) (e : κ ≃ ι) (E : Set ι) :
    prob (ψ ∘ e) (e ⁻¹' E) = prob ψ E := by
  unfold prob
  refine Fintype.sum_equiv e _ _ fun k => ?_
  by_cases h : e k ∈ E
  · rw [if_pos (show k ∈ ⇑e ⁻¹' E from h), if_pos h]; rfl
  · rw [if_neg (show k ∉ ⇑e ⁻¹' E from h), if_neg h]

end QCircuit
