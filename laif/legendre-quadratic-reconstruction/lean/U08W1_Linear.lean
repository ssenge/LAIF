import U08W1_Unitary

/-!
# Linearity of runs
-/

namespace U08W1
open scoped Classical

variable {n m l : ℕ}

lemma apply_add (O : Bits m → Bits l) (I : Instr n m l) (φ ψ : Bits n → ℂ) :
    I.apply O (φ + ψ) = I.apply O φ + I.apply O ψ := by
  cases I <;> funext b <;> simp only [Instr.apply, Pi.add_apply] <;> (try split_ifs) <;> ring

lemma apply_smul (O : Bits m → Bits l) (I : Instr n m l) (a : ℂ) (φ : Bits n → ℂ) :
    I.apply O (a • φ) = a • I.apply O φ := by
  cases I <;> funext b <;> simp only [Instr.apply, Pi.smul_apply, smul_eq_mul] <;> (try split_ifs) <;> ring

/-- One instruction as a linear map. -/
noncomputable def applyL (O : Bits m → Bits l) (I : Instr n m l) : (Bits n → ℂ) →ₗ[ℂ] (Bits n → ℂ) where
  toFun := I.apply O
  map_add' := apply_add O I
  map_smul' := apply_smul O I

lemma run_cons (O : Bits m → Bits l) (I : Instr n m l) (C : Circ n m l) (ψ : Bits n → ℂ) :
    run O (I :: C) ψ = run O C (I.apply O ψ) := rfl

/-- A run as a linear map. -/
noncomputable def runL (O : Bits m → Bits l) : (C : Circ n m l) → (Bits n → ℂ) →ₗ[ℂ] (Bits n → ℂ)
  | [] => LinearMap.id
  | I :: C => (runL O C).comp (applyL O I)

lemma runL_apply (O : Bits m → Bits l) (C : Circ n m l) (ψ : Bits n → ℂ) :
    runL O C ψ = run O C ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons I C ih => simp only [runL, LinearMap.comp_apply, ih, run_cons]; rfl

lemma run_sum (O : Bits m → Bits l) (C : Circ n m l) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (φ : ι → Bits n → ℂ) :
    run O C (∑ j ∈ s, a j • φ j) = ∑ j ∈ s, a j • run O C (φ j) := by
  rw [← runL_apply, map_sum]
  simp only [map_smul, runL_apply]

end U08W1
