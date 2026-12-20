import Mathlib
import Targets.QModel

/-!
# Linearity of circuit runs

Every instruction acts linearly on amplitude vectors, hence so does the run of a circuit.
-/

namespace U03M2
open Targets
open scoped Classical

variable {n m l : ℕ}

theorem apply_sum {ι : Type*} [Fintype ι] (O : Bits m → Bits l) (i : Instr n m l)
    (ψs : ι → Bits n → ℂ) :
    i.apply O (fun b => ∑ k, ψs k b) = fun b => ∑ k, i.apply O (ψs k) b := by
  cases i with
  | x i => rfl
  | h i =>
    funext b
    simp only [Instr.apply, ← Finset.mul_sum, Finset.sum_add_distrib]
  | t i => funext b; simp only [Instr.apply, Finset.mul_sum]
  | cnot i j => rfl
  | ccx i j k => rfl
  | ry i θ =>
    funext b
    simp only [Instr.apply, Finset.sum_add_distrib, Finset.mul_sum]
    split_ifs <;> simp [Finset.sum_add_distrib, Finset.mul_sum]
  | cry c i θ =>
    funext b
    simp only [Instr.apply, Finset.sum_add_distrib, Finset.mul_sum]
    split_ifs <;> simp [Finset.sum_add_distrib, Finset.mul_sum]
  | query inp out => rfl

theorem apply_smul (O : Bits m → Bits l) (i : Instr n m l) (a : ℂ) (ψ : Bits n → ℂ) :
    i.apply O (a • ψ) = a • i.apply O ψ := by
  have := apply_sum O i (fun _ : Fin 1 => a • ψ)
  cases i with
  | x i => rfl
  | h i => funext b; simp only [Instr.apply, Pi.smul_apply, smul_eq_mul]; ring
  | t i => funext b; simp only [Instr.apply, Pi.smul_apply, smul_eq_mul]; ring
  | cnot i j => rfl
  | ccx i j k => rfl
  | ry i θ =>
    funext b; simp only [Instr.apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  | cry c i θ =>
    funext b; simp only [Instr.apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  | query inp out => rfl

/-- Running a circuit is additive over finite sums of amplitude vectors. -/
theorem run_sum {ι : Type*} [Fintype ι] (O : Bits m → Bits l) (C : Circ n m l)
    (ψs : ι → Bits n → ℂ) :
    run O C (fun b => ∑ k, ψs k b) = fun b => ∑ k, run O C (ψs k) b := by
  induction C generalizing ψs with
  | nil => rfl
  | cons i C ih =>
    show run O C (i.apply O _) = _
    rw [apply_sum, ih]; rfl

/-- Running a circuit commutes with scalar multiplication. -/
theorem run_smul (O : Bits m → Bits l) (C : Circ n m l) (a : ℂ) (ψ : Bits n → ℂ) :
    run O C (a • ψ) = a • run O C ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons i C ih =>
    show run O C (i.apply O _) = _
    rw [apply_smul, ih]; rfl

end U03M2
