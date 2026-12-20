import Mathlib
import U07W1_Tail

open Finset SimonHCTR SimonHCTR.Simon Targets Targets.Circuit U07Y U07M2

namespace U07W1

theorem sum_vec1 {M : Type*} [AddCommMonoid M] (F : Vec 1 → M) : ∑ x, F x = F 0 + F 1 := by
  have : (Finset.univ : Finset (Vec 1)) = {0, 1} := by decide
  rw [this, Finset.sum_pair (by decide)]

/-- Non-vacuity: two runs of Simon's circuit for the constant oracle `1` on one bit. -/
theorem joint_runs_prob_content :
    jointProb (allRuns 2 (simonCircuit (fun _ : Vec 1 => (1 : Vec 1)))
      (tensor fun _ : Fin 2 => (ket0 : St 1 1))) (fun _ => 0) =
      gateProb ket0 (simonCircuit (fun _ : Vec 1 => (1 : Vec 1))) 0 *
        gateProb ket0 (simonCircuit (fun _ : Vec 1 => (1 : Vec 1))) 0 ∧
    gateProb ket0 (simonCircuit (fun _ : Vec 1 => (1 : Vec 1))) 0 = 1 := by
  have h2 : gateProb ket0 (simonCircuit (fun _ : Vec 1 => (1 : Vec 1))) 0 = 1 := by
    rw [gateProb_simon]
    unfold simonProb
    rw [sum_vec1]
    have h10 : (1 : Vec 1) ≠ 0 := by decide
    simp [chi, h10]
  refine ⟨?_, h2⟩
  rw [joint_runs_prob, h2]
  simp [Fin.prod_univ_two]


theorem upd0 (x : Vec 1) : Function.update x 0 0 = 0 := by revert x; decide
theorem upd1 (x : Vec 1) : Function.update x 0 1 = 1 := by revert x; decide

theorem run_one_bit (ψ : St 1 1) (x z : Vec 1) :
    run (simonCircuit (fun x : Vec 1 => x)) ψ (x, z) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ (0, z) + ψ (1, z)) +
        (if x 0 = 0 then 1 else -1) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ (0, z + 1) - ψ (1, z + 1)))) := by
  have hfr : List.finRange 1 = [0] := rfl
  simp only [run, simonCircuit, hadLayer, hfr, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.singleton_append, List.foldl_cons, List.foldl_nil,
    Gate.apply, hadOp, oracleOp, upd0, upd1]
  have h1 : ((1 : Vec 1) 0 = 0) = False := by simp
  simp [h1, sub_eq_add_neg]

/-- The pair law of two runs on one register without a reset: the first outcome is measured on the
input register and the second run acts on the collapsed state. -/
noncomputable def noResetPair {D m : ℕ} (c : Circ D m) (psi0 : St D m) (y0 y1 : Vec D) : ℝ :=
  ∑ z : Vec m, ‖run c (fun p => if p.1 = y0 then run c psi0 p else 0) (y1, z)‖ ^ 2

theorem no_reset_differs :
    ∃ (f : Vec 1 → Vec 1) (y0 y1 : Vec 1),
      noResetPair (simonCircuit f) (ket0 : St 1 1) y0 y1 ≠
        gateProb ket0 (simonCircuit f) y0 * gateProb ket0 (simonCircuit f) y1 := by
  refine ⟨fun x => x, 0, 0, ?_⟩
  unfold noResetPair gateProb
  rw [sum_vec1, sum_vec1]
  have h10 : (1 : Vec 1) ≠ 0 := by decide
  have h11 : (1 : Vec 1) + 1 = 0 := by decide
  have h01 : (0 : Vec 1) + 1 = 1 := by simp
  simp only [run_one_bit, ket0, Prod.mk.injEq, h10, h11, h01, zero_add, and_false, and_true,
    if_true, if_false, ite_true, ite_false, true_and, false_and]
  have hr : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have h00 : ((0 : Vec 1) 0 = 0) = True := by simp
  simp only [h00, if_true, hr]
  norm_num
  have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      ((2 * ((Real.sqrt 2)⁻¹) ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  intro h
  rw [abs_of_pos (by positivity : 0 < 2 * ((Real.sqrt 2)⁻¹) ^ 3)] at h
  have h8 : 0 < ((Real.sqrt 2)⁻¹) ^ 8 := by positivity
  nlinarith

end U07W1
