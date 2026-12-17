import Units.T15_Circuit_hadamard

/-!
# Binary oracle circuits

A layer of controlled bit flips adds the input vector to the output.
For a zero initial state, the two Hadamard layers give a signed sum
over each fibre of the oracle.
-/

open SimonHCTR.Simon Targets Targets.Circuit

namespace U07Y

variable {D m : ℕ}

/-- The second circuit acts on the state produced by the first. -/
theorem run_append (a b : Circ D m) (ψ : St D m) :
    run (a ++ b) ψ = run b (run a ψ) := by
  simp only [run, List.foldl_append]

/-- The selected control bits contribute their individual coordinate vectors. -/
theorem run_controls (l : List (Fin D)) (ψ : St D D) (x z : Vec D) :
    run (l.map fun i => Gate.cnot i i) ψ (x, z) =
      ψ (x, z + (l.map fun i => (Pi.single i (x i) : Vec D)).sum) := by
  induction l generalizing ψ with
  | nil => simp [run]
  | cons i l ih =>
    change run (l.map fun j => Gate.cnot j j) (cnotOp i i ψ) (x, z) = _
    rw [ih]
    simp only [cnotOp, List.map_cons, List.sum_cons]
    rw [add_assoc, add_comm _ (Pi.single i (x i) : Vec D)]

/-- One control at every position implements addition of the whole input. -/
theorem run_cnotLayer (ψ : St D D) (x z : Vec D) :
    run (cnotLayer D) ψ (x, z) = ψ (x, z + x) := by
  unfold cnotLayer
  rw [run_controls, ← List.sum_toFinset _ (List.nodup_finRange D), List.toFinset_finRange]
  have h : (∑ i : Fin D, (Pi.single i (x i) : Vec D)) = x := by
    funext j
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single j x
  rw [h]

/-- Both Hadamard layers act on the input. The output receives the oracle value
and then the input by controlled bit flips. -/
def xorCircuit (f : Vec D → Vec D) : Circ D D :=
  hadLayer D D ++ [Gate.oracle f] ++ cnotLayer D ++ hadLayer D D

/-- The effective oracle after the controlled gates has value `f x + x`. -/
theorem run_xorCircuit (f : Vec D → Vec D) (ψ : St D D) :
    run (xorCircuit f) ψ = run (simonCircuit (fun x => f x + x)) ψ := by
  simp only [xorCircuit, simonCircuit, run_append]
  apply congrArg (run (hadLayer D D))
  funext p
  obtain ⟨x, z⟩ := p
  rw [run_cnotLayer]
  change run (hadLayer D D) ψ (x, z + x + f x) =
    run (hadLayer D D) ψ (x, z + (f x + x))
  rw [add_assoc, add_comm x (f x)]

/-- The first Hadamard layer leaves the output at zero. -/
theorem had_zero (x : Vec D) (z : Vec m) :
    run (hadLayer D m) ket0 (x, z) =
      if z = 0 then (((Real.sqrt 2 : ℝ) : ℂ) ^ D)⁻¹ else 0 := by
  rw [run_hadLayer, Fintype.sum_eq_single (0 : Vec D)]
  · by_cases hz : z = 0 <;> simp [ket0, chi, hz]
  · intro a ha
    simp [ket0, ha]

/-- Each final amplitude is a normalized signed sum over one fibre. -/
theorem simon_amplitude (f : Vec D → Vec m) (y : Vec D) (z : Vec m) :
    run (simonCircuit f) ket0 (y, z) =
      ((((2 : ℝ) ^ D)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x => f x = z), chi x y : ℝ) : ℂ) := by
  let c : ℂ := (((Real.sqrt 2 : ℝ) : ℂ) ^ D)⁻¹
  have hc : c * c = (((2 : ℝ) ^ D)⁻¹ : ℝ) := by
    unfold c
    rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_pow]
  have hq (x : Vec D) :
      run [Gate.oracle f] (run (hadLayer D m) ket0) (x, z) =
        if f x = z then c else 0 := by
    change run (hadLayer D m) ket0 (x, z + f x) = _
    have hz : z + f x = 0 ↔ f x = z := by
      rw [eq_comm (a := f x) (b := z)]
      simp only [funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]
    simp only [had_zero, hz, c]
  rw [simonCircuit, run_append, run_append, run_hadLayer]
  simp only [hq, mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, ← hc]
  change c * (_ * c) = c * c * _
  ring

/-- The input marginal of the gate circuit equals the sum of squared fibre amplitudes. -/
theorem gateProb_simon (f : Vec D → Vec m) (y : Vec D) :
    gateProb ket0 (simonCircuit f) y = simonProb f y := by
  simp only [gateProb, simon_amplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs, simonProb]

/-- A state pulled back along the output map, with a common amplitude factor. -/
noncomputable def liftOutput (π : Vec D →+ Vec m) (c : ℂ) (ψ : St D m) : St D D :=
  fun p => c * ψ (p.1, π p.2)

/-- The input transform commutes with the pullback on the output. -/
theorem had_lift (π : Vec D →+ Vec m) (c : ℂ) (ψ : St D m) :
    run (hadLayer D D) (liftOutput π c ψ) = liftOutput π c (run (hadLayer D m) ψ) := by
  funext p
  obtain ⟨y, z⟩ := p
  simp only [liftOutput, run_hadLayer]
  rw [mul_left_comm c, Finset.mul_sum _ _ c]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- An additive output map takes translations to translations. -/
theorem simon_lift (f : Vec D → Vec D) (π : Vec D →+ Vec m) (c : ℂ) (ψ : St D m) :
    run (simonCircuit f) (liftOutput π c ψ) =
      liftOutput π c (run (simonCircuit (fun x => π (f x))) ψ) := by
  have hor (φ : St D m) :
      run [Gate.oracle f] (liftOutput π c φ) =
        liftOutput π c (run [Gate.oracle (fun x => π (f x))] φ) := by
    funext p
    simp [run, Gate.apply, oracleOp, liftOutput, map_add]
  simp only [simonCircuit, run_append, had_lift, hor]

end U07Y
