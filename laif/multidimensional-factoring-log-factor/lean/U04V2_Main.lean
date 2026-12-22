import Mathlib
import U04V2_Had
import U04W1_Main

/-!
# The oracle on a superposition with clean ancillas, and non-vacuity
-/

open Complex

namespace U04V2

/-- A reversible circuit that acts on basis configurations by `f x ↦ g x` lifts to the map
`basis (f x) ↦ basis (g x)` on every superposition. -/
theorem lift_superposition {ι : Type*} [Fintype ι] {W : ℕ} (R : U04W1.RCirc W)
    (f g : ι → (Fin W → Bool)) (h : ∀ x, R.run (f x) = g x) (α : ι → ℂ) :
    (liftR R).run (∑ x, α x • basis (f x)) = ∑ x, α x • basis (g x) := by
  rw [run_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [run_smul, liftR_basis, h]

/-- The oracle `|x>|y>|0> ↦ |x>|y xor C(x)>|0>` with clean ancillas, on basis states and on every
superposition over `x`, by a quantum circuit of at most `12 W` gates on `i + o + a` qubits,
`a ≤ W`, where `W` is the wire count of `C`. -/
theorem quantum_eval {i o : ℕ} (C : U04T1.Circ i o) :
    ∃ (a : ℕ) (R : U04W1.RCirc (i + o + a)), a ≤ C.wires ∧ (liftR R).size ≤ 12 * C.wires ∧
      (∀ (x : Fin i → Bool) (y : Fin o → Bool),
        (liftR R).run (basis (Fin.append (Fin.append x y) (fun _ : Fin a => false))) =
          basis (Fin.append (Fin.append x (fun j => xor (y j) (C.eval x j)))
            (fun _ : Fin a => false))) ∧
      ∀ (α : (Fin i → Bool) → ℂ) (y0 : Fin o → Bool),
        (liftR R).run (∑ x : Fin i → Bool,
            α x • basis (Fin.append (Fin.append x y0) (fun _ : Fin a => false))) =
          ∑ x : Fin i → Bool, α x • basis (Fin.append (Fin.append x
            (fun j => xor (y0 j) (C.eval x j))) (fun _ : Fin a => false)) := by
  obtain ⟨a, R, ha, hsz, hR⟩ := U04W1.bennett C
  refine ⟨a, R, ha, ?_, fun x y => ?_, fun α y0 => ?_⟩
  · rw [liftR_size]; exact hsz
  · rw [liftR_basis, hR]
  · exact lift_superposition R _ _ (fun x => hR x y0) α

/-! ### Non-vacuity -/

theorem norm2_basis {w : ℕ} (s : Fin w → Bool) : norm2 (basis s) = 1 := by
  unfold norm2 basis
  rw [Finset.sum_eq_single s]
  · simp
  · intro z _ hz; simp [hz]
  · simp

theorem fin_one_const (z : Fin 1 → Bool) : z = fun _ => z 0 := by
  funext j; rw [Subsingleton.elim j 0]

/-- One qubit: the Hadamard gate maps the zero configuration to amplitude `1/√2` on both
configurations, and the squared norm stays `1`. -/
theorem had_nonvac :
    (QGate.had (0 : Fin 1)).apply (basis (fun _ : Fin 1 => false)) =
        (fun _ => ((Real.sqrt 2 : ℂ))⁻¹) ∧
      norm2 ((QGate.had (0 : Fin 1)).apply (basis (fun _ : Fin 1 => false))) = 1 := by
  refine ⟨?_, by rw [norm2_apply, norm2_basis]⟩
  funext z
  rw [fin_one_const z]
  generalize z 0 = b
  have e : ∀ v : Bool, Function.update (fun _ : Fin 1 => b) 0 v = fun _ => v := by
    intro v; funext j; rw [Subsingleton.elim j 0]; simp
  cases b <;> simp [QGate.apply, basis, e, funext_iff, Fin.forall_fin_one, div_eq_mul_inv]

/-- The AND circuit lifted: the oracle acts on a two-qubit superposition as an explicit term,
with at most `12` gates on `2 + 1 + a` qubits, `a ≤ 1`. -/
theorem quantum_eval_and :
    ∃ (a : ℕ) (R : U04W1.RCirc (2 + 1 + a)), a ≤ 1 ∧ (liftR R).size ≤ 12 ∧
      ∀ (α : (Fin 2 → Bool) → ℂ) (y0 : Fin 1 → Bool),
        (liftR R).run (∑ x : Fin 2 → Bool,
            α x • basis (Fin.append (Fin.append x y0) (fun _ : Fin a => false))) =
          ∑ x : Fin 2 → Bool, α x • basis (Fin.append (Fin.append x
            (fun j => xor (y0 j) ((U04T1.Circ.gate2 (· && ·)).eval x j)))
              (fun _ : Fin a => false)) := by
  obtain ⟨a, R, ha, hsz, -, h⟩ := quantum_eval (U04T1.Circ.gate2 (· && ·))
  exact ⟨a, R, ha, hsz, h⟩

/-- The hand-built three-gate circuit for AND, lifted, acts as the oracle on every superposition
of the two inputs. -/
theorem quantum_andRev (α : (Fin 2 → Bool) → ℂ) (y0 : Fin 1 → Bool) :
    (liftR U04W1.andRev).size = 3 ∧
    (liftR U04W1.andRev).run (∑ x : Fin 2 → Bool,
        α x • basis (Fin.append (Fin.append x y0) (fun _ : Fin 1 => false))) =
      ∑ x : Fin 2 → Bool, α x • basis (Fin.append (Fin.append x
        (fun j => xor (y0 j) ((U04T1.Circ.gate2 (· && ·)).eval x j)))
          (fun _ : Fin 1 => false)) := by
  refine ⟨by rw [liftR_size]; exact U04W1.and_reversible.1, ?_⟩
  exact lift_superposition U04W1.andRev _ _ (fun x => U04W1.and_reversible.2 x y0) α

/-- Uniform superposition from the Hadamard layer, with `w` gates. -/
theorem hadAll_main (w : ℕ) :
    (hadAll w).size = w ∧
      ∀ z, (hadAll w).run (basis (fun _ : Fin w => false)) z = ((Real.sqrt 2 : ℂ))⁻¹ ^ w :=
  ⟨hadAll_size w, hadAll_run w⟩

/-- Non-vacuity of the layer: two qubits, amplitude `1/2` everywhere. -/
theorem hadAll_two (z : Fin 2 → Bool) :
    (hadAll 2).run (basis (fun _ : Fin 2 => false)) z = 1 / 2 := by
  rw [hadAll_run]
  have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have h0 : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  rw [inv_pow, h2]; norm_num

/-! ### Failing cases -/

/-- The Hadamard gate is not a permutation action. -/
theorem had_not_perm :
    ¬ ∃ g : U04W1.RGate 1, ∀ ψ : St 1, (QGate.had (0 : Fin 1)).apply ψ = (QGate.rev g).apply ψ := by
  rintro ⟨g, hg⟩
  have h := congrFun (hg (basis (fun _ : Fin 1 => false))) (fun _ => false)
  rw [congrFun had_nonvac.1 (fun _ => false)] at h
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs1 : Real.sqrt 2 ≠ 1 := by
    intro h1
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [h1] at this; norm_num at this
  simp only [QGate.apply, basis] at h
  split_ifs at h with hc
  · have : ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by simpa using h
    exact hs1 (by exact_mod_cast this)
  · have : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp [this] at h

/-- The controlled phase with `k = 1` has factor `-1` and changes the all-true basis state. -/
theorem cphase_changes (h : (0 : Fin 2) ≠ 1) :
    (QGate.cphase 0 1 h 1).apply (basis (fun _ : Fin 2 => true)) ≠ basis (fun _ => true) := by
  intro hh
  have := congrFun hh (fun _ => true)
  simp only [QGate.apply, basis] at this
  simp at this
  have e : (2 * (Real.pi : ℂ) * Complex.I / 2) = Real.pi * Complex.I := by ring
  rw [e, Complex.exp_pi_mul_I] at this
  norm_num at this

end U04V2
