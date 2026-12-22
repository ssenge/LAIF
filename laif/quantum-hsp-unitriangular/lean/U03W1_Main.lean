import Mathlib
import U03W1_Iter

/-!
# Main statements: inverse circuits, sign gate, reflection about zero, Grover iterate

The theorems of this file combine the lemmas on inverse circuits, the reflection about zero with clean
ancillas and the plane rotation of the iterate. Notation: `psi0 O A` is the state `A |0>`, `amp O A fl` the
squared norm of its part with flag one, `theta O A fl = arcsin (sqrt (amp O A fl))`.
-/

namespace U03W1
open Targets
open scoped Classical

variable {n m l : ℕ}

/-- Inverse circuits: the inverse circuit undoes a circuit of well-formed instructions. -/
theorem inv_run_invCirc (O : Bits m → Bits l) (C : Circ n m l) (hC : ∀ i ∈ C, i.WF) (ψ : Bits n → ℂ) :
    run O (invCirc C) (run O C ψ) = ψ := run_invCirc O C hC ψ

/-- The sign gate multiplies the amplitudes of the states with qubit `i` equal to one by `-1`. -/
theorem signGate_run (O : Bits m → Bits l) (i : Fin n) (ψ : Bits n → ℂ) :
    run O (signGate i) ψ = fun b => if b i then -ψ b else ψ b := by
  funext b; exact run_signGate O i ψ b

/-- Reflection about zero with `n` clean ancillas: length, correctness, well-formedness, no queries. -/
theorem zeroRefl_spec (hn : 1 ≤ n) (O : Bits m → Bits l) (ψ : Bits n → ℂ) :
    (zeroRefl n m l).length ≤ 4 * n + 20 ∧
    run O (zeroRefl n m l) (extZ n ψ) =
      extZ n (fun b => if b = (fun _ => false) then -ψ b else ψ b) ∧
    (∀ i ∈ zeroRefl n m l, i.WF) ∧ queries (zeroRefl n m l) = 0 :=
  ⟨length_zeroRefl n m l, run_zeroRefl hn O ψ, wf_zeroRefl n m l, queries_zeroRefl n m l⟩

/-- Closed forms of the state after `m'` iterates, started from `A |0>` extended by zero ancillas:
a rotation in the plane spanned by the normalised flagged part `g` and unflagged part `bd`, with the sign
`(-1)^m'`; for `a = 0` the state is `(-1)^m'` times `A |0>`, for `a = 1` it is `A |0>`. -/
theorem iter_pow (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (hA : ∀ i ∈ A, i.WF) (m' : ℕ) :
    (0 < amp O A fl → amp O A fl < 1 →
      run O (iterPow A fl m') (extZ n (psi0 O A)) =
        extZ n (((-1 : ℂ) ^ m') • (((Real.sin ((2 * m' + 1) * theta O A fl) : ℝ) : ℂ) • gvec O A fl +
          ((Real.cos ((2 * m' + 1) * theta O A fl) : ℝ) : ℂ) • bvec O A fl))) ∧
    (amp O A fl = 0 → run O (iterPow A fl m') (extZ n (psi0 O A)) = extZ n (((-1 : ℂ) ^ m') • psi0 O A)) ∧
    (amp O A fl = 1 → run O (iterPow A fl m') (extZ n (psi0 O A)) = extZ n (psi0 O A)) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact fl.elim0)
  refine ⟨fun h0 h1 => ?_, fun h => ?_, fun h => ?_⟩
  · rw [run_iterPow hn]; exact congrArg _ (psiM_generic O A fl hA h0 h1 m')
  · rw [run_iterPow hn]; exact congrArg _ (psiM_zero O A fl hA h m')
  · rw [run_iterPow hn]; exact congrArg _ (psiM_one O A fl hA h m')

/-- The state of the full algorithm: `A` followed by `m'` iterates, run from the zero state. -/
theorem run_full (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (m' : ℕ) :
    run O (liftC n A ++ iterPow A fl m') (basis (fun _ => false)) = extZ n (psiM O A fl m') := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact fl.elim0)
  rw [run_append_circ, ← ext_basis_zero n, run_liftC, run_iterPow hn]
  rfl

theorem flagMass_ext (fl : Fin n) (ψ : Bits n → ℂ) :
    flagMass (Fin.castAdd n fl) (extZ n ψ) = flagMass fl ψ := by
  have h := sum_ext n ψ (fun b => if b (Fin.castAdd n fl) then 1 else 0)
  unfold flagMass
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [joinZ_cast]

/-- After `m'` iterates the squared norm of the flagged part is `sin ((2 m' + 1) θ) ^ 2`, for every value
of the success amplitude `a`; here for the state of the circuit on `n + n` qubits. -/
theorem flagMass_iter (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (hA : ∀ i ∈ A, i.WF) (m' : ℕ) :
    ∑ b : Bits (n + n), (if b (Fin.castAdd n fl) then
        ‖run O (iterPow A fl m') (extZ n (psi0 O A)) b‖ ^ 2 else 0) =
      Real.sin ((2 * m' + 1) * theta O A fl) ^ 2 := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact fl.elim0)
  have hrun : run O (iterPow A fl m') (extZ n (psi0 O A)) = extZ n (psiM O A fl m') :=
    run_iterPow hn O A fl m' (psi0 O A)
  rw [hrun]
  have := flagMass_ext fl (psiM O A fl m')
  unfold flagMass at this
  rw [this]
  exact flagMass_psiM O A fl hA m'

/-- The same statement for the state on `n` qubits. -/
theorem flagMass_iter_n (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (hA : ∀ i ∈ A, i.WF) (m' : ℕ) :
    ∑ b : Bits n, (if b fl then ‖psiM O A fl m' b‖ ^ 2 else 0) =
      Real.sin ((2 * m' + 1) * theta O A fl) ^ 2 := flagMass_psiM O A fl hA m'

theorem Pp_span (fl : Fin n) (x y : ℂ) (ψ : Bits n → ℂ) :
    Pp fl (x • Pp fl ψ + y • Qp fl ψ) = x • Pp fl ψ := by
  funext b; by_cases h : b fl <;> simp [Pp, Qp, h]

/-- If the flagged part of `A |0>` is supported on the states with register `res` equal to `ρ`, so is the
flagged part after every number of iterates. -/
theorem support_good (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (hA : ∀ i ∈ A, i.WF) {k : ℕ}
    (res : Fin k → Fin n) (ρ : Bits k)
    (hsup : ∀ b, Pp fl (psi0 O A) b ≠ 0 → ∀ j, b (res j) = ρ j) (m' : ℕ) :
    ∀ b, Pp fl (psiM O A fl m') b ≠ 0 → ∀ j, b (res j) = ρ j := by
  intro b hb
  rw [psiM_cf O A fl hA, Pp_span] at hb
  apply hsup b
  intro h
  apply hb
  simp [h]

/-- The support statement for the state of the circuit on `n + n` qubits. -/
theorem support_good_run (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (hA : ∀ i ∈ A, i.WF) {k : ℕ}
    (res : Fin k → Fin n) (ρ : Bits k)
    (hsup : ∀ b, Pp fl (psi0 O A) b ≠ 0 → ∀ j, b (res j) = ρ j) (m' : ℕ) :
    ∀ b : Bits (n + n), Pp (Fin.castAdd n fl) (run O (iterPow A fl m') (extZ n (psi0 O A))) b ≠ 0 →
      ∀ j, b (Fin.castAdd n (res j)) = ρ j := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact fl.elim0)
  intro b hb j
  have hrun : run O (iterPow A fl m') (extZ n (psi0 O A)) = extZ n (psiM O A fl m') :=
    run_iterPow hn O A fl m' (psi0 O A)
  rw [hrun] at hb
  by_cases hbl : Blank n b
  · have e : Pp (Fin.castAdd n fl) (extZ n (psiM O A fl m')) b = Pp fl (psiM O A fl m') (restr n b) := by
      simp [Pp, extZ, hbl, restr]; congr
    rw [e] at hb
    exact support_good O A fl hA res ρ hsup m' _ hb j
  · exfalso; apply hb; simp [Pp, extZ, hbl]

/-- Counts of the iterate. -/
theorem iter_counts (A : Circ n m l) (fl : Fin n) :
    queries (iter A fl) = 2 * queries A ∧ (iter A fl).length ≤ 14 * A.length + 4 * n + 30 :=
  ⟨queries_iter A fl, length_iter A fl⟩

end U03W1
