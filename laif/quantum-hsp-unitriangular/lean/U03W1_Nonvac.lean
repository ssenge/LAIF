import Mathlib
import U03W1_Main

/-!
# Non-vacuity and failing cases

Concrete instances of the hypotheses and conclusions of the main statements, and cases showing that the
hypotheses cannot be dropped.
-/

namespace U03W1
open Targets
open scoped Classical

/-- The state of a single qubit with value one. -/
def one1 : Bits 1 → ℂ := basis (fun _ => true)

/-- Without well-formedness the inverse circuit does not undo a circuit: the instruction `cnot 0 0` resets
the qubit. -/
theorem invCirc_needs_wf :
    ¬ (∀ ψ : Bits 1 → ℂ, run noOracle (invCirc ([Instr.cnot 0 0] : Circ 1 0 0))
        (run noOracle ([Instr.cnot 0 0] : Circ 1 0 0) ψ) = ψ) := by
  intro h
  have := congrFun (h one1) (fun _ => true)
  simp [invCirc, invInstr, run, Instr.apply, one1, basis] at this

/-- Instance of the inverse theorem. -/
theorem invCirc_instance (ψ : Bits 2 → ℂ) :
    run noOracle (invCirc ([Instr.h 0, Instr.cnot 0 1, Instr.t 1, Instr.ry 0 1, Instr.cry 1 0 2] : Circ 2 0 0))
      (run noOracle ([Instr.h 0, Instr.cnot 0 1, Instr.t 1, Instr.ry 0 1, Instr.cry 1 0 2] : Circ 2 0 0) ψ) = ψ := by
  refine run_invCirc noOracle _ ?_ ψ
  intro i hi
  simp at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [Instr.WF]


/-- Instance of the sign gate. -/
theorem signGate_instance : run noOracle (signGate (0 : Fin 1)) one1 (fun _ => true) = -1 := by
  rw [run_signGate]; simp [one1, basis]

/-- Instance of the reflection about zero on one data qubit and one ancilla: the zero state gets the sign
`-1`. -/
theorem zeroRefl_instance :
    run noOracle (zeroRefl 1 0 0) (basis (fun _ => false)) (fun _ => false) = -1 := by
  have h := run_zeroRefl (m := 0) (l := 0) (le_refl 1) noOracle (basis (fun _ : Fin 1 => false))
  rw [ext_basis_zero] at h
  rw [h]
  have hr : restr 1 (fun _ : Fin (1 + 1) => false) = (fun _ : Fin 1 => false) := rfl
  simp [extZ, basis, Blank, hr]

/-- Without clean ancillas the reflection does not act as the sign flip of the zero state of the data
qubits: here two data qubits and an ancilla in state one. -/
theorem zeroRefl_needs_clean :
    ¬ (∀ (φ : Bits (2 + 2) → ℂ) (b : Bits (2 + 2)), run noOracle (zeroRefl 2 0 0) φ b =
      if (∀ q : Fin (2 + 2), q.val < 2 → b q = false) then -φ b else φ b) := by
  intro h
  let b0 : Bits (2 + 2) := fun q => decide (q.val = 2)
  have h1 := h (basis b0) b0
  have hL : ∀ i ∈ permPart 2 0 0, i.IsPerm ∧ i.WF :=
    fun i hi => ⟨(mem_permPart hi).1, (mem_permPart hi).2.1⟩
  have hc : czC 2 0 0 = [Instr.h (dat 2 1 (by omega)), Instr.cnot (anc 2 0 (by omega)) (dat 2 1 (by omega)),
      Instr.h (dat 2 1 (by omega))] := by unfold czC; simp
  have hD : ∀ φ b, run noOracle (czC 2 0 0) φ b =
      (fun b => if (b (anc 2 0 (by omega)) && b (dat 2 1 (by omega))) then (-1 : ℂ) else 1) b * φ b := by
    intro φ b
    rw [hc, run_cz noOracle _ _ (anc_ne_dat 2 _ _ _ _) φ b]
    cases hx : b (anc 2 0 (by omega)) <;> cases hy : b (dat 2 1 (by omega)) <;> simp [hx, hy]
  unfold zeroRefl at h1
  rw [sandwich noOracle _ _ hL _ hD] at h1
  have e1 : effs noOracle (permPart 2 0 0) b0 (anc 2 0 (by omega)) = false := by
    unfold permPart
    rw [effs_append, effs_XL noOracle 2 le_rfl b0]
    have hg : LD 2 0 0 (2 - 1) = [Instr.cnot (dat 2 0 (by omega)) (anc 2 0 (by omega))] := by
      simp [LD, lg]
    rw [hg, effs_cons]
    simp [Instr.eff, effs, Function.update, b0, dat, anc]
  have e2 : (∀ q : Fin (2 + 2), q.val < 2 → b0 q = false) := by
    intro q hq; simp [b0]; omega
  rw [e1] at h1
  rw [if_pos e2] at h1
  simp [basis] at h1
  norm_num at h1


/-! ### The iterate: a two-qubit Bell pair -/

/-- The circuit preparing a Bell pair. -/
def bellA : Circ 2 0 0 := [Instr.h 0, Instr.cnot 0 1]

theorem bellA_wf : ∀ i ∈ bellA, i.WF := by
  intro i hi
  simp [bellA] at hi
  rcases hi with rfl | rfl <;> simp [Instr.WF]

theorem psi0_bell (b : Bits 2) :
    psi0 noOracle bellA b = if b 0 = b 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y, b = ![x, y] := ⟨b 0, b 1, by funext i; fin_cases i <;> rfl⟩
  cases x <;> cases y <;>
    simp [psi0, bellA, run, Instr.apply, basis, Function.update, funext_iff, Fin.forall_fin_two]


theorem amp_bell : amp noOracle bellA 1 = 1 / 2 := by
  unfold amp flagMass
  rw [Finset.sum_eq_single (![true, true])]
  · simp [psi0_bell]
  · intro b _ hb
    by_cases h1 : b 1 = true
    · have : b 0 ≠ b 1 := by
        intro h0
        apply hb
        funext i; fin_cases i
        · simp [h0, h1]
        · simpa using h1
      rw [psi0_bell, if_neg this]; simp [h1]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem theta_bell : theta noOracle bellA 1 = Real.pi / 4 := by
  unfold theta
  rw [amp_bell]
  have : Real.sqrt (1 / 2) = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [this, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- Non-vacuity of the iterate theorem: for the Bell pair with flag qubit one, the success amplitude is
one half, and after one iterate the squared norm of the flagged part is `sin (3 pi / 4) ^ 2 = 1 / 2`
(here the angle is `pi / 4`, so the rotation maps `pi / 4` to `3 pi / 4`). -/
theorem flagMass_iter_bell :
    ∑ b : Bits (2 + 2), (if b (Fin.castAdd 2 (1 : Fin 2)) then
        ‖run noOracle (iterPow bellA 1 1) (extZ 2 (psi0 noOracle bellA)) b‖ ^ 2 else 0) = 1 / 2 := by
  rw [flagMass_iter noOracle bellA 1 bellA_wf 1, theta_bell]
  have : ((2 : ℝ) * (1 : ℕ) + 1) * (Real.pi / 4) = Real.pi - Real.pi / 4 := by push_cast; ring
  rw [this, Real.sin_pi_sub, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num


/-- Non-vacuity of the support statement: the flagged part of the Bell pair lives on `qubit 0 = 1`, and
stays there after every iterate. -/
theorem support_bell (m' : ℕ) :
    ∀ b, Pp (1 : Fin 2) (psiM noOracle bellA 1 m') b ≠ 0 → ∀ j : Fin 1, b ((fun _ => (0 : Fin 2)) j) = true := by
  refine support_good noOracle bellA 1 bellA_wf (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => true) ?_ m'
  intro b hb j
  by_cases h1 : b 1 = true
  · by_cases h0 : b 0 = b 1
    · simpa [h0] using h1
    · exfalso; apply hb
      have : psi0 noOracle bellA b = 0 := by rw [psi0_bell, if_neg h0]
      simp [Pp, h1, this]
  · exfalso; apply hb; simp [Pp, h1]

/-! ### The iterate: the trivial circuit -/

theorem amp_empty : amp noOracle ([] : Circ 1 0 0) 0 = 0 := by
  unfold amp flagMass
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : b 0 = true
  · have : b ≠ fun _ => false := fun e => by simp [e] at h
    simp [psi0, run, basis, this]
  · simp [h]

/-- Non-vacuity of the case `a = 0`: the state after `m'` iterates is `(-1)^m'` times the initial state. -/
theorem iter_pow_empty (m' : ℕ) :
    run noOracle (iterPow ([] : Circ 1 0 0) 0 m') (extZ 1 (psi0 noOracle ([] : Circ 1 0 0))) =
      extZ 1 (((-1 : ℂ) ^ m') • psi0 noOracle ([] : Circ 1 0 0)) :=
  (iter_pow noOracle ([] : Circ 1 0 0) 0 (by simp) m').2.1 amp_empty

/-! ### Failing case: the iterate without the sign gate -/

/-- The iterate with the sign gate replaced by the identity. -/
def iterNoSign (A : Circ n m l) : Circ (n + n) m l :=
  liftC n (invCirc A) ++ zeroRefl n m l ++ liftC n A

theorem run_iterNoSign (hn : 1 ≤ n) (O : Bits m → Bits l) (A : Circ n m l) (hA : ∀ i ∈ A, i.WF)
    (φ : Bits n → ℂ) :
    run O (iterNoSign A) (extZ n φ) = extZ n (φ - (2 * ip (psi0 O A) φ) • psi0 O A) := by
  unfold iterNoSign
  rw [run_append_circ, run_append_circ, run_liftC, run_zeroRefl hn, run_liftC]
  rw [← UsU O A hA φ]
  rfl

/-- Without the sign gate one step does not change the squared norm of the flagged part: the step maps the
initial state to its negative. -/
theorem noSign_flagMass (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (hA : ∀ i ∈ A, i.WF) :
    flagMass (Fin.castAdd n fl) (run O (iterNoSign A) (extZ n (psi0 O A))) = amp O A fl := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact fl.elim0)
  rw [run_iterNoSign hn O A hA, flagMass_ext]
  have h1 : ip (psi0 O A) (psi0 O A) = 1 := by
    rw [ip_self, normSq_psi0 O A hA]; simp
  rw [h1]
  have : psi0 O A - (2 * (1 : ℂ)) • psi0 O A = (-1 : ℂ) • psi0 O A := by
    funext b; simp; ring
  rw [this]
  unfold flagMass amp flagMass
  refine Finset.sum_congr rfl fun b _ => ?_
  simp


/-- The angle `pi / 6`. -/
noncomputable def th6 : ℝ := Real.pi / 6

theorem sin_th6 : Real.sin th6 = 1 / 2 := Real.sin_pi_div_six
theorem cos_th6 : Real.cos th6 = Real.sqrt 3 / 2 := Real.cos_pi_div_six

theorem csin_th6 : Complex.sin (th6 : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_sin, sin_th6]; push_cast; ring

theorem ccos_th6 : Complex.cos (th6 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) / 2 := by
  rw [← Complex.ofReal_cos, cos_th6]; push_cast; ring

/-- One rotation of the single qubit by the angle `pi / 6`. -/
noncomputable def ryA : Circ 1 0 0 := [Instr.ry 0 th6]

theorem ryA_wf : ∀ i ∈ ryA, i.WF := by
  intro i hi
  simp [ryA] at hi
  subst hi; trivial

theorem psi0_ry (b : Bits 1) :
    psi0 noOracle ryA b = if b 0 then (-(1 / 2 : ℝ) : ℂ) else (((Real.sqrt 3 / 2 : ℝ)) : ℂ) := by
  obtain ⟨x, rfl⟩ : ∃ x, b = fun _ => x := ⟨b 0, by funext i; fin_cases i; rfl⟩
  have hu1 : Function.update (fun _ : Fin 1 => true) 0 false = fun _ => false := by
    funext i; fin_cases i; simp
  have hu2 : Function.update (fun _ : Fin 1 => false) 0 true = fun _ => true := by
    funext i; fin_cases i; simp
  have hne : ((fun _ : Fin 1 => true) = fun _ => false) ↔ False := by simp [funext_iff]
  have hne2 : ((fun _ : Fin 1 => false) = fun _ => true) ↔ False := by simp [funext_iff]
  cases x <;>
    simp [psi0, ryA, run, Instr.apply, basis, hu1, hu2, hne, hne2, csin_th6, ccos_th6]

theorem amp_ry : amp noOracle ryA 0 = 1 / 4 := by
  unfold amp flagMass
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp [psi0_ry]; norm_num
  · intro b _ hb
    by_cases h : b 0 = true
    · exfalso; apply hb; funext i; fin_cases i; simpa using h
    · simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem theta_ry : theta noOracle ryA 0 = Real.pi / 6 := by
  unfold theta
  rw [amp_ry]
  have : Real.sqrt (1 / 4) = Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- With the sign gate, one iterate gives the squared norm `sin (3 pi / 6) ^ 2 = 1` for the flagged part. -/
theorem flagMass_iter_ry :
    ∑ b : Bits (1 + 1), (if b (Fin.castAdd 1 (0 : Fin 1)) then
        ‖run noOracle (iterPow ryA 0 1) (extZ 1 (psi0 noOracle ryA)) b‖ ^ 2 else 0) = 1 := by
  rw [flagMass_iter noOracle ryA 0 ryA_wf 1, theta_ry]
  have : ((2 : ℝ) * (1 : ℕ) + 1) * (Real.pi / 6) = Real.pi / 2 := by push_cast; ring
  rw [this, Real.sin_pi_div_two]; norm_num

/-- Without the sign gate the same quantity is `1 / 4`, so the statement fails: the sign gate is needed. -/
theorem flagMass_noSign_ry :
    flagMass (Fin.castAdd 1 (0 : Fin 1)) (run noOracle (iterNoSign ryA) (extZ 1 (psi0 noOracle ryA))) = 1 / 4 := by
  rw [noSign_flagMass noOracle ryA 0 ryA_wf, amp_ry]

theorem sign_gate_needed :
    flagMass (Fin.castAdd 1 (0 : Fin 1)) (run noOracle (iterNoSign ryA) (extZ 1 (psi0 noOracle ryA))) ≠
      Real.sin ((2 * (1 : ℕ) + 1) * theta noOracle ryA 0) ^ 2 := by
  rw [flagMass_noSign_ry, theta_ry]
  have : ((2 : ℝ) * (1 : ℕ) + 1) * (Real.pi / 6) = Real.pi / 2 := by push_cast; ring
  rw [this, Real.sin_pi_div_two]; norm_num

end U03W1
