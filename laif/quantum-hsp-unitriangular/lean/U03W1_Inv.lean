import Mathlib
import Units.T12_Circ

/-!
# Inverse circuits, the sign gate and unitarity in the gate model

Every gate of the model has an explicit inverse given by a short list of gates: the gates X, H, CNOT,
Toffoli and the oracle instruction are involutions, the phase gate satisfies `t^8 = 1`, and rotations are
inverted by negating the angle. Reversing a circuit and inverting each instruction gives the inverse
circuit. The gates preserve the inner product of amplitude vectors, hence the norm.
-/

namespace U03W1
open Targets
open scoped Classical

variable {n m l : ℕ}

/-- Inverse of one instruction as a list of instructions. -/
def invInstr : Instr n m l → List (Instr n m l)
  | .x i => [.x i]
  | .h i => [.h i]
  | .t i => List.replicate 7 (.t i)
  | .cnot i j => [.cnot i j]
  | .ccx i j k => [.ccx i j k]
  | .ry i θ => [.ry i (-θ)]
  | .cry c i θ => [.cry c i (-θ)]
  | .query inp out => [.query inp out]

/-- Inverse circuit: reverse the circuit and invert each instruction. -/
def invCirc (C : Circ n m l) : Circ n m l := (C.reverse).flatMap invInstr

/-- Sign gate on one qubit: the phase `e^{i pi}` on the state `1`. -/
def signGate (i : Fin n) : Circ n m l := [.t i, .t i, .t i, .t i]

theorem run_nil (O : Bits m → Bits l) (ψ : Bits n → ℂ) : run O ([] : Circ n m l) ψ = ψ := rfl

theorem run_single (O : Bits m → Bits l) (i : Instr n m l) (ψ : Bits n → ℂ) :
    run O [i] ψ = i.apply O ψ := rfl

/-- The phase of the gate `t`. -/
noncomputable def om : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))

theorem om_pow (k : ℕ) : om ^ k = Complex.exp (Complex.I * ((k * Real.pi / 4 : ℝ) : ℂ)) := by
  unfold om
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem om_pow_four : om ^ 4 = -1 := by
  rw [om_pow]
  have : Complex.I * (((4 : ℕ) * Real.pi / 4 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

theorem om_pow_eight : om ^ 8 = 1 := by
  rw [om_pow]
  have : Complex.I * (((8 : ℕ) * Real.pi / 4 : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

theorem norm_om : ‖om‖ = 1 := by
  unfold om
  rw [Complex.norm_exp]
  simp

theorem run_replicate_t (O : Bits m → Bits l) (i : Fin n) (k : ℕ) (ψ : Bits n → ℂ) :
    run O (List.replicate k (Instr.t i : Instr n m l)) ψ = fun b => (if b i then om ^ k else 1) * ψ b := by
  induction k generalizing ψ with
  | zero => funext b; simp [run]
  | succ k ih =>
    rw [List.replicate_succ, run_cons, ih]
    funext b
    simp only [Instr.apply, om]
    split_ifs <;> simp [pow_succ] <;> ring

theorem run_signGate (O : Bits m → Bits l) (i : Fin n) (ψ : Bits n → ℂ) (b : Bits n) :
    run O (signGate i) ψ b = if b i then -ψ b else ψ b := by
  have : (signGate i : Circ n m l) = List.replicate 4 (Instr.t i) := rfl
  rw [this, run_replicate_t, om_pow_four]
  by_cases hb : b i <;> simp [hb]

/-! ### Inverse of one instruction -/

theorem apply_h_h (O : Bits m → Bits l) (i : Fin n) (ψ : Bits n → ℂ) :
    (Instr.h i : Instr n m l).apply O ((Instr.h i : Instr n m l).apply O ψ) = ψ := by
  funext b
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  cases hb : b i
  · have e : Function.update b i false = b := by rw [← hb]; simp
    simp only [Instr.apply, hb, e]
    simp [Function.update_idem, e]
    linear_combination (ψ b) * (2 * h2)
  · have e : Function.update b i true = b := by rw [← hb]; simp
    simp only [Instr.apply, hb, e]
    simp [Function.update_idem, e]
    linear_combination (ψ b) * (2 * h2)


theorem cs1 (θ : ℝ) : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 :=
  Complex.cos_sq_add_sin_sq _

theorem apply_ry_neg (O : Bits m → Bits l) (i : Fin n) (θ : ℝ) (ψ : Bits n → ℂ) :
    (Instr.ry i θ : Instr n m l).apply O ((Instr.ry i (-θ) : Instr n m l).apply O ψ) = ψ := by
  funext b
  have h := cs1 θ
  cases hb : b i
  · have e : Function.update b i false = b := by rw [← hb]; simp
    simp only [Instr.apply, hb, e]
    simp [Function.update_idem, e, Real.cos_neg, Real.sin_neg]
    linear_combination (ψ b) * h
  · have e : Function.update b i true = b := by rw [← hb]; simp
    simp only [Instr.apply, hb, e]
    simp [Function.update_idem, e, Real.cos_neg, Real.sin_neg]
    linear_combination (ψ b) * h

theorem apply_cry_neg (O : Bits m → Bits l) (c i : Fin n) (hci : c ≠ i) (θ : ℝ) (ψ : Bits n → ℂ) :
    (Instr.cry c i θ : Instr n m l).apply O ((Instr.cry c i (-θ) : Instr n m l).apply O ψ) = ψ := by
  funext b
  have h := cs1 θ
  have hc : ∀ v, Function.update b i v c = b c := fun v => Function.update_of_ne hci _ _
  by_cases hbc : b c = true
  · cases hb : b i
    · have e : Function.update b i false = b := by rw [← hb]; simp
      simp only [Instr.apply, hb, e, hc, hbc]
      simp [Function.update_idem, e, Real.cos_neg, Real.sin_neg]
      linear_combination (ψ b) * h
    · have e : Function.update b i true = b := by rw [← hb]; simp
      simp only [Instr.apply, hb, e, hc, hbc]
      simp [Function.update_idem, e, Real.cos_neg, Real.sin_neg]
      linear_combination (ψ b) * h
  · simp [Instr.apply, hbc]

theorem apply_perm_inv (O : Bits m → Bits l) (i : Instr n m l) (hp : i.IsPerm) (hw : i.WF)
    (ψ : Bits n → ℂ) : i.apply O (i.apply O ψ) = ψ := by
  rw [Instr.apply_perm O i hp, Instr.apply_perm O i hp]
  funext b
  simp only [Instr.eff_eff O i hp hw b]

/-- The inverse list of an instruction undoes the instruction. -/
theorem run_inv_apply (O : Bits m → Bits l) (i : Instr n m l) (hw : i.WF) (ψ : Bits n → ℂ) :
    run O (invInstr i) (i.apply O ψ) = ψ := by
  cases i with
  | x j => exact apply_perm_inv O (Instr.x j) trivial hw ψ
  | h j => exact apply_h_h O j ψ
  | t j =>
    rw [invInstr, run_replicate_t]
    funext b
    simp only [Instr.apply, om]
    by_cases hb : b j
    · simp only [hb, ite_true]
      have : (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ^ 8 = 1 := om_pow_eight
      linear_combination (ψ b) * this
    · simp [hb]
  | cnot j k => exact apply_perm_inv O (Instr.cnot j k) trivial hw ψ
  | ccx j k q => exact apply_perm_inv O (Instr.ccx j k q) trivial hw ψ
  | ry j θ =>
    have := apply_ry_neg O j (-θ) ψ
    rw [neg_neg] at this
    exact this
  | cry c j θ =>
    have := apply_cry_neg O c j hw (-θ) ψ
    rw [neg_neg] at this
    exact this
  | query inp out => exact apply_perm_inv O (Instr.query inp out) trivial hw ψ

theorem apply_run_inv (O : Bits m → Bits l) (i : Instr n m l) (hw : i.WF) (ψ : Bits n → ℂ) :
    i.apply O (run O (invInstr i) ψ) = ψ := by
  cases i with
  | x j => exact apply_perm_inv O (Instr.x j) trivial hw ψ
  | h j => exact apply_h_h O j ψ
  | t j =>
    rw [invInstr, run_replicate_t]
    funext b
    simp only [Instr.apply, om]
    by_cases hb : b j
    · simp only [hb, ite_true]
      have : (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ^ 8 = 1 := om_pow_eight
      linear_combination (ψ b) * this
    · simp [hb]
  | cnot j k => exact apply_perm_inv O (Instr.cnot j k) trivial hw ψ
  | ccx j k q => exact apply_perm_inv O (Instr.ccx j k q) trivial hw ψ
  | ry j θ => exact apply_ry_neg O j θ ψ
  | cry c j θ => exact apply_cry_neg O c j hw θ ψ
  | query inp out => exact apply_perm_inv O (Instr.query inp out) trivial hw ψ

theorem run_snoc (O : Bits m → Bits l) (C : Circ n m l) (i : Instr n m l) (ψ : Bits n → ℂ) :
    run O (C ++ [i]) ψ = i.apply O (run O C ψ) := by
  rw [run_append_circ]; rfl

theorem invCirc_snoc (C : Circ n m l) (i : Instr n m l) :
    invCirc (C ++ [i]) = invInstr i ++ invCirc C := by
  simp [invCirc]

theorem invCirc_cons (C : Circ n m l) (i : Instr n m l) :
    invCirc (i :: C) = invCirc C ++ invInstr i := by
  simp [invCirc]

/-- The inverse circuit undoes a circuit of well-formed instructions. -/
theorem run_invCirc (O : Bits m → Bits l) (C : Circ n m l) (hC : ∀ i ∈ C, i.WF) (ψ : Bits n → ℂ) :
    run O (invCirc C) (run O C ψ) = ψ := by
  induction C using List.reverseRecOn generalizing ψ with
  | nil => rfl
  | append_singleton C i ih =>
    have hi : i.WF := hC i (by simp)
    have hC' : ∀ j ∈ C, j.WF := fun j hj => hC j (by simp [hj])
    rw [invCirc_snoc, run_append_circ, run_snoc, run_inv_apply O i hi, ih hC']

/-- The circuit undoes its inverse circuit. Well-formedness of the instructions is necessary: `cnot i i`
resets the qubit `i` and is not invertible. -/
theorem run_circ_invCirc (O : Bits m → Bits l) (C : Circ n m l) (hC : ∀ i ∈ C, i.WF) (ψ : Bits n → ℂ) :
    run O C (run O (invCirc C) ψ) = ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons i C ih =>
    have hi : i.WF := hC i (by simp)
    have hC' : ∀ j ∈ C, j.WF := fun j hj => hC j (by simp [hj])
    rw [invCirc_cons, run_append_circ, run_cons, apply_run_inv O i hi, ih hC']

theorem queries_append (C D : Circ n m l) : queries (C ++ D) = queries C + queries D := by
  simp [queries, List.countP_append]

theorem queries_invInstr (i : Instr n m l) : queries (invInstr i) = queries [i] := by
  cases i <;> simp [invInstr, queries, Instr.isQuery]

theorem queries_invCirc (C : Circ n m l) : queries (invCirc C) = queries C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    rw [invCirc_cons, queries_append, ih, queries_invInstr]
    have : queries (i :: C) = queries ([i] ++ C) := rfl
    rw [this, queries_append]; ring

theorem length_invInstr (i : Instr n m l) : (invInstr i).length ≤ 7 := by
  cases i <;> simp [invInstr]

theorem length_invCirc (C : Circ n m l) : (invCirc C).length ≤ 7 * C.length := by
  induction C with
  | nil => simp [invCirc]
  | cons i C ih =>
    rw [invCirc_cons, List.length_append, List.length_cons]
    have := length_invInstr i
    omega

theorem wf_invInstr (i : Instr n m l) (hw : i.WF) : ∀ j ∈ invInstr i, j.WF := by
  cases i <;> simp_all [invInstr, Instr.WF]

theorem wf_invCirc (C : Circ n m l) (hC : ∀ i ∈ C, i.WF) : ∀ j ∈ invCirc C, j.WF := by
  intro j hj
  obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp hj
  exact wf_invInstr i (hC i (List.mem_reverse.mp hi)) j hj


/-! ### Linearity -/

theorem apply_add (O : Bits m → Bits l) (i : Instr n m l) (φ ψ : Bits n → ℂ) :
    i.apply O (φ + ψ) = i.apply O φ + i.apply O ψ := by
  funext b
  cases i <;> simp only [Instr.apply, Pi.add_apply] <;> (try split_ifs) <;> ring

theorem apply_smul (O : Bits m → Bits l) (i : Instr n m l) (c : ℂ) (φ : Bits n → ℂ) :
    i.apply O (c • φ) = c • i.apply O φ := by
  funext b
  cases i <;> simp only [Instr.apply, Pi.smul_apply, smul_eq_mul] <;> (try split_ifs) <;> ring

theorem run_add (O : Bits m → Bits l) (C : Circ n m l) (φ ψ : Bits n → ℂ) :
    run O C (φ + ψ) = run O C φ + run O C ψ := by
  induction C generalizing φ ψ with
  | nil => rfl
  | cons i C ih => rw [run_cons, run_cons, run_cons, apply_add, ih]

theorem run_smul (O : Bits m → Bits l) (C : Circ n m l) (c : ℂ) (φ : Bits n → ℂ) :
    run O C (c • φ) = c • run O C φ := by
  induction C generalizing φ with
  | nil => rfl
  | cons i C ih => rw [run_cons, run_cons, apply_smul, ih]

theorem run_sub (O : Bits m → Bits l) (C : Circ n m l) (φ ψ : Bits n → ℂ) :
    run O C (φ - ψ) = run O C φ - run O C ψ := by
  have h : φ - ψ = φ + (-1 : ℂ) • ψ := by funext b; simp [sub_eq_add_neg]
  rw [h, run_add, run_smul]
  funext b; simp [sub_eq_add_neg]

/-! ### Unitarity -/

/-- Inner product of amplitude vectors. -/
noncomputable def ip (φ ψ : Bits n → ℂ) : ℂ := ∑ b, (starRingEnd ℂ) (φ b) * ψ b

theorem sum_pair (i : Fin n) (F : Bits n → ℂ) :
    ∑ b, F b = ∑ b, if b i = false then F b + F (Function.update b i true) else 0 := by
  let fl : Bits n → Bits n := fun b => Function.update b i (!b i)
  have hfl : Function.Involutive fl := by
    intro b; funext q
    by_cases h : q = i <;> simp [fl, Function.update, h]
  have h1 : ∑ b, F b = ∑ b, (if b i = false then F b else 0) + ∑ b, (if b i = true then F b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    cases b i <;> simp
  have h2 : ∑ b, (if b i = true then F b else 0) = ∑ b, if b i = false then F (Function.update b i true) else 0 := by
    rw [← Equiv.sum_comp (hfl.toPerm fl) (fun b => if b i = true then F b else 0)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b i = false
    · simp [Function.Involutive.coe_toPerm, fl, hb]
    · have hb' : b i = true := by simpa using hb
      simp [Function.Involutive.coe_toPerm, fl, hb']
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem ip_perm (e : Bits n → Bits n) (he : Function.Involutive e) (φ ψ : Bits n → ℂ) :
    ip (fun b => φ (e b)) (fun b => ψ (e b)) = ip φ ψ := by
  unfold ip
  exact Equiv.sum_comp (he.toPerm e) (fun b => (starRingEnd ℂ) (φ b) * ψ b)

/-- A gate acting on qubit `i` through a `2 x 2` block depending on the other qubits. -/
noncomputable def blk (i : Fin n) (M : Bits n → Bool → Bool → ℂ) (φ : Bits n → ℂ) : Bits n → ℂ :=
  fun b => ∑ v, M b (b i) v * φ (Function.update b i v)

theorem ip_blk (i : Fin n) (M : Bits n → Bool → Bool → ℂ)
    (hinv : ∀ b v, M (Function.update b i v) = M b)
    (horth : ∀ b u v, ∑ w, (starRingEnd ℂ) (M b w u) * M b w v = if u = v then 1 else 0)
    (φ ψ : Bits n → ℂ) : ip (blk i M φ) (blk i M ψ) = ip φ ψ := by
  unfold ip
  rw [sum_pair i (fun b => (starRingEnd ℂ) (blk i M φ b) * blk i M ψ b),
    sum_pair i (fun b => (starRingEnd ℂ) (φ b) * ψ b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b i = false
  · have e : Function.update b i false = b := by rw [← hb]; simp
    have e1 := horth b false false
    have e2 := horth b false true
    have e3 := horth b true false
    have e4 := horth b true true
    simp only [Fintype.sum_bool] at e1 e2 e3 e4
    simp only [hb, ite_true, blk, Fintype.sum_bool, Function.update_idem, Function.update_self, hinv, e,
      map_add, map_mul]
    simp at e1 e2 e3 e4 ⊢
    linear_combination ((starRingEnd ℂ) (φ b) * ψ b) * e1 +
      ((starRingEnd ℂ) (φ b) * ψ (Function.update b i true)) * e2 +
      ((starRingEnd ℂ) (φ (Function.update b i true)) * ψ b) * e3 +
      ((starRingEnd ℂ) (φ (Function.update b i true)) * ψ (Function.update b i true)) * e4
  · simp [hb]


theorem sqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring

theorem conj_cos' (θ : ℝ) : (starRingEnd ℂ) (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
  rw [← Complex.ofReal_cos]; exact Complex.conj_ofReal _

theorem conj_sin' (θ : ℝ) : (starRingEnd ℂ) (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
  rw [← Complex.ofReal_sin]; exact Complex.conj_ofReal _

theorem apply_h_blk (O : Bits m → Bits l) (i : Fin n) (φ : Bits n → ℂ) :
    (Instr.h i : Instr n m l).apply O φ =
      blk i (fun _ w v => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if w && v then -1 else 1)) φ := by
  funext b
  cases hb : b i <;> simp [Instr.apply, blk, hb] <;> ring

theorem apply_ry_blk (O : Bits m → Bits l) (i : Fin n) (θ : ℝ) (φ : Bits n → ℂ) :
    (Instr.ry i θ : Instr n m l).apply O φ =
      blk i (fun _ w v => if w then (if v then ((Real.cos θ : ℝ) : ℂ) else ((-Real.sin θ : ℝ) : ℂ))
        else (if v then ((Real.sin θ : ℝ) : ℂ) else ((Real.cos θ : ℝ) : ℂ))) φ := by
  funext b
  cases hb : b i <;> simp [Instr.apply, blk, hb] <;> ring

theorem apply_cry_blk (O : Bits m → Bits l) (c i : Fin n) (θ : ℝ) (φ : Bits n → ℂ) :
    (Instr.cry c i θ : Instr n m l).apply O φ =
      blk i (fun b w v => if b c then (if w then (if v then ((Real.cos θ : ℝ) : ℂ) else ((-Real.sin θ : ℝ) : ℂ))
        else (if v then ((Real.sin θ : ℝ) : ℂ) else ((Real.cos θ : ℝ) : ℂ))) else (if w = v then 1 else 0)) φ := by
  funext b
  by_cases hc : b c = true
  · cases hb : b i <;> simp [Instr.apply, blk, hb, hc] <;> ring
  · cases hb : b i <;> simp [Instr.apply, blk, hb, hc] <;> (congr 1; funext q; by_cases hq : q = i <;> simp_all [Function.update])

theorem ip_apply (O : Bits m → Bits l) (i : Instr n m l) (hw : i.WF) (φ ψ : Bits n → ℂ) :
    ip (i.apply O φ) (i.apply O ψ) = ip φ ψ := by
  have hperm : i.IsPerm → ip (i.apply O φ) (i.apply O ψ) = ip φ ψ := by
    intro hp
    rw [Instr.apply_perm O i hp, Instr.apply_perm O i hp]
    exact ip_perm (i.eff O) (Instr.eff_eff O i hp hw) φ ψ
  cases i with
  | x j => exact hperm trivial
  | cnot j k => exact hperm trivial
  | ccx j k q => exact hperm trivial
  | query inp out => exact hperm trivial
  | t j =>
    unfold ip
    refine Finset.sum_congr rfl fun b _ => ?_
    have hn : (starRingEnd ℂ) om * om = 1 := by
      rw [Complex.conj_mul', norm_om]; simp
    by_cases hb : b j
    · simp only [Instr.apply, hb, ite_true, map_mul]
      have : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = om := rfl
      rw [this]
      linear_combination ((starRingEnd ℂ) (φ b) * ψ b) * hn
    · simp [Instr.apply, hb]
  | h j =>
    rw [apply_h_blk, apply_h_blk]
    refine ip_blk j _ (fun b v => rfl) ?_ φ ψ
    intro b u v
    have h2 := sqrt2_inv_sq
    cases u <;> cases v <;> simp [Fintype.sum_bool] <;> linear_combination (2 : ℂ) * h2
  | ry j θ =>
    rw [apply_ry_blk, apply_ry_blk]
    refine ip_blk j _ (fun b v => rfl) ?_ φ ψ
    intro b u v
    have h := cs1 θ
    cases u <;> cases v <;> simp [Fintype.sum_bool, conj_cos', conj_sin'] <;> first | ring1 | linear_combination h
  | cry c j θ =>
    rw [apply_cry_blk, apply_cry_blk]
    have hcj : c ≠ j := hw
    refine ip_blk j _ ?_ ?_ φ ψ
    · intro b v
      funext w u
      simp [Function.update_of_ne hcj]
    · intro b u v
      have h := cs1 θ
      by_cases hc : b c = true
      · cases u <;> cases v <;> simp [Fintype.sum_bool, hc, conj_cos', conj_sin'] <;> first | ring1 | linear_combination h
      · cases u <;> cases v <;> simp [Fintype.sum_bool, hc]

theorem ip_run (O : Bits m → Bits l) (C : Circ n m l) (hC : ∀ i ∈ C, i.WF) (φ ψ : Bits n → ℂ) :
    ip (run O C φ) (run O C ψ) = ip φ ψ := by
  induction C generalizing φ ψ with
  | nil => rfl
  | cons i C ih =>
    rw [run_cons, run_cons, ih (fun j hj => hC j (by simp [hj])), ip_apply O i (hC i (by simp))]

theorem ip_self (φ : Bits n → ℂ) : ip φ φ = ((normSq φ : ℝ) : ℂ) := by
  unfold ip normSq
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.conj_mul']

/-- Running a circuit of well-formed instructions preserves the squared norm. -/
theorem normSq_run (O : Bits m → Bits l) (C : Circ n m l) (hC : ∀ i ∈ C, i.WF) (ψ : Bits n → ℂ) :
    normSq (run O C ψ) = normSq ψ := by
  have := ip_run O C hC ψ ψ
  rw [ip_self, ip_self] at this
  exact_mod_cast this

end U03W1
