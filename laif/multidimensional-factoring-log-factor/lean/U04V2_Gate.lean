import Mathlib
import U04W1_Final

/-!
# Quantum circuits on bit configurations

A state on `w` qubits is a function from configurations `Fin w → Bool` to `ℂ`. A gate is a linear
map given pointwise: a reversible gate acts by permuting configurations, `had` is the Hadamard
gate on one qubit, `cphase` multiplies the amplitude of configurations with two given bits set by
a root of unity.
-/

open Complex

namespace U04V2

/-- A state on `w` qubits. -/
abbrev St (w : ℕ) := (Fin w → Bool) → ℂ

/-- Gates: reversible gates, Hadamard on one qubit, controlled phase `exp (2 π i / 2^k)`. -/
inductive QGate (w : ℕ)
  | rev (g : U04W1.RGate w)
  | had (a : Fin w)
  | cphase (a b : Fin w) (h : a ≠ b) (k : ℕ)

/-- Action of a gate on a state. -/
noncomputable def QGate.apply {w : ℕ} : QGate w → St w → St w
  | .rev g, ψ => fun z => ψ (g.apply z)
  | .had a, ψ => fun z =>
      (ψ (Function.update z a false) + (if z a then -1 else 1) * ψ (Function.update z a true))
        / (Real.sqrt 2 : ℂ)
  | .cphase a b _ k, ψ => fun z =>
      if z a = true ∧ z b = true then Complex.exp (2 * Real.pi * Complex.I / 2 ^ k) * ψ z else ψ z

/-- A quantum circuit is a list of gates. -/
abbrev QCirc (w : ℕ) := List (QGate w)

/-- Running a circuit: left fold of the gate actions. -/
noncomputable def QCirc.run {w : ℕ} (C : QCirc w) (ψ : St w) : St w :=
  C.foldl (fun φ g => g.apply φ) ψ

/-- Number of gates. -/
def QCirc.size {w : ℕ} (C : QCirc w) : ℕ := C.length

/-- Squared norm of a state. -/
noncomputable def norm2 {w : ℕ} (ψ : St w) : ℝ := ∑ z, ‖ψ z‖ ^ 2

/-- Marginal law of the qubits in `S` after running `C` on `ψ0`. -/
noncomputable def law {w : ℕ} (C : QCirc w) (ψ0 : St w) (S : Finset (Fin w)) (y : S → Bool) : ℝ :=
  ∑ z : Fin w → Bool with ∀ s : S, z s = y s, ‖C.run ψ0 z‖ ^ 2

/-- Basis state of a configuration. -/
def basis {w : ℕ} (s : Fin w → Bool) : St w := fun z => if z = s then 1 else 0

theorem run_nil {w : ℕ} (ψ : St w) : QCirc.run ([] : QCirc w) ψ = ψ := rfl

theorem run_cons {w : ℕ} (g : QGate w) (C : QCirc w) (ψ : St w) :
    QCirc.run (g :: C) ψ = QCirc.run C (g.apply ψ) := rfl

/-- Running a concatenation runs the first circuit and then the second. -/
theorem run_append {w : ℕ} (C D : QCirc w) (ψ : St w) :
    (C ++ D).run ψ = D.run (C.run ψ) := by
  unfold QCirc.run; rw [List.foldl_append]

theorem QGate.apply_add {w : ℕ} (g : QGate w) (ψ φ : St w) :
    g.apply (ψ + φ) = g.apply ψ + g.apply φ := by
  cases g with
  | rev g => rfl
  | had a => funext z; simp only [QGate.apply, Pi.add_apply]; ring
  | cphase a b h k => funext z; simp only [QGate.apply, Pi.add_apply]; split_ifs <;> ring

theorem QGate.apply_smul {w : ℕ} (g : QGate w) (c : ℂ) (ψ : St w) :
    g.apply (c • ψ) = c • g.apply ψ := by
  cases g with
  | rev g => rfl
  | had a => funext z; simp only [QGate.apply, Pi.smul_apply, smul_eq_mul]; ring
  | cphase a b h k => funext z; simp only [QGate.apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem QGate.apply_zero {w : ℕ} (g : QGate w) : g.apply 0 = 0 := by
  simpa using g.apply_smul 0 0

theorem run_add {w : ℕ} (C : QCirc w) (ψ φ : St w) : C.run (ψ + φ) = C.run ψ + C.run φ := by
  induction C generalizing ψ φ with
  | nil => rfl
  | cons g C ih => rw [run_cons, run_cons, run_cons, QGate.apply_add, ih]

theorem run_smul {w : ℕ} (C : QCirc w) (c : ℂ) (ψ : St w) : C.run (c • ψ) = c • C.run ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih => rw [run_cons, run_cons, QGate.apply_smul, ih]

theorem run_zero {w : ℕ} (C : QCirc w) : C.run 0 = 0 := by
  simpa using run_smul C 0 0

theorem run_sum {w : ℕ} {ι : Type*} (C : QCirc w) (s : Finset ι) (f : ι → St w) :
    C.run (∑ i ∈ s, f i) = ∑ i ∈ s, C.run (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using run_zero C
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, run_add, ih]

/-! ### Unitarity -/

theorem parallelogram_sqrt (u v : ℂ) :
    ‖(u + v) / (Real.sqrt 2 : ℂ)‖ ^ 2 + ‖(u - v) / (Real.sqrt 2 : ℂ)‖ ^ 2
      = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_pow, h2,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-- Flip of one bit. -/
def flipBit {w : ℕ} (a : Fin w) : Equiv.Perm (Fin w → Bool) where
  toFun z := Function.update z a (!z a)
  invFun z := Function.update z a (!z a)
  left_inv z := by funext j; by_cases h : j = a <;> simp [h]
  right_inv z := by funext j; by_cases h : j = a <;> simp [h]

theorem had_pair {w : ℕ} (a : Fin w) (ψ : St w) (z : Fin w → Bool) :
    ‖(QGate.had a).apply ψ z‖ ^ 2 + ‖(QGate.had a).apply ψ (flipBit a z)‖ ^ 2
      = ‖ψ z‖ ^ 2 + ‖ψ (flipBit a z)‖ ^ 2 := by
  have e1 : ∀ v, Function.update (flipBit a z) a v = Function.update z a v := by
    intro v; funext j; by_cases h : j = a <;> simp [h, flipBit]
  have e2 : ∀ v, Function.update z a v = Function.update z a v := fun _ => rfl
  by_cases hz : z a = true
  · have hf : flipBit a z = Function.update z a false := by
      funext j; by_cases h : j = a <;> simp [h, flipBit, hz]
    have hz' : z = Function.update z a true := by
      funext j; by_cases h : j = a <;> simp [h, hz]
    have hA : (QGate.had a).apply ψ z =
        (ψ (flipBit a z) - ψ z) / (Real.sqrt 2 : ℂ) := by
      simp only [QGate.apply, hz, ite_true]
      rw [← hz', ← hf]; ring
    have hB : (QGate.had a).apply ψ (flipBit a z) =
        (ψ (flipBit a z) + ψ z) / (Real.sqrt 2 : ℂ) := by
      have : (flipBit a z) a = false := by simp [flipBit, hz]
      simp only [QGate.apply, this, e1]
      rw [← hz', ← hf]; simp
    rw [hA, hB]
    have := parallelogram_sqrt (ψ (flipBit a z)) (ψ z)
    linarith
  · have hz0 : z a = false := by simpa using hz
    have hf : flipBit a z = Function.update z a true := by
      funext j; by_cases h : j = a <;> simp [h, flipBit, hz0]
    have hz' : z = Function.update z a false := by
      funext j; by_cases h : j = a <;> simp [h, hz0]
    have hA : (QGate.had a).apply ψ z = (ψ z + ψ (flipBit a z)) / (Real.sqrt 2 : ℂ) := by
      simp only [QGate.apply, hz0]
      rw [← hz', ← hf]; simp
    have hB : (QGate.had a).apply ψ (flipBit a z) =
        (ψ z - ψ (flipBit a z)) / (Real.sqrt 2 : ℂ) := by
      have : (flipBit a z) a = true := by simp [flipBit, hz0]
      simp only [QGate.apply, this, e1]
      rw [← hz', ← hf]; simp; ring
    rw [hA, hB]
    exact parallelogram_sqrt (ψ z) (ψ (flipBit a z))

theorem norm2_had {w : ℕ} (a : Fin w) (ψ : St w) :
    norm2 ((QGate.had a).apply ψ) = norm2 ψ := by
  have key : ∀ f : St w, norm2 f = ∑ z, (‖f z‖ ^ 2 + ‖f (flipBit a z)‖ ^ 2) / 2 := by
    intro f
    unfold norm2
    have h := Equiv.sum_comp (flipBit a) (fun z => ‖f z‖ ^ 2)
    have : ∑ z, (‖f z‖ ^ 2 + ‖f (flipBit a z)‖ ^ 2) / 2
        = (∑ z, ‖f z‖ ^ 2 + ∑ z, ‖f (flipBit a z)‖ ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [this, h]; ring
  rw [key, key ψ]
  exact Finset.sum_congr rfl (fun z _ => by rw [had_pair])

theorem norm2_cphase {w : ℕ} (a b : Fin w) (h : a ≠ b) (k : ℕ) (ψ : St w) :
    norm2 ((QGate.cphase a b h k).apply ψ) = norm2 ψ := by
  unfold norm2
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [QGate.apply]
  split_ifs
  · rw [norm_mul, Complex.norm_exp]
    have : (2 * Real.pi * Complex.I / 2 ^ k : ℂ).re = 0 := by
      have h2 : (2 * Real.pi * Complex.I / 2 ^ k : ℂ) = ((2 * Real.pi / 2 ^ k : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [this]; simp
  · rfl

theorem norm2_rev {w : ℕ} (g : U04W1.RGate w) (ψ : St w) :
    norm2 ((QGate.rev g).apply ψ) = norm2 ψ := by
  unfold norm2
  let e : Equiv.Perm (Fin w → Bool) :=
    ⟨g.apply, g.apply, U04W1.RGate.apply_apply g, U04W1.RGate.apply_apply g⟩
  exact Equiv.sum_comp e (fun z => ‖ψ z‖ ^ 2)

/-- Every gate preserves the squared norm. -/
theorem norm2_apply {w : ℕ} (g : QGate w) (ψ : St w) : norm2 (g.apply ψ) = norm2 ψ := by
  cases g with
  | rev g => exact norm2_rev g ψ
  | had a => exact norm2_had a ψ
  | cphase a b h k => exact norm2_cphase a b h k ψ

/-- Every circuit preserves the squared norm. -/
theorem norm2_run {w : ℕ} (C : QCirc w) (ψ : St w) : norm2 (C.run ψ) = norm2 ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih => rw [run_cons, ih, norm2_apply]

/-- The marginal law on all qubits sums to the squared norm of the input. -/
theorem law_total {w : ℕ} (C : QCirc w) (ψ0 : St w) :
    ∑ y : (↥(Finset.univ : Finset (Fin w)) → Bool), law C ψ0 Finset.univ y = norm2 ψ0 := by
  classical
  rw [← norm2_run C ψ0]
  unfold law norm2
  rw [← Finset.sum_fiberwise Finset.univ
    (fun z : Fin w → Bool => fun s : (Finset.univ : Finset (Fin w)) => z s)
    (fun z => ‖C.run ψ0 z‖ ^ 2)]
  rfl

/-! ### The lift of reversible circuits -/

/-- The quantum circuit of a reversible circuit. -/
def liftR {w : ℕ} (R : U04W1.RCirc w) : QCirc w := R.map QGate.rev

theorem liftR_size {w : ℕ} (R : U04W1.RCirc w) : (liftR R).size = R.size := by
  simp [liftR, QCirc.size, U04W1.RCirc.size]

theorem liftR_append {w : ℕ} (R S : U04W1.RCirc w) : liftR (R ++ S) = liftR R ++ liftR S := by
  simp [liftR]

theorem rev_basis {w : ℕ} (g : U04W1.RGate w) (s : Fin w → Bool) :
    (QGate.rev g).apply (basis s) = basis (g.apply s) := by
  funext z
  simp only [QGate.apply, basis]
  have : g.apply z = s ↔ z = g.apply s := by
    constructor
    · intro h; rw [← h, U04W1.RGate.apply_apply]
    · intro h; rw [h, U04W1.RGate.apply_apply]
  simp [this]

theorem liftR_basis {w : ℕ} (R : U04W1.RCirc w) (s : Fin w → Bool) :
    (liftR R).run (basis s) = basis (R.run s) := by
  induction R generalizing s with
  | nil => rfl
  | cons g R ih =>
    simp only [liftR, List.map_cons] at ih ⊢
    rw [run_cons, rev_basis, ih, U04W1.run_cons]

/-! ### The Hadamard layer -/

/-- One Hadamard gate on every qubit. -/
def hadAll (w : ℕ) : QCirc w := (List.finRange w).map QGate.had

theorem hadAll_size (w : ℕ) : (hadAll w).size = w := by
  simp [hadAll, QCirc.size]

end U04V2
