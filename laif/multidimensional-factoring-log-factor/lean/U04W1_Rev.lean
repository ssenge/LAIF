import Mathlib

/-!
# Reversible circuits over the gates NOT, CNOT and Toffoli

A reversible circuit on `w` wires is a list of gates acting on bit vectors `Fin w → Bool`.
Every gate is an involution, so a circuit is undone by running its reverse.
-/

namespace U04W1

/-- Gates on `w` wires: NOT, controlled NOT and Toffoli, with pairwise distinct wires. -/
inductive RGate (w : ℕ)
  | x (a : Fin w)
  | cnot (a b : Fin w) (h : a ≠ b)
  | toff (a b c : Fin w) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

/-- A reversible circuit is a list of gates. -/
abbrev RCirc (w : ℕ) := List (RGate w)

/-- Action of one gate: `x` flips `a`, `cnot` flips `b` iff `a`, `toff` flips `c` iff `a` and `b`. -/
def RGate.apply {w : ℕ} : RGate w → (Fin w → Bool) → (Fin w → Bool)
  | .x a, s => fun j => if j = a then !s j else s j
  | .cnot a b _, s => fun j => if j = b then xor (s j) (s a) else s j
  | .toff a b c _ _ _, s => fun j => if j = c then xor (s j) (s a && s b) else s j

/-- Running a circuit: left fold of the gate actions. -/
def RCirc.run {w : ℕ} (R : RCirc w) (s : Fin w → Bool) : Fin w → Bool :=
  R.foldl (fun t g => g.apply t) s

/-- The circuit with the gates in reverse order. -/
def RCirc.reverse {w : ℕ} (R : RCirc w) : RCirc w := List.reverse R

/-- Number of gates. -/
def RCirc.size {w : ℕ} (R : RCirc w) : ℕ := R.length

theorem RGate.apply_apply {w : ℕ} (g : RGate w) (s : Fin w → Bool) :
    g.apply (g.apply s) = s := by
  cases g with
  | x a => funext j; by_cases h : j = a <;> simp [RGate.apply, h]
  | cnot a b hab =>
    funext j
    by_cases h : j = b
    · subst h; simp [RGate.apply, hab]
    · simp [RGate.apply, h]
  | toff a b c hab hac hbc =>
    funext j
    by_cases h : j = c
    · subst h; simp [RGate.apply, hac, hbc]
    · simp [RGate.apply, h]

theorem run_nil {w : ℕ} (s : Fin w → Bool) : RCirc.run ([] : RCirc w) s = s := rfl

theorem run_cons {w : ℕ} (g : RGate w) (R : RCirc w) (s : Fin w → Bool) :
    RCirc.run (g :: R) s = RCirc.run R (g.apply s) := rfl

/-- Running a concatenation runs the first circuit and then the second. -/
theorem run_append {w : ℕ} (R S : RCirc w) (x : Fin w → Bool) :
    (R ++ S).run x = S.run (R.run x) := by
  unfold RCirc.run; rw [List.foldl_append]

/-- Running the reverse undoes a circuit. -/
theorem run_reverse_run {w : ℕ} (R : RCirc w) (x : Fin w → Bool) :
    (R.reverse).run (R.run x) = x := by
  induction R generalizing x with
  | nil => rfl
  | cons g R ih =>
    have e : RCirc.reverse (g :: R) = RCirc.reverse R ++ [g] := by simp [RCirc.reverse]
    rw [e, run_append, run_cons g R x, ih]
    exact RGate.apply_apply g x

theorem run_run_reverse {w : ℕ} (R : RCirc w) (x : Fin w → Bool) :
    R.run ((R.reverse).run x) = x := by
  have := run_reverse_run R.reverse x
  rwa [show R.reverse.reverse = R from List.reverse_reverse R] at this

/-- The action of a reversible circuit is injective. -/
theorem run_injective {w : ℕ} (R : RCirc w) : Function.Injective R.run := by
  intro x y h
  have := congrArg R.reverse.run h
  rwa [run_reverse_run, run_reverse_run] at this

/-- The action of a reversible circuit as a permutation of the bit vectors. -/
def RCirc.toPerm {w : ℕ} (R : RCirc w) : Equiv.Perm (Fin w → Bool) where
  toFun := R.run
  invFun := R.reverse.run
  left_inv := run_reverse_run R
  right_inv := run_run_reverse R

/-- A reversible circuit cannot erase a bit. -/
theorem not_realizes_const : ¬ ∃ R : RCirc 1, ∀ x, R.run x = fun _ => false := by
  rintro ⟨R, h⟩
  have h1 := h (fun _ => true)
  have h2 := h (fun _ => false)
  have := run_injective R (h1.trans h2.symm)
  have := congrFun this 0
  simp at this

end U04W1
