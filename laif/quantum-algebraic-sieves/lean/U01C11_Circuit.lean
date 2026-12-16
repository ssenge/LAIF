import Mathlib

/-!
# Boolean circuits and reversible circuits on classical bit strings

A Boolean circuit over `{AND, XOR, NOT}` with fan-in two is a list of gates. Wires `0, ..., u-1` are
the inputs and gate number `k` writes wire `u + k`. A reversible circuit is a list of the gates
`X`, `CNOT`, `CCNOT` acting on a bit string `ℕ → Bool`. The compute, copy, uncompute construction
maps `|x>|y>|0^s>` to `|x>|y xor C(x)>|0^s>` with at most `4 s + w` gates.
-/

namespace U01C11

/-- A gate of a Boolean circuit; the arguments are wire numbers. -/
inductive BGate
  | and (p q : ℕ)
  | xor (p q : ℕ)
  | not (p : ℕ)

/-- Value of a gate on the wire valuation `w`. -/
def BGate.val (w : ℕ → Bool) : BGate → Bool
  | .and p q => w p && w q
  | .xor p q => Bool.xor (w p) (w q)
  | .not p => !(w p)

/-- All wires read by a gate lie below `n`. -/
def BGate.Below (n : ℕ) : BGate → Prop
  | .and p q => p < n ∧ q < n
  | .xor p q => p < n ∧ q < n
  | .not p => p < n

/-- Wire valuation after running gates `gs`, the first gate writing wire `k`. -/
def run : List BGate → ℕ → (ℕ → Bool) → (ℕ → Bool)
  | [], _, w => w
  | g :: gs, k, w => run gs (k + 1) (Function.update w k (g.val w))

/-- Well-formedness: gate `k` of the list (starting at wire `u`) reads only earlier wires. -/
def WF : List BGate → ℕ → Prop
  | [], _ => True
  | g :: gs, k => g.Below k ∧ WF gs (k + 1)

/-- A Boolean circuit with `u` inputs, gate list and output wires. -/
structure BCircuit where
  u : ℕ
  gates : List BGate
  outs : List ℕ
  wf : WF gates u
  outs_lt : ∀ o ∈ outs, o < u + gates.length

/-- Size (number of gates). -/
def BCircuit.size (C : BCircuit) : ℕ := C.gates.length

/-- Number of outputs. -/
def BCircuit.width (C : BCircuit) : ℕ := C.outs.length

/-- Evaluation: the output bits on the input `x` (extended by `false`). -/
def BCircuit.eval (C : BCircuit) (x : ℕ → Bool) : List Bool :=
  C.outs.map (run C.gates C.u (fun j => if j < C.u then x j else false))

/-! ### Reversible gates -/

/-- Reversible gates on bit strings. -/
inductive RGate
  | x (t : ℕ)
  | cnot (c t : ℕ)
  | ccnot (c₁ c₂ t : ℕ)

/-- Action of a reversible gate. -/
def RGate.apply : RGate → (ℕ → Bool) → (ℕ → Bool)
  | .x t, s => Function.update s t (!(s t))
  | .cnot c t, s => Function.update s t (Bool.xor (s t) (s c))
  | .ccnot c₁ c₂ t, s => Function.update s t (Bool.xor (s t) (s c₁ && s c₂))

/-- Target wire. -/
def RGate.tgt : RGate → ℕ
  | .x t => t
  | .cnot _ t => t
  | .ccnot _ _ t => t

/-- Control wires differ from the target. -/
def RGate.Ok : RGate → Prop
  | .x _ => True
  | .cnot c t => c ≠ t
  | .ccnot c₁ c₂ t => c₁ ≠ t ∧ c₂ ≠ t

/-- Wires touched by a gate. -/
def RGate.touches (g : RGate) (j : ℕ) : Prop :=
  match g with
  | .x t => j = t
  | .cnot c t => j = c ∨ j = t
  | .ccnot c₁ c₂ t => j = c₁ ∨ j = c₂ ∨ j = t

/-- Apply a list of gates in order. -/
def applyList : List RGate → (ℕ → Bool) → (ℕ → Bool)
  | [], s => s
  | g :: gs, s => applyList gs (g.apply s)

theorem applyList_append (a b : List RGate) (s : ℕ → Bool) :
    applyList (a ++ b) s = applyList b (applyList a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons g a ih => simp [applyList, ih]

theorem RGate.apply_apply (g : RGate) (hg : g.Ok) (s : ℕ → Bool) : g.apply (g.apply s) = s := by
  funext j
  cases g with
  | x t =>
    by_cases h : j = t <;> simp [RGate.apply, Function.update, h]
  | cnot c t =>
    have hc : c ≠ t := hg
    by_cases h : j = t
    · rw [h]; simp [RGate.apply, Function.update, hc]
    · simp [RGate.apply, Function.update, h]
  | ccnot c₁ c₂ t =>
    obtain ⟨h1, h2⟩ := hg
    by_cases h : j = t
    · rw [h]; simp [RGate.apply, Function.update, h1, h2]
    · simp [RGate.apply, Function.update, h]

/-- All gates are well formed. -/
def AllOk (gs : List RGate) : Prop := ∀ g ∈ gs, g.Ok

theorem applyList_reverse_apply (gs : List RGate) (hg : AllOk gs) (s : ℕ → Bool) :
    applyList gs.reverse (applyList gs s) = s := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    have hg' : AllOk gs := fun h hh => hg h (List.mem_cons_of_mem _ hh)
    have hgo : g.Ok := hg g (List.mem_cons_self ..)
    simp only [applyList, List.reverse_cons, applyList_append]
    rw [ih hg']
    simp [RGate.apply_apply g hgo]

/-- The gate `g` commutes with flipping bits on a set `T` of wires it does not touch. -/
def xorT (T : ℕ → Prop) [DecidablePred T] (c : ℕ → Bool) (s : ℕ → Bool) : ℕ → Bool :=
  fun j => if T j then Bool.xor (s j) (c j) else s j

theorem RGate.apply_xorT (g : RGate) (T : ℕ → Prop) [DecidablePred T] (c : ℕ → Bool)
    (hT : ∀ j, g.touches j → ¬ T j) (s : ℕ → Bool) :
    g.apply (xorT T c s) = xorT T c (g.apply s) := by
  funext j
  cases g with
  | x t =>
    have ht : ¬ T t := hT t (by simp [RGate.touches])
    by_cases h : j = t
    · subst h; simp [RGate.apply, xorT, Function.update, ht]
    · simp [RGate.apply, xorT, Function.update, h]
  | cnot c' t =>
    have ht : ¬ T t := hT t (by simp [RGate.touches])
    have hc : ¬ T c' := hT c' (by simp [RGate.touches])
    by_cases h : j = t
    · subst h; simp [RGate.apply, xorT, Function.update, ht, hc]
    · simp [RGate.apply, xorT, Function.update, h]
  | ccnot c₁ c₂ t =>
    have ht : ¬ T t := hT t (by simp [RGate.touches])
    have hc1 : ¬ T c₁ := hT c₁ (by simp [RGate.touches])
    have hc2 : ¬ T c₂ := hT c₂ (by simp [RGate.touches])
    by_cases h : j = t
    · subst h; simp [RGate.apply, xorT, Function.update, ht, hc1, hc2]
    · simp [RGate.apply, xorT, Function.update, h]

theorem applyList_xorT (gs : List RGate) (T : ℕ → Prop) [DecidablePred T] (c : ℕ → Bool)
    (hT : ∀ g ∈ gs, ∀ j, g.touches j → ¬ T j) (s : ℕ → Bool) :
    applyList gs (xorT T c s) = xorT T c (applyList gs s) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyList]
    rw [RGate.apply_xorT g T c (hT g (List.mem_cons_self ..)),
      ih (fun h hh => hT h (List.mem_cons_of_mem _ hh))]

end U01C11
