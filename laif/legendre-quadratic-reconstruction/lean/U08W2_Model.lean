import Mathlib

/-!
# A small imperative cost model

Registers are natural numbers `ℕ → ℕ`. Expressions use the arithmetic of natural numbers (truncated
subtraction, floor division). The cost of an operation is the number of bit operations of the schoolbook
algorithm on the current values: addition, subtraction and comparison cost `size a + size b + 1`,
multiplication, division and remainder cost `(size a + 1) * (size b + 1)`, constants and registers cost `1`.
A loop tests its guard before each pass and performs at most `fuel` passes.
-/

namespace U08W2

/-- The register store. -/
abbrev Store := ℕ → ℕ

/-- Arithmetic expressions over registers. -/
inductive Expr
  | var (i : ℕ)
  | const (n : ℕ)
  | add (e f : Expr)
  | sub (e f : Expr)
  | mul (e f : Expr)
  | div (e f : Expr)
  | mod (e f : Expr)
  | lt (e f : Expr)
  | eqz (e : Expr)

/-- Value of an expression. Comparisons and tests return `1` or `0`. -/
def Expr.eval : Expr → Store → ℕ
  | .var i, s => s i
  | .const n, _ => n
  | .add e f, s => e.eval s + f.eval s
  | .sub e f, s => e.eval s - f.eval s
  | .mul e f, s => e.eval s * f.eval s
  | .div e f, s => e.eval s / f.eval s
  | .mod e f, s => e.eval s % f.eval s
  | .lt e f, s => if e.eval s < f.eval s then 1 else 0
  | .eqz e, s => if e.eval s = 0 then 1 else 0

/-- Bit cost of evaluating an expression on the current store. -/
def Expr.cost : Expr → Store → ℕ
  | .var _, _ => 1
  | .const _, _ => 1
  | .add e f, s => e.cost s + f.cost s + (Nat.size (e.eval s) + Nat.size (f.eval s) + 1)
  | .sub e f, s => e.cost s + f.cost s + (Nat.size (e.eval s) + Nat.size (f.eval s) + 1)
  | .mul e f, s => e.cost s + f.cost s + (Nat.size (e.eval s) + 1) * (Nat.size (f.eval s) + 1)
  | .div e f, s => e.cost s + f.cost s + (Nat.size (e.eval s) + 1) * (Nat.size (f.eval s) + 1)
  | .mod e f, s => e.cost s + f.cost s + (Nat.size (e.eval s) + 1) * (Nat.size (f.eval s) + 1)
  | .lt e f, s => e.cost s + f.cost s + (Nat.size (e.eval s) + Nat.size (f.eval s) + 1)
  | .eqz e, s => e.cost s + (Nat.size (e.eval s) + 1)

/-- Commands. `loop fuel e body` tests `e` before each pass and runs at most `fuel` passes. -/
inductive Cmd
  | skip
  | set (i : ℕ) (e : Expr)
  | seq (c d : Cmd)
  | ite (e : Expr) (c d : Cmd)
  | loop (fuel : ℕ) (e : Expr) (body : Cmd)

/-- Iteration of a guarded body with fuel; returns the store and the total cost. -/
def iterRun (g : Expr) (f : Store → Store × ℕ) : ℕ → Store → Store × ℕ
  | 0, s => (s, 0)
  | n + 1, s =>
    if g.eval s ≠ 0 then
      ((iterRun g f n (f s).1).1, g.cost s + (f s).2 + (iterRun g f n (f s).1).2)
    else (s, g.cost s)

/-- Execution: final store and total cost. -/
def Cmd.run : Cmd → Store → Store × ℕ
  | .skip, s => (s, 0)
  | .set i e, s => (Function.update s i (e.eval s), e.cost s)
  | .seq c d, s => ((d.run (c.run s).1).1, (c.run s).2 + (d.run (c.run s).1).2)
  | .ite e c d, s =>
    if e.eval s ≠ 0 then (c.run s).1 |> fun s' => (s', e.cost s + (c.run s).2)
    else (d.run s).1 |> fun s' => (s', e.cost s + (d.run s).2)
  | .loop n e b, s => iterRun e b.run n s

/-- Final store of a run. -/
def Cmd.exec (c : Cmd) (s : Store) : Store := (c.run s).1

/-- Cost of a run. -/
def Cmd.cost (c : Cmd) (s : Store) : ℕ := (c.run s).2

@[simp] theorem run_skip (s : Store) : Cmd.skip.run s = (s, 0) := rfl

/-- The cost of a sequence is the sum and the store is composed. -/
theorem run_seq (c d : Cmd) (s : Store) :
    (Cmd.seq c d).run s = ((d.run (c.run s).1).1, (c.run s).2 + (d.run (c.run s).1).2) := rfl

theorem exec_seq (c d : Cmd) (s : Store) : (Cmd.seq c d).exec s = d.exec (c.exec s) := rfl

theorem cost_seq (c d : Cmd) (s : Store) :
    (Cmd.seq c d).cost s = c.cost s + d.cost (c.exec s) := rfl

@[simp] theorem exec_set (i : ℕ) (e : Expr) (s : Store) :
    (Cmd.set i e).exec s = Function.update s i (e.eval s) := rfl

@[simp] theorem cost_set (i : ℕ) (e : Expr) (s : Store) : (Cmd.set i e).cost s = e.cost s := rfl

@[simp] theorem exec_skip (s : Store) : Cmd.skip.exec s = s := rfl
@[simp] theorem cost_skip (s : Store) : Cmd.skip.cost s = 0 := rfl

theorem exec_ite_pos {e : Expr} {c d : Cmd} {s : Store} (h : e.eval s ≠ 0) :
    (Cmd.ite e c d).exec s = c.exec s := by simp [Cmd.exec, Cmd.run, h]

theorem exec_ite_neg {e : Expr} {c d : Cmd} {s : Store} (h : e.eval s = 0) :
    (Cmd.ite e c d).exec s = d.exec s := by simp [Cmd.exec, Cmd.run, h]

theorem cost_ite_pos {e : Expr} {c d : Cmd} {s : Store} (h : e.eval s ≠ 0) :
    (Cmd.ite e c d).cost s = e.cost s + c.cost s := by simp [Cmd.cost, Cmd.run, h]

theorem cost_ite_neg {e : Expr} {c d : Cmd} {s : Store} (h : e.eval s = 0) :
    (Cmd.ite e c d).cost s = e.cost s + d.cost s := by simp [Cmd.cost, Cmd.run, h]

/-! ### Operation costs -/

/-- An operation on operands of at most `L` bits costs at most `(L+1)^2`. -/
theorem cost_modmul_le {a b L : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    (Nat.size a + Nat.size b + 1 ≤ (L + 1) ^ 2) ∧
      (Nat.size a + 1) * (Nat.size b + 1) ≤ (L + 1) ^ 2 := by
  have h1 : Nat.size a ≤ L := Nat.size_le.2 ha
  have h2 : Nat.size b ≤ L := Nat.size_le.2 hb
  constructor
  · nlinarith
  · rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)

/-- Operations on residues modulo `p` and on products of two residues cost at most `(2 size p + 1)^2`. -/
theorem cost_residue_op_le {a b p : ℕ} (ha : a < p ^ 2) (hb : b < p ^ 2) :
    (Nat.size a + Nat.size b + 1 ≤ (2 * Nat.size p + 1) ^ 2) ∧
      (Nat.size a + 1) * (Nat.size b + 1) ≤ (2 * Nat.size p + 1) ^ 2 := by
  have hp : p ^ 2 ≤ 2 ^ (2 * Nat.size p) := by
    have := Nat.lt_size_self p
    calc p ^ 2 ≤ (2 ^ Nat.size p) ^ 2 := Nat.pow_le_pow_left this.le 2
      _ = 2 ^ (2 * Nat.size p) := by rw [← pow_mul, mul_comm]
  exact cost_modmul_le (L := 2 * Nat.size p) (lt_of_lt_of_le ha hp) (lt_of_lt_of_le hb hp)

/-! ### Reasoning about loops -/

theorem iterRun_spec (g : Expr) (body : Cmd) (Kg Kb : ℕ) (I : Store → Prop) (μ : Store → ℕ)
    (hg : ∀ s, I s → g.cost s ≤ Kg)
    (hb : ∀ s, I s → g.eval s ≠ 0 →
      I (body.exec s) ∧ μ (body.exec s) < μ s ∧ body.cost s ≤ Kb) :
    ∀ (F : ℕ) (s : Store), I s → μ s ≤ F →
      I (iterRun g body.run F s).1 ∧ g.eval (iterRun g body.run F s).1 = 0 ∧
        (iterRun g body.run F s).2 ≤ μ s * (Kg + Kb) + Kg := by
  intro F
  induction F with
  | zero =>
    intro s hI hμ
    by_cases h : g.eval s = 0
    · simp only [iterRun]; exact ⟨hI, h, Nat.zero_le _⟩
    · have := (hb s hI h).2.1; omega
  | succ n ih =>
    intro s hI hμ
    by_cases h : g.eval s = 0
    · have e : iterRun g body.run (n + 1) s = (s, g.cost s) := by simp [iterRun, h]
      rw [e]
      exact ⟨hI, h, by have := hg s hI; omega⟩
    · obtain ⟨hI', hlt, hc⟩ := hb s hI h
      have ih' := ih (body.exec s) hI' (by omega)
      have e : iterRun g body.run (n + 1) s = ((iterRun g body.run n (body.exec s)).1,
          g.cost s + body.cost s + (iterRun g body.run n (body.exec s)).2) := by
        simp [iterRun, h, Cmd.exec, Cmd.cost]
      rw [e]
      refine ⟨ih'.1, ih'.2.1, ?_⟩
      have h2 := ih'.2.2
      have h3 := hg s hI
      have h4 : μ (body.exec s) * (Kg + Kb) + (Kg + Kb) ≤ μ s * (Kg + Kb) := by
        calc μ (body.exec s) * (Kg + Kb) + (Kg + Kb) = (μ (body.exec s) + 1) * (Kg + Kb) := by ring
          _ ≤ μ s * (Kg + Kb) := Nat.mul_le_mul_right _ hlt
      omega

/-- Loop rule: invariant `I`, measure `μ`, fuel at least the initial measure. -/
theorem loop_spec (F : ℕ) (g : Expr) (body : Cmd) (Kg Kb : ℕ) (I : Store → Prop) (μ : Store → ℕ)
    (hg : ∀ s, I s → g.cost s ≤ Kg)
    (hb : ∀ s, I s → g.eval s ≠ 0 →
      I (body.exec s) ∧ μ (body.exec s) < μ s ∧ body.cost s ≤ Kb)
    (s : Store) (hI : I s) (hμ : μ s ≤ F) :
    I ((Cmd.loop F g body).exec s) ∧ g.eval ((Cmd.loop F g body).exec s) = 0 ∧
      (Cmd.loop F g body).cost s ≤ μ s * (Kg + Kb) + Kg :=
  iterRun_spec g body Kg Kb I μ hg hb F s hI hμ

theorem exec_loop_succ_neg {n : ℕ} {g : Expr} {b : Cmd} {s : Store} (h : g.eval s = 0) :
    (Cmd.loop (n + 1) g b).exec s = s := by simp [Cmd.exec, Cmd.run, iterRun, h]

end U08W2
