import Mathlib

/-! # A counted register machine over a finite field

A program is a list of instructions.  Each instruction writes one register (a register is named by a pair of
natural numbers) with the result of one field operation on registers: a constant, an addition, a subtraction,
a multiplication, an inversion (with `0⁻¹ = 0`), or the value in the field of the Legendre symbol (the quadratic
character) of a register.  Every instruction has cost one, and the cost of a program is its length.  There are no
jumps: the program is a straight line, so the cost does not depend on the input.

This module defines the machine, proves that running a concatenation is the composition, and gives a
program that performs row reduction on an `N × (d + r)` array without any case distinction: a zero pivot is
repaired by adding a lower row, using the indicator `1 - a a⁻¹` of `a = 0`.  It is proved that, when the first `d`
columns have trivial kernel and the last `r` columns are `A X`, the program leaves `X` in the last `r`
columns of the first `d` rows, and that its cost is at most `1 + d (N (5 + 4 W) + 1 + W)` with `W = d + r`.
-/

open Finset

namespace LegH

/-- Registers are named by pairs of natural numbers. -/
abbrev Reg := ℕ × ℕ

/-- The operations of unit cost. -/
inductive Op (F : Type*)
  | const (c : F)
  | add (i j : Reg)
  | sub (i j : Reg)
  | mul (i j : Reg)
  | inv (i : Reg)
  | leg (i : Reg)

/-- An instruction writes the result of one operation to a register. -/
structure Instr (F : Type*) where
  dst : Reg
  op : Op F

/-- A program is a list of instructions. -/
abbrev Prog (F : Type*) := List (Instr F)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Legendre symbol (quadratic character) of `a`, as an element of the field. -/
def legVal (a : F) : F := ((quadraticChar F a : ℤ) : F)

/-- The value of an operation on a register assignment. -/
def Op.eval : Op F → (Reg → F) → F
  | .const c, _ => c
  | .add i j, r => r i + r j
  | .sub i j, r => r i - r j
  | .mul i j, r => r i * r j
  | .inv i, r => (r i)⁻¹
  | .leg i, r => legVal (r i)

/-- Execution of one instruction. -/
def Instr.exec (x : Instr F) (r : Reg → F) : Reg → F :=
  Function.update r x.dst (x.op.eval r)

/-- Execution of a program. -/
def run (P : Prog F) (r : Reg → F) : Reg → F := P.foldl (fun s x => x.exec s) r

/-- The cost of a program: one unit per instruction. -/
def cost (P : Prog F) : ℕ := P.length

@[simp] lemma run_nil (r : Reg → F) : run ([] : Prog F) r = r := rfl

@[simp] lemma run_cons (x : Instr F) (P : Prog F) (r : Reg → F) :
    run (x :: P) r = run P (x.exec r) := rfl

lemma run_append (P Q : Prog F) (r : Reg → F) : run (P ++ Q) r = run Q (run P r) := by
  simp [run, List.foldl_append]

@[simp] lemma cost_append (P Q : Prog F) : cost (P ++ Q) = cost P + cost Q := by
  simp [cost]

lemma run_flatMap (g : ℕ → Prog F) (ks : List ℕ) (r : Reg → F) :
    run (ks.flatMap g) r = ks.foldl (fun s k => run (g k) s) r := by
  induction ks generalizing r with
  | nil => rfl
  | cons k ks ih => simp [List.flatMap_cons, run_append, ih]

lemma cost_flatMap_le (g : ℕ → Prog F) (ks : List ℕ) (B : ℕ) (h : ∀ k ∈ ks, cost (g k) ≤ B) :
    cost (ks.flatMap g) ≤ ks.length * B := by
  induction ks with
  | nil => simp [cost]
  | cons k ks ih =>
    simp only [List.flatMap_cons, cost_append, List.length_cons]
    have h1 := h k (by simp)
    have h2 := ih (fun k hk => h k (by simp [hk]))
    nlinarith

/-- A register that is not written by a program keeps its value. -/
lemma run_eq_of_ne (P : Prog F) (r : Reg → F) (q : Reg) (h : ∀ x ∈ P, x.dst ≠ q) :
    run P r q = r q := by
  induction P generalizing r with
  | nil => rfl
  | cons x P ih =>
    simp only [run_cons]
    rw [ih _ (fun y hy => h y (by simp [hy]))]
    simp [Instr.exec, Function.update_of_ne (h x (by simp)).symm]

/-! ### Row operations on the array of registers `(a, b)` with `a < N`, `b < W` -/

/-- The register array agrees with the matrix `M` on the rows `< N` and columns `< W`. -/
def Agree (N W : ℕ) (r : Reg → F) (M : ℕ → ℕ → F) : Prop :=
  ∀ a b, a < N → b < W → r (a, b) = M a b

/-- Row `i` of `M` is replaced by `g (M i b) (e * M j b)`. -/
def rowComb (g : F → F → F) (M : ℕ → ℕ → F) (i j : ℕ) (e : F) : ℕ → ℕ → F :=
  fun a b => if a = i then g (M i b) (e * M j b) else M a b

/-- Row `i` of `M` is multiplied by `u`. -/
def rowScale (M : ℕ → ℕ → F) (i : ℕ) (u : F) : ℕ → ℕ → F :=
  fun a b => if a = i then u * M i b else M a b

/-- A column of the row operation "row `i` := `g` (row `i`) (`e` times row `j`)": two instructions. -/
def combCol (cmb : Reg → Reg → Op F) (i j : ℕ) (E T : Reg) (k : ℕ) : Prog F :=
  [⟨T, .mul E (j, k)⟩, ⟨(i, k), cmb (i, k) T⟩]

lemma combCol_loop (cmb : Reg → Reg → Op F) (g : F → F → F)
    (hg : ∀ x y (r : Reg → F), (cmb x y).eval r = g (r x) (r y))
    (N : ℕ) (i j : ℕ) (hi : i < N) (hj : j < N) (hij : i ≠ j) (E T : Reg) (hE : E.1 = N) (hT : T.1 = N)
    (hET : E ≠ T) :
    ∀ (ks : List ℕ), ks.Nodup → ∀ (r : Reg → F),
      run (ks.flatMap (combCol cmb i j E T)) r E = r E ∧
      ∀ q : Reg, q.1 < N →
        run (ks.flatMap (combCol cmb i j E T)) r q =
          if q.1 = i ∧ q.2 ∈ ks then g (r q) (r E * r (j, q.2)) else r q := by
  intro ks
  induction ks with
  | nil => intro _ r; simp
  | cons k ks ih =>
    intro hnd r
    rw [List.nodup_cons] at hnd
    have hik : (i, k) ≠ T := fun h => by have := congrArg Prod.fst h; simp at this; omega
    have hjk : (j, k) ≠ T := fun h => by have := congrArg Prod.fst h; simp at this; omega
    have hEi : E ≠ (i, k) := fun h => by have := congrArg Prod.fst h; simp at this; omega
    set r1 := run (combCol cmb i j E T k) r with hr1
    have h1T : r1 T = r E * r (j, k) := by
      simp [hr1, combCol, run, Instr.exec, Op.eval, hik.symm, Function.update_of_ne, hET, hjk]
    have h1E : r1 E = r E := by
      simp [hr1, combCol, run, Instr.exec, Op.eval, Function.update_of_ne, hEi, hET]
    have h1q : ∀ q : Reg, q.1 < N → r1 q = if q = (i, k) then g (r q) (r E * r (j, k)) else r q := by
      intro q hq
      have hqT : q ≠ T := fun h => by rw [h] at hq; omega
      by_cases hqi : q = (i, k)
      · subst hqi
        simp [hr1, combCol, run, Instr.exec, Op.eval, hg, hik, Function.update_of_ne, hET]
        refine (hg (i, k) T _).trans ?_
        simp [hik, Function.update_of_ne]
      · simp [hr1, combCol, run, Instr.exec, Op.eval, hqi, hqT, Function.update_of_ne]
    obtain ⟨ihE, ihq⟩ := ih hnd.2 r1
    simp only [List.flatMap_cons, run_append]
    rw [← hr1]
    refine ⟨by rw [ihE, h1E], fun q hq => ?_⟩
    rw [ihq q hq, h1E]
    have hj1 : r1 (j, q.2) = r (j, q.2) := by
      rw [h1q (j, q.2) (by simpa using hj)]
      have : (j, q.2) ≠ (i, k) := fun h => hij (by have := congrArg Prod.fst h; simpa using this.symm)
      simp [this]
    rw [hj1]
    by_cases hq1 : q.1 = i
    · by_cases hq2 : q.2 = k
      · have hqk : q = (i, k) := Prod.ext hq1 hq2
        have hk : k ∉ ks := hnd.1
        subst hqk
        simp [h1q _ hq, hk]
      · have hqk : q ≠ (i, k) := fun h => hq2 (by rw [h])
        simp [h1q q hq, hqk, hq1, hq2]
    · have hqk : q ≠ (i, k) := fun h => hq1 (by rw [h])
      simp [h1q q hq, hqk, hq1]

/-- Row `i` := row `i` plus `e` times row `j`. -/
def rowAdd (M : ℕ → ℕ → F) (i j : ℕ) (e : F) : ℕ → ℕ → F := rowComb (· + ·) M i j e

/-- Row `i` := row `i` minus `e` times row `j`. -/
def rowSub (M : ℕ → ℕ → F) (i j : ℕ) (e : F) : ℕ → ℕ → F := rowComb (· - ·) M i j e

lemma agree_comb (cmb : Reg → Reg → Op F) (g : F → F → F)
    (hg : ∀ x y (r : Reg → F), (cmb x y).eval r = g (r x) (r y))
    (N W : ℕ) (i j : ℕ) (hi : i < N) (hj : j < N) (hij : i ≠ j) (E T : Reg) (hE : E.1 = N) (hT : T.1 = N)
    (hET : E ≠ T) (r : Reg → F) (M : ℕ → ℕ → F) (hr : Agree N W r M) :
    Agree N W (run ((List.range W).flatMap (combCol cmb i j E T)) r) (rowComb g M i j (r E)) := by
  obtain ⟨-, h2⟩ := combCol_loop cmb g hg N i j hi hj hij E T hE hT hET (List.range W) (List.nodup_range) r
  intro a b ha hb
  rw [h2 (a, b) ha]
  simp only [rowComb]
  by_cases hai : a = i
  · subst hai
    simp [hb, hr a b ha hb, hr j b hj hb]
  · simp [hai, hr a b ha hb]

lemma agree_of_dst (N W : ℕ) (P : Prog F) (hP : ∀ x ∈ P, N ≤ x.dst.1) (r : Reg → F) (M : ℕ → ℕ → F)
    (hr : Agree N W r M) : Agree N W (run P r) M := by
  intro a b ha hb
  rw [run_eq_of_ne P r (a, b) (fun x hx h => by have := hP x hx; rw [h] at this; simp at this; omega)]
  exact hr a b ha hb

/-- Folding a block over a list preserves an invariant that each block preserves. -/
lemma run_flatMap_inv {α : Type*} (Q : (Reg → F) → α → Prop) (blk : ℕ → Prog F) (f : α → ℕ → α)
    (js : List ℕ) (h : ∀ j ∈ js, ∀ r a, Q r a → Q (run (blk j) r) (f a j)) :
    ∀ r a, Q r a → Q (run (js.flatMap blk) r) (js.foldl f a) := by
  induction js with
  | nil => intro r a h0; simpa using h0
  | cons j js ih =>
    intro r a h0
    simp only [List.flatMap_cons, run_append, List.foldl_cons]
    exact ih (fun j' hj' => h j' (by simp [hj'])) _ _ (h j (by simp) r a h0)

/-! ### The blocks of the elimination program

The scratch registers are `(N, 0), …, (N, 6)`: the inverse of the pivot, a product, the constant one, the indicator
of a zero pivot, the product with a pivot row entry, the constant zero, and the factor of an elimination row. -/

/-- Make the pivot `(c, c)` nonzero by adding row `j` when it is zero: the indicator `1 - a a⁻¹` of `a = 0` is
the factor. -/
def fixBlock (N W c j : ℕ) : Prog F :=
  [⟨(N, 0), .inv (c, c)⟩, ⟨(N, 1), .mul (c, c) (N, 0)⟩, ⟨(N, 2), .const 1⟩, ⟨(N, 3), .sub (N, 2) (N, 1)⟩] ++
    (List.range W).flatMap (combCol (fun x y => Op.add x y) c j (N, 3) (N, 4))

/-- Multiply row `c` by the inverse of the pivot. -/
def normBlock (N W c : ℕ) : Prog F :=
  ⟨(N, 0), .inv (c, c)⟩ :: (List.range W).flatMap (fun k => [⟨(c, k), Op.mul (c, k) (N, 0)⟩])

/-- Subtract from row `i` the multiple `(i, c)` of row `c`. -/
def elimBlock (N W c i : ℕ) : Prog F :=
  ⟨(N, 6), .add (i, c) (N, 5)⟩ :: (List.range W).flatMap (combCol (fun x y => Op.sub x y) i c (N, 6) (N, 4))

/-- One column of the elimination. -/
def colProg (N W c : ℕ) : Prog F :=
  (List.range' (c + 1) (N - c - 1)).flatMap (fixBlock N W c) ++ normBlock N W c ++
    ((List.range N).filter (· ≠ c)).flatMap (elimBlock N W c)

/-- The elimination program for an array with `N` rows, `d` pivot columns and `r` further columns. -/
def elimProg (N d r : ℕ) : Prog F :=
  ⟨(N, 5), .const 0⟩ :: (List.range d).flatMap (colProg N (d + r))

/-- Semantic row operations of the elimination. -/
def fixAll (N c : ℕ) (M : ℕ → ℕ → F) : ℕ → ℕ → F :=
  (List.range' (c + 1) (N - c - 1)).foldl (fun M j => rowAdd M c j (1 - M c c * (M c c)⁻¹)) M

/-- Eliminate column `c` from all rows other than `c`. -/
def elimAll (N c : ℕ) (M : ℕ → ℕ → F) : ℕ → ℕ → F :=
  ((List.range N).filter (· ≠ c)).foldl (fun M i => rowSub M i c (M i c)) M

/-- One column step of the elimination on matrices. -/
def colStep (N c : ℕ) (M : ℕ → ℕ → F) : ℕ → ℕ → F :=
  elimAll N c (rowScale (fixAll N c M) c ((fixAll N c M) c c)⁻¹)

/-- The `d` column steps. -/
def elimSem (N d : ℕ) (M : ℕ → ℕ → F) : ℕ → ℕ → F :=
  (List.range d).foldl (fun M c => colStep N c M) M

/-- Invariant of the register array: agreement with the matrix, and the scratch register `(N, 5)` is zero. -/
def Inv (N W : ℕ) (r : Reg → F) (M : ℕ → ℕ → F) : Prop := Agree N W r M ∧ r (N, 5) = 0

lemma fixBlock_inv (N W c j : ℕ) (hc : c < N) (hcW : c < W) (hj : j < N) (hcj : c ≠ j) (r : Reg → F)
    (M : ℕ → ℕ → F) (h : Inv N W r M) :
    Inv N W (run (fixBlock N W c j) r) (rowAdd M c j (1 - M c c * (M c c)⁻¹)) := by
  obtain ⟨hA, hz⟩ := h
  unfold fixBlock
  rw [run_append]
  set r1 := run [⟨(N, 0), Op.inv (c, c)⟩, ⟨(N, 1), Op.mul (c, c) (N, 0)⟩, ⟨(N, 2), Op.const 1⟩,
    ⟨(N, 3), Op.sub (N, 2) (N, 1)⟩] r with hr1
  have hA1 : Agree N W r1 M := agree_of_dst N W _ (by simp) r M hA
  have hE : r1 (N, 3) = 1 - M c c * (M c c)⁻¹ := by
    have hcc : r (c, c) = M c c := hA c c hc hcW
    simp [hr1, run, Instr.exec, Op.eval, hcc, Function.update_of_ne, hc.ne]
  have hz1 : r1 (N, 5) = 0 := by rw [hr1, run_eq_of_ne _ _ _ (by simp)]; exact hz
  refine ⟨?_, ?_⟩
  · have := agree_comb (fun x y => Op.add x y) (· + ·) (fun _ _ _ => rfl) N W c j hc hj hcj (N, 3) (N, 4)
      rfl rfl (by simp) r1 M hA1
    rw [hE] at this
    exact this
  · rw [run_eq_of_ne _ _ _ _]
    · exact hz1
    · intro x hx
      simp only [List.mem_flatMap, combCol, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨k, -, rfl | rfl⟩ := hx <;> simp <;> intro h <;> omega

lemma scaleCol_loop (N c : ℕ) (hc : c < N) :
    ∀ (ks : List ℕ), ks.Nodup → ∀ (r : Reg → F),
      run (ks.flatMap (fun k => [⟨(c, k), Op.mul (c, k) (N, 0)⟩])) r (N, 0) = r (N, 0) ∧
      ∀ q : Reg, run (ks.flatMap (fun k => [⟨(c, k), Op.mul (c, k) (N, 0)⟩])) r q =
        if q.1 = c ∧ q.2 ∈ ks then r q * r (N, 0) else r q := by
  intro ks
  induction ks with
  | nil => intro _ r; simp
  | cons k ks ih =>
    intro hnd r
    rw [List.nodup_cons] at hnd
    have hne : (c, k) ≠ (N, 0) := fun h => by have := congrArg Prod.fst h; simp at this; omega
    have e1 : ∀ q : Reg, run [⟨(c, k), Op.mul (c, k) (N, 0)⟩] r q =
        if q = (c, k) then r (c, k) * r (N, 0) else r q := by
      intro q; by_cases hq : q = (c, k) <;> simp [run, Instr.exec, Op.eval, hq]
    obtain ⟨ihE, ihq⟩ := ih hnd.2 (run [⟨(c, k), Op.mul (c, k) (N, 0)⟩] r)
    simp only [List.flatMap_cons, run_append]
    have h0 : run [⟨(c, k), Op.mul (c, k) (N, 0)⟩] r (N, 0) = r (N, 0) := by
      rw [e1]; simp [hne.symm]
    refine ⟨by rw [ihE, h0], fun q => ?_⟩
    rw [ihq q, h0, e1 q]
    by_cases h1 : q.1 = c
    · by_cases h2 : q.2 = k
      · have hq : q = (c, k) := Prod.ext h1 h2
        subst hq
        simp [hnd.1]
      · have hq : q ≠ (c, k) := fun h => h2 (by rw [h])
        simp [hq, h1, h2]
    · have hq : q ≠ (c, k) := fun h => h1 (by rw [h])
      simp [hq, h1]

lemma normBlock_inv (N W c : ℕ) (hc : c < N) (hcW : c < W) (r : Reg → F) (M : ℕ → ℕ → F) (h : Inv N W r M) :
    Inv N W (run (normBlock N W c) r) (rowScale M c (M c c)⁻¹) := by
  obtain ⟨hA, hz⟩ := h
  unfold normBlock
  rw [run_cons]
  set r1 := Instr.exec ⟨(N, 0), Op.inv (c, c)⟩ r with hr1
  have hcc : r (c, c) = M c c := hA c c hc hcW
  have h0 : r1 (N, 0) = (M c c)⁻¹ := by simp [hr1, Instr.exec, Op.eval, hcc]
  have hr1q : ∀ q : Reg, q ≠ (N, 0) → r1 q = r q := fun q hq => by
    simp [hr1, Instr.exec, hq, Function.update_of_ne]
  obtain ⟨-, hq⟩ := scaleCol_loop N c hc (List.range W) List.nodup_range r1
  refine ⟨fun a b ha hb => ?_, ?_⟩
  · rw [hq (a, b)]
    have hne : (a, b) ≠ (N, 0) := fun h => by have := congrArg Prod.fst h; simp at this; omega
    simp only [rowScale]
    by_cases hac : a = c
    · subst hac
      simp [hb, hr1q _ hne, hA a b ha hb, h0, mul_comm]
    · simp [hac, hr1q _ hne, hA a b ha hb]
  · rw [run_eq_of_ne]
    · rw [hr1q _ (by simp), hz]
    · intro x hx
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨k, -, rfl⟩ := hx
      simp; intro h; omega

lemma elimBlock_inv (N W c i : ℕ) (hc : c < N) (hcW : c < W) (hi : i < N) (hic : i ≠ c) (r : Reg → F)
    (M : ℕ → ℕ → F) (h : Inv N W r M) :
    Inv N W (run (elimBlock N W c i) r) (rowSub M i c (M i c)) := by
  obtain ⟨hA, hz⟩ := h
  unfold elimBlock
  rw [run_cons]
  set r1 := Instr.exec ⟨(N, 6), Op.add (i, c) (N, 5)⟩ r with hr1
  have hE : r1 (N, 6) = M i c := by
    simp [hr1, Instr.exec, Op.eval, hz, hA i c hi hcW]
  have hr1q : ∀ q : Reg, q ≠ (N, 6) → r1 q = r q := fun q hq => by
    simp [hr1, Instr.exec, hq, Function.update_of_ne]
  have hA1 : Agree N W r1 M := fun a b ha hb => by
    rw [hr1q _ (fun h => by have := congrArg Prod.fst h; simp at this; omega)]; exact hA a b ha hb
  have := agree_comb (fun x y => Op.sub x y) (· - ·) (fun _ _ _ => rfl) N W i c hi hc hic (N, 6) (N, 4)
    rfl rfl (by simp) r1 M hA1
  rw [hE] at this
  refine ⟨this, ?_⟩
  rw [run_eq_of_ne]
  · rw [hr1q _ (by simp), hz]
  · intro x hx
    simp only [List.mem_flatMap, combCol, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨k, -, rfl | rfl⟩ := hx <;> simp <;> intro h <;> omega

lemma colProg_inv (N W c : ℕ) (hc : c < N) (hcW : c < W) (r : Reg → F) (M : ℕ → ℕ → F)
    (h : Inv N W r M) : Inv N W (run (colProg N W c) r) (colStep N c M) := by
  unfold colProg colStep
  rw [run_append, run_append]
  have h1 := run_flatMap_inv (Inv N W) (fixBlock N W c) (fun M j => rowAdd M c j (1 - M c c * (M c c)⁻¹))
    (List.range' (c + 1) (N - c - 1))
    (fun j hj r' M' h' => by
      rw [List.mem_range'_1] at hj
      exact fixBlock_inv N W c j hc hcW (by omega) (by omega) r' M' h') r M h
  have h2 := normBlock_inv N W c hc hcW _ _ h1
  have h3 := run_flatMap_inv (Inv N W) (elimBlock N W c) (fun M i => rowSub M i c (M i c))
    ((List.range N).filter (· ≠ c))
    (fun i hi r' M' h' => by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
      exact elimBlock_inv N W c i hc hcW hi.1 hi.2 r' M' h') _ _ h2
  exact h3

lemma elimProg_inv (N d r : ℕ) (hd : d ≤ N) (r0 : Reg → F) (M0 : ℕ → ℕ → F)
    (h : Agree N (d + r) r0 M0) :
    Agree N (d + r) (run (elimProg N d r) r0) (elimSem N d M0) := by
  unfold elimProg elimSem
  rw [run_cons]
  have h0 : Inv N (d + r) (Instr.exec ⟨(N, 5), Op.const 0⟩ r0) M0 := by
    refine ⟨fun a b ha hb => ?_, by simp [Instr.exec, Op.eval]⟩
    simp [Instr.exec, h a b ha hb, Function.update_of_ne, (show (a, b) ≠ (N, 5) from fun h => by
      have := congrArg Prod.fst h; simp at this; omega)]
  exact (run_flatMap_inv (Inv N (d + r)) (colProg N (d + r)) (fun M c => colStep N c M) (List.range d)
    (fun c hc r' M' h' => by
      rw [List.mem_range] at hc
      exact colProg_inv N (d + r) c (by omega) (by omega) r' M' h') _ _ h0).1

/-- The cost of the elimination program. -/
theorem cost_elimProg (N d r : ℕ) :
    cost (elimProg (F := F) N d r) ≤ 1 + d * (N * (5 + 4 * (d + r)) + 1 + (d + r)) := by
  set W := d + r with hW
  have hfix : ∀ c j, cost (fixBlock (F := F) N W c j) ≤ 4 + 2 * W := by
    intro c j
    simp only [fixBlock, cost, List.length_append, List.length_cons, List.length_nil]
    have := cost_flatMap_le (combCol (F := F) (fun x y => Op.add x y) c j (N, 3) (N, 4)) (List.range W) 2
      (fun k _ => by simp [cost, combCol])
    simp only [cost, List.length_range] at this
    omega
  have hnorm : ∀ c, cost (normBlock (F := F) N W c) ≤ 1 + W := by
    intro c
    simp only [normBlock, cost, List.length_cons]
    have := cost_flatMap_le (fun k => ([⟨(c, k), Op.mul (c, k) (N, 0)⟩] : Prog F)) (List.range W) 1
      (fun k _ => by simp [cost])
    simp only [cost, List.length_range] at this
    omega
  have helim : ∀ c i, cost (elimBlock (F := F) N W c i) ≤ 1 + 2 * W := by
    intro c i
    simp only [elimBlock, cost, List.length_cons]
    have := cost_flatMap_le (combCol (F := F) (fun x y => Op.sub x y) i c (N, 6) (N, 4)) (List.range W) 2
      (fun k _ => by simp [cost, combCol])
    simp only [cost, List.length_range] at this
    omega
  have hcol : ∀ c, cost (colProg (F := F) N W c) ≤ N * (5 + 4 * W) + 1 + W := by
    intro c
    unfold colProg
    simp only [cost_append]
    have a1 := cost_flatMap_le (fixBlock (F := F) N W c) (List.range' (c + 1) (N - c - 1)) (4 + 2 * W)
      (fun j _ => hfix c j)
    have a3 := cost_flatMap_le (elimBlock (F := F) N W c) ((List.range N).filter (· ≠ c)) (1 + 2 * W)
      (fun i _ => helim c i)
    have l1 : (List.range' (c + 1) (N - c - 1)).length ≤ N := by simp; omega
    have l3 : ((List.range N).filter (· ≠ c)).length ≤ N := by
      refine (List.length_filter_le _ _).trans (by simp)
    have b1 : (List.range' (c + 1) (N - c - 1)).length * (4 + 2 * W) ≤ N * (4 + 2 * W) :=
      Nat.mul_le_mul_right _ l1
    have b3 : ((List.range N).filter (· ≠ c)).length * (1 + 2 * W) ≤ N * (1 + 2 * W) :=
      Nat.mul_le_mul_right _ l3
    have := hnorm c
    simp only [cost] at *
    nlinarith
  unfold elimProg
  simp only [cost, List.length_cons, ← hW]
  have := cost_flatMap_le (colProg (F := F) N W) (List.range d) (N * (5 + 4 * W) + 1 + W)
    (fun c _ => hcol c)
  simp only [cost, List.length_range] at this
  omega

/-! ### Correctness of the elimination on matrices -/

/-- The vector `v` is annihilated by the rows `< N` of `M` (restricted to the columns `< W`). -/
def Ann (N W : ℕ) (M : ℕ → ℕ → F) (v : ℕ → F) : Prop :=
  ∀ i < N, ∑ k ∈ range W, M i k * v k = 0

/-- The first `c` columns of the rows `< N` are the first `c` columns of the identity. -/
def Form (N c : ℕ) (M : ℕ → ℕ → F) : Prop :=
  ∀ a < N, ∀ k < c, M a k = if a = k then 1 else 0

lemma ann_rowComb (g : F → F → F) (σ : F) (hg : ∀ x y, g x y = x + σ * y) (N W i j : ℕ) (hi : i < N)
    (hj : j < N) (hij : i ≠ j) (M : ℕ → ℕ → F) (e : F) (v : ℕ → F) :
    Ann N W (rowComb g M i j e) v ↔ Ann N W M v := by
  have hrow : ∑ k ∈ range W, rowComb g M i j e i k * v k =
      ∑ k ∈ range W, M i k * v k + σ * e * ∑ k ∈ range W, M j k * v k := by
    simp only [rowComb, if_true, hg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hother : ∀ a, a ≠ i → ∑ k ∈ range W, rowComb g M i j e a k * v k = ∑ k ∈ range W, M a k * v k := by
    intro a ha; simp [rowComb, ha]
  constructor
  · intro h a ha
    have hj0 := h j hj
    rw [hother j hij.symm] at hj0
    by_cases hai : a = i
    · subst hai
      have := h a ha
      rw [hrow, hj0] at this
      simpa using this
    · have := h a ha
      rwa [hother a hai] at this
  · intro h a ha
    by_cases hai : a = i
    · subst hai
      rw [hrow, h a ha, h j hj]; simp
    · rw [hother a hai]; exact h a ha

lemma ann_rowAdd (N W i j : ℕ) (hi : i < N) (hj : j < N) (hij : i ≠ j) (M : ℕ → ℕ → F) (e : F) (v : ℕ → F) :
    Ann N W (rowAdd M i j e) v ↔ Ann N W M v :=
  ann_rowComb (· + ·) 1 (fun x y => by simp) N W i j hi hj hij M e v

lemma ann_rowSub (N W i j : ℕ) (hi : i < N) (hj : j < N) (hij : i ≠ j) (M : ℕ → ℕ → F) (e : F) (v : ℕ → F) :
    Ann N W (rowSub M i j e) v ↔ Ann N W M v :=
  ann_rowComb (· - ·) (-1) (fun x y => by simp [sub_eq_add_neg]) N W i j hi hj hij M e v

lemma ann_rowScale_fwd (N W i : ℕ) (M : ℕ → ℕ → F) (u : F) (v : ℕ → F) (h : Ann N W M v) :
    Ann N W (rowScale M i u) v := by
  intro a ha
  by_cases hai : a = i
  · subst hai
    simp only [rowScale, if_true, mul_assoc, ← Finset.mul_sum]
    rw [h a ha]; simp
  · simp only [rowScale, hai, if_false]; exact h a ha

lemma ann_rowScale_bwd (N W i : ℕ) (M : ℕ → ℕ → F) (u : F) (hu : u ≠ 0) (v : ℕ → F)
    (h : Ann N W (rowScale M i u) v) : Ann N W M v := by
  intro a ha
  by_cases hai : a = i
  · subst hai
    have := h a ha
    simp only [rowScale, if_true, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.mp this).resolve_left hu
  · have := h a ha
    simpa only [rowScale, hai, if_false] using this

lemma ann_fixAll (N W c : ℕ) (hc : c < N) (M : ℕ → ℕ → F) (v : ℕ → F) :
    Ann N W (fixAll N c M) v ↔ Ann N W M v := by
  unfold fixAll
  have : ∀ (js : List ℕ), (∀ j ∈ js, c < j ∧ j < N) → ∀ M : ℕ → ℕ → F,
      (Ann N W (js.foldl (fun M j => rowAdd M c j (1 - M c c * (M c c)⁻¹)) M) v ↔ Ann N W M v) := by
    intro js
    induction js with
    | nil => intros; exact Iff.rfl
    | cons j js ih =>
      intro hjs M
      simp only [List.foldl_cons]
      rw [ih (fun j' hj' => hjs j' (by simp [hj'])), ann_rowAdd N W c j hc (hjs j (by simp)).2
        (by have := (hjs j (by simp)).1; omega)]
  exact this _ (fun j hj => by rw [List.mem_range'_1] at hj; omega) M

lemma ann_elimAll (N W c : ℕ) (hc : c < N) (M : ℕ → ℕ → F) (v : ℕ → F) :
    Ann N W (elimAll N c M) v ↔ Ann N W M v := by
  unfold elimAll
  have : ∀ (js : List ℕ), (∀ j ∈ js, j ≠ c ∧ j < N) → ∀ M : ℕ → ℕ → F,
      (Ann N W (js.foldl (fun M i => rowSub M i c (M i c)) M) v ↔ Ann N W M v) := by
    intro js
    induction js with
    | nil => intros; exact Iff.rfl
    | cons j js ih =>
      intro hjs M
      simp only [List.foldl_cons]
      rw [ih (fun j' hj' => hjs j' (by simp [hj'])), ann_rowSub N W j c (hjs j (by simp)).2 hc
        (hjs j (by simp)).1]
  exact this _ (fun j hj => by simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj; omega) M

lemma rowAdd_ne (M : ℕ → ℕ → F) (i j : ℕ) (e : F) (a b : ℕ) (h : a ≠ i) : rowAdd M i j e a b = M a b := by
  simp [rowAdd, rowComb, h]

lemma fixAll_fold (N c : ℕ) :
    ∀ (js : List ℕ), (∀ j ∈ js, c < j ∧ j < N) → ∀ M : ℕ → ℕ → F,
      (∀ a b, a ≠ c → (js.foldl (fun M j => rowAdd M c j (1 - M c c * (M c c)⁻¹)) M) a b = M a b) ∧
      ((js.foldl (fun M j => rowAdd M c j (1 - M c c * (M c c)⁻¹)) M) c c = 0 →
        M c c = 0 ∧ ∀ j ∈ js, M j c = 0) ∧
      (Form N c M → c < N →
        Form N c (js.foldl (fun M j => rowAdd M c j (1 - M c c * (M c c)⁻¹)) M)) := by
  intro js
  induction js with
  | nil => intro _ M; exact ⟨fun _ _ _ => rfl, fun h => ⟨h, by simp⟩, fun h _ => h⟩
  | cons j js ih =>
    intro hjs M
    obtain ⟨hjc, hjN⟩ := hjs j (by simp)
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun j' hj' => hjs j' (by simp [hj'])) (rowAdd M c j (1 - M c c * (M c c)⁻¹))
    simp only [List.foldl_cons]
    refine ⟨fun a b ha => ?_, fun h => ?_, fun hF hcN => ?_⟩
    · rw [ih1 a b ha, rowAdd_ne _ _ _ _ _ _ ha]
    · obtain ⟨h1, h2⟩ := ih2 h
      have hjc' : j ≠ c := by omega
      have e1 : rowAdd M c j (1 - M c c * (M c c)⁻¹) c c = M c c + (1 - M c c * (M c c)⁻¹) * M j c := by
        simp [rowAdd, rowComb]
      rw [e1] at h1
      by_cases hm : M c c = 0
      · rw [hm] at h1
        simp at h1
        refine ⟨hm, fun j' hj' => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hj'
        · exact h1
        · have := h2 j' hj'
          rwa [rowAdd_ne _ _ _ _ _ _ (by have := (hjs j' (by simp [hj'])).1; omega)] at this
      · exfalso
        rw [mul_inv_cancel₀ hm] at h1
        simp at h1
        exact hm h1
    · refine ih3 ?_ hcN
      intro a ha k hk
      by_cases hac : a = c
      · subst hac
        have h1 := hF a ha k hk
        have h2 := hF j hjN k hk
        have hne : a ≠ k := by omega
        have hne2 : j ≠ k := by omega
        simp [rowAdd, rowComb, h1, h2, hne, hne2]
      · rw [rowAdd_ne _ _ _ _ _ _ hac]; exact hF a ha k hk

lemma form_norm (N c : ℕ) (M : ℕ → ℕ → F) (hF : Form N c M) (hc : c < N) (u : F) :
    Form N c (rowScale M c u) := by
  intro a ha k hk
  by_cases hac : a = c
  · subst hac
    have := hF a ha k hk
    have hne : a ≠ k := by omega
    simp [rowScale, this, hne]
  · simp only [rowScale, hac, if_false]; exact hF a ha k hk

lemma elimAll_closed (N c : ℕ) (M : ℕ → ℕ → F) :
    ∀ (l : List ℕ), l.Nodup → c ∉ l → ∀ M : ℕ → ℕ → F, ∀ a b,
      (l.foldl (fun M i => rowSub M i c (M i c)) M) a b = if a ∈ l then M a b - M a c * M c b else M a b := by
  intro l
  induction l with
  | nil => intros; simp
  | cons i l ih =>
    intro hnd hcl M a b
    rw [List.nodup_cons] at hnd
    have hci : c ≠ i := fun h => hcl (by simp [h])
    have hcl' : c ∉ l := fun h => hcl (by simp [h])
    simp only [List.foldl_cons]
    rw [ih hnd.2 hcl']
    have e1 : ∀ a b, rowSub M i c (M i c) a b = if a = i then M i b - M i c * M c b else M a b := by
      intro a b; simp [rowSub, rowComb]
    rw [e1 a b, e1 a c, e1 c b]
    by_cases hai : a = i
    · subst hai
      have : a ∉ l := hnd.1
      simp [this, hci.symm]
    · by_cases hal : a ∈ l
      · simp [hal, hai, hci]
      · simp [hal, hai]

lemma fixAll_props (N c : ℕ) (hc : c < N) (M : ℕ → ℕ → F) :
    (∀ a b, a ≠ c → fixAll N c M a b = M a b) ∧
    (fixAll N c M c c = 0 → M c c = 0 ∧ ∀ j, c < j → j < N → M j c = 0) ∧
    (Form N c M → Form N c (fixAll N c M)) := by
  have := fixAll_fold N c (List.range' (c + 1) (N - c - 1))
    (fun j hj => by rw [List.mem_range'_1] at hj; omega) M
  obtain ⟨h1, h2, h3⟩ := this
  refine ⟨h1, fun h => ?_, fun hF => h3 hF hc⟩
  obtain ⟨h4, h5⟩ := h2 h
  exact ⟨h4, fun j hj hjN => h5 j (by rw [List.mem_range'_1]; omega)⟩

lemma ann_colStep_fwd (N W c : ℕ) (hc : c < N) (M : ℕ → ℕ → F) (v : ℕ → F) (h : Ann N W M v) :
    Ann N W (colStep N c M) v := by
  unfold colStep
  rw [ann_elimAll N W c hc]
  exact ann_rowScale_fwd N W c _ _ v ((ann_fixAll N W c hc M v).2 h)

lemma ann_colStep_bwd (N W c : ℕ) (hc : c < N) (M : ℕ → ℕ → F) (hp : fixAll N c M c c ≠ 0) (v : ℕ → F)
    (h : Ann N W (colStep N c M) v) : Ann N W M v := by
  unfold colStep at h
  rw [ann_elimAll N W c hc] at h
  exact (ann_fixAll N W c hc M v).1 (ann_rowScale_bwd N W c _ _ (inv_ne_zero hp) v h)

lemma colStep_form (N c : ℕ) (hc : c < N) (M : ℕ → ℕ → F) (hF : Form N c M) (hp : fixAll N c M c c ≠ 0) :
    Form N (c + 1) (colStep N c M) := by
  obtain ⟨hf1, -, hf3⟩ := fixAll_props N c hc M
  set M1 := fixAll N c M with hM1
  have hF1 : Form N c M1 := hf3 hF
  set M2 := rowScale M1 c (M1 c c)⁻¹ with hM2
  have hF2 : Form N c M2 := form_norm N c M1 hF1 hc _
  have h2cc : M2 c c = 1 := by simp [hM2, rowScale, inv_mul_cancel₀ hp]
  have h2ne : ∀ a b, a ≠ c → M2 a b = M1 a b := fun a b h => by simp [hM2, rowScale, h]
  have hclosed := elimAll_closed N c M2 ((List.range N).filter (· ≠ c))
    (List.Nodup.filter _ List.nodup_range) (by simp) M2
  intro a ha k hk
  have hcs : colStep N c M = elimAll N c M2 := rfl
  rw [hcs]
  unfold elimAll
  rw [hclosed]
  have hmem : a ∈ (List.range N).filter (· ≠ c) ↔ a ≠ c := by
    simp [List.mem_filter, List.mem_range, ha]
  by_cases hac : a = c
  · subst hac
    simp only [hmem, ne_eq, not_true_eq_false, if_false]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact hF2 a ha k hk
    · subst hk; simp [h2cc]
  · simp only [hmem, ne_eq, hac, not_false_eq_true, if_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · have := hF2 c hc k hk
      have hck : c ≠ k := by omega
      rw [this, if_neg hck, mul_zero, sub_zero]; exact hF2 a ha k hk
    · have hak : a ≠ k := by omega
      rw [hk, h2cc]
      simp [hk] at hak
      simp [hak]

lemma sum_wvec (d r : ℕ) (M : ℕ → ℕ → F) (X : ℕ → ℕ → F) (a l : ℕ) (hl : l < r) :
    ∑ k ∈ range (d + r), M a k * (fun k => if k < d then X k l else if k = d + l then -1 else 0) k =
      ∑ k ∈ range d, M a k * X k l - M a (d + l) := by
  rw [Finset.sum_range_add]
  have h1 : ∑ k ∈ range d, M a k * (if k < d then X k l else if k = d + l then -1 else 0) =
      ∑ k ∈ range d, M a k * X k l := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.mem_range.mp hk]
  have h2 : ∑ x ∈ range r, M a (d + x) * (if d + x < d then X (d + x) l else if d + x = d + l then -1 else 0) =
      - M a (d + l) := by
    have : ∀ x ∈ range r, M a (d + x) * (if d + x < d then X (d + x) l else if d + x = d + l then -1 else 0) =
        if x = l then - M a (d + l) else 0 := by
      intro x _
      by_cases hx : x = l <;> simp [hx]
    rw [Finset.sum_congr rfl this]
    simp [hl]
  rw [h1, h2]; ring

lemma pivot_ne (N W d c : ℕ) (hcd : c < d) (hdN : d ≤ N) (hdW : d ≤ W) (M0 M : ℕ → ℕ → F)
    (hrank : ∀ v : ℕ → F, (∀ a < N, ∑ k ∈ range d, M0 a k * v k = 0) → ∀ k < d, v k = 0)
    (hF : Form N c M) (hBack : ∀ v, Ann N W M v → Ann N W M0 v) : fixAll N c M c c ≠ 0 := by
  intro h0
  have hc : c < N := by omega
  obtain ⟨hf1, hf2, hf3⟩ := fixAll_props N c hc M
  set M1 := fixAll N c M with hM1
  have hF1 : Form N c M1 := hf3 hF
  obtain ⟨-, hz⟩ := hf2 h0
  have hcol : ∀ a, c ≤ a → a < N → M1 a c = 0 := by
    intro a hca haN
    rcases Nat.eq_or_lt_of_le hca with rfl | hlt
    · exact h0
    · rw [hf1 a c (by omega)]; exact hz a hlt haN
  set v : ℕ → F := fun k => (if k = c then 1 else 0) - (if k < c then M1 k c else 0) with hv
  have hAnn1 : Ann N W M1 v := by
    intro a ha
    have e1 : ∑ k ∈ range W, M1 a k * v k =
        ∑ k ∈ range W, M1 a k * (if k = c then 1 else 0) -
          ∑ k ∈ range W, (if k < c then M1 a k * M1 k c else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hv]
      split_ifs <;> ring
    have e2 : ∑ k ∈ range W, M1 a k * (if k = c then (1 : F) else 0) = M1 a c := by
      simp [Finset.mem_range]; intro h; omega
    have e3 : ∑ k ∈ range W, (if k < c then M1 a k * M1 k c else 0) =
        ∑ k ∈ range c, M1 a k * M1 k c := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have e4 : ∑ k ∈ range c, M1 a k * M1 k c = if a < c then M1 a c else 0 := by
      have : ∀ k ∈ range c, M1 a k * M1 k c = if a = k then M1 k c else 0 := by
        intro k hk
        rw [hF1 a ha k (Finset.mem_range.mp hk)]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
      simp [Finset.mem_range]
    rw [e1, e2, e3, e4]
    by_cases hac : a < c
    · simp [hac]
    · simp [hac, hcol a (by omega) ha]
  have hAnn : Ann N W M v := (ann_fixAll N W c hc M v).1 hAnn1
  have hA0 := hBack v hAnn
  have hsupp : ∀ a, ∑ k ∈ range W, M0 a k * v k = ∑ k ∈ range d, M0 a k * v k := by
    intro a
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr hdW) fun k hk hk' => ?_
    have : d ≤ k := by simpa [Finset.mem_range] using hk'
    have h1 : k ≠ c := by omega
    have h2 : ¬ k < c := by omega
    simp [hv, h1, h2]
  have := hrank v (fun a ha => by rw [← hsupp a]; exact hA0 a ha) c hcd
  simp [hv] at this

/-- The matrix-level elimination solves `A X = R` when `A` has trivial kernel. -/
theorem elimSem_correct (N d r : ℕ) (hdN : d ≤ N) (M0 X : ℕ → ℕ → F)
    (hrank : ∀ v : ℕ → F, (∀ a < N, ∑ k ∈ range d, M0 a k * v k = 0) → ∀ k < d, v k = 0)
    (hR : ∀ a < N, ∀ l < r, M0 a (d + l) = ∑ k ∈ range d, M0 a k * X k l) :
    ∀ a < d, ∀ l < r, elimSem N d M0 a (d + l) = X a l := by
  set W := d + r with hW
  set w : ℕ → ℕ → F := fun l k => if k < d then X k l else if k = d + l then -1 else 0 with hw
  have hstep : ∀ c, elimSem N (c + 1) M0 = colStep N c (elimSem N c M0) := by
    intro c
    simp [elimSem, List.range_succ, List.foldl_append]
  have main : ∀ c, c ≤ d → Form N c (elimSem N c M0) ∧
      (∀ v, Ann N W (elimSem N c M0) v → Ann N W M0 v) ∧
      (∀ l < r, Ann N W (elimSem N c M0) (w l)) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨fun a ha k hk => by omega, fun v h => h, fun l hl a ha => ?_⟩
      show ∑ k ∈ range W, M0 a k * w l k = 0
      rw [hw]; simp only
      rw [sum_wvec d r M0 X a l hl, ← hR a ha l hl]; ring
    | succ c ih =>
      intro hc
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hp := pivot_ne N W d c (by omega) hdN (by omega) M0 _ hrank h1 h2
      rw [hstep]
      refine ⟨colStep_form N c (by omega) _ h1 hp, fun v hv => h2 v ?_, fun l hl => ?_⟩
      · exact ann_colStep_bwd N W c (by omega) _ hp v hv
      · exact ann_colStep_fwd N W c (by omega) _ _ (h3 l hl)
  obtain ⟨hF, -, hC⟩ := main d le_rfl
  intro a ha l hl
  have := hC l hl a (by omega)
  have e : ∑ k ∈ range W, elimSem N d M0 a k * w l k =
      ∑ k ∈ range d, elimSem N d M0 a k * X k l - elimSem N d M0 a (d + l) := sum_wvec d r _ X a l hl
  rw [e] at this
  have e2 : ∑ k ∈ range d, elimSem N d M0 a k * X k l = X a l := by
    have : ∀ k ∈ range d, elimSem N d M0 a k * X k l = if a = k then X k l else 0 := by
      intro k hk
      rw [hF a (by omega) k (Finset.mem_range.mp hk)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    simp [ha]
  rw [e2] at this
  exact (sub_eq_zero.mp this).symm

end LegH
