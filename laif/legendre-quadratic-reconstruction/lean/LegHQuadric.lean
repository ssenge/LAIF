import Mathlib
import LegHCore
import LegHSolve

/-! # Classical post-processing of Theorem 3 as a counted program

Input of the post-processing: `N` samples `(w_i, k_i)` with `w_i` in the register `(B0, i)` and the coordinates
`k_{i,a}` of `k_i ∈ F^n` in `(B0 + 1 + a, i)`, where `B0 = N + 10`, and the classical answer `y0 = χ(f(-s))`.
Each sample satisfies `(w + k·s)^2 = kᵀ B k`, that is the linear equation
`2 w (k·s) + kᵀ M k = - w^2` in the unknowns `s` and `M = s sᵀ - B`.  The unknowns are the `n` coordinates of
`s` followed by the entries `M_{ab}`, `a ≤ b`, in the order of `pairs n`; there are `d = n + |pairs n|` of them.

The program has five stages.
1. build the `N × (d + 1)` array of the equations (`rowsProg`);
2. solve it by `elimProg N d 1` (`LegHSolve.elimProg_solves`);
3. assemble `B = s sᵀ - M` and the identity next to it (`assembleProg`);
4. invert `B` by `elimProg n n n` on the relocated array;
5. compute `χ(D) = χ(-1) y0`.

All stages are straight lines of unit-cost operations; the cost bound is a polynomial in `n`, `N`.
-/

open Finset

namespace LegH

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The index pairs `(a, b)`, `a ≤ b < n`, in lexicographic order. -/
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun a => (List.range' a (n - a)).map fun b => (a, b)

/-- Number of the unknown matrix entries. -/
def npairs (n : ℕ) : ℕ := (pairs n).length

lemma npairs_le (n : ℕ) : npairs n ≤ n * n := by
  unfold npairs pairs
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range']
  calc (List.map (fun a => n - a) (List.range n)).sum
      ≤ (List.map (fun _ => n) (List.range n)).sum := by
        apply List.sum_le_sum
        intro x hx
        exact Nat.sub_le _ _
    _ = n * n := by simp

/-- Number of unknowns: `s` and the entries `M_{ab}`, `a ≤ b`. -/
def dimU (n : ℕ) : ℕ := n + npairs n

/-! ### Layout of the registers -/

/-- First row of the bank of inputs. -/
def B0 (N : ℕ) : ℕ := N + 10
/-- The row `w_i`. -/
def wReg (N i : ℕ) : Reg := (B0 N, i)
/-- The coordinate `k_{i,a}`. -/
def kReg (N a i : ℕ) : Reg := (B0 N + 1 + a, i)
/-- `2 w_i`. -/
def w2Reg (N n i : ℕ) : Reg := (B0 N + 1 + n, i)
/-- `2 k_{i,a}`. -/
def k2Reg (N n a i : ℕ) : Reg := (B0 N + 2 + n + a, i)
/-- `w_i^2`. -/
def sqReg (N n i : ℕ) : Reg := (B0 N + 2 + 2 * n, i)
/-- The register holding zero. -/
def zReg (N n : ℕ) : Reg := (B0 N + 3 + 2 * n, 0)
/-- The register holding the classical answer `y0 = χ(f(-s))`. -/
def yReg (N n : ℕ) : Reg := (B0 N + 4 + 2 * n, 0)
/-- Row offset of the second array. -/
def off (N n : ℕ) : ℕ := N + 20 + 2 * n

/-- The operation producing the coefficient of `M_{ab}` for the `j`-th pair in the row of sample `i`. -/
def pairOp (N n i j : ℕ) : Op F :=
  if ((pairs n).getD j (0, 0)).1 = ((pairs n).getD j (0, 0)).2 then
    .mul (kReg N ((pairs n).getD j (0, 0)).1 i) (kReg N ((pairs n).getD j (0, 0)).1 i)
  else .mul (kReg N ((pairs n).getD j (0, 0)).1 i) (k2Reg N n ((pairs n).getD j (0, 0)).2 i)

/-- The row of the linear system for sample `i`. -/
def sampleBlock (N n i : ℕ) : Prog F :=
  [⟨w2Reg N n i, .add (wReg N i) (wReg N i)⟩] ++
  (List.range n).flatMap (fun a => [⟨k2Reg N n a i, .add (kReg N a i) (kReg N a i)⟩]) ++
  [⟨sqReg N n i, .mul (wReg N i) (wReg N i)⟩] ++
  (List.range n).flatMap (fun c => [⟨(i, c), .mul (w2Reg N n i) (kReg N c i)⟩]) ++
  (List.range (npairs n)).flatMap (fun j => [⟨(i, n + j), pairOp N n i j⟩]) ++
  [⟨(i, dimU n), .sub (zReg N n) (sqReg N n i)⟩]

/-- Stage 1: the array of the equations. -/
def rowsProg (N n : ℕ) : Prog F :=
  ⟨zReg N n, .const 0⟩ :: (List.range N).flatMap (sampleBlock N n)

lemma cost_sampleBlock (N n i : ℕ) : cost (sampleBlock (F := F) N n i) = 2 * n + npairs n + 3 := by
  simp [sampleBlock, cost, List.length_flatMap, dimU]
  ring

lemma cost_rowsProg (N n : ℕ) : cost (rowsProg (F := F) N n) = 1 + N * (2 * n + npairs n + 3) := by
  have : ∀ i, (sampleBlock (F := F) N n i).length = 2 * n + npairs n + 3 := fun i => cost_sampleBlock N n i
  simp [rowsProg, cost, List.length_flatMap, this, List.sum_replicate]
  ring

/-- Rename the registers of an operation by a map. -/
def Op.map (σ : Reg → Reg) : Op F → Op F
  | .const c => .const c
  | .add i j => .add (σ i) (σ j)
  | .sub i j => .sub (σ i) (σ j)
  | .mul i j => .mul (σ i) (σ j)
  | .inv i => .inv (σ i)
  | .leg i => .leg (σ i)

/-- Rename the registers of an instruction. -/
def Instr.map (σ : Reg → Reg) (x : Instr F) : Instr F := ⟨σ x.dst, x.op.map σ⟩

/-- Rename the registers of a program; the cost is unchanged. -/
def renameProg (σ : Reg → Reg) (P : Prog F) : Prog F := List.map (Instr.map σ) P

@[simp] lemma cost_renameProg (σ : Reg → Reg) (P : Prog F) : cost (renameProg σ P) = cost P := by
  simp [renameProg, cost]

/-- The shift of rows by `δ`. -/
def shiftRows (δ : ℕ) (q : Reg) : Reg := (q.1 + δ, q.2)

/-- Stage 3: the matrix `B = s sᵀ - M` and the identity, written to the relocated array. -/
def pairBlock (N n j : ℕ) : Prog F :=
  [⟨(off N n - 2, j), .mul (((pairs n).getD j (0, 0)).1, dimU n) (((pairs n).getD j (0, 0)).2, dimU n)⟩,
    ⟨(off N n + ((pairs n).getD j (0, 0)).1, ((pairs n).getD j (0, 0)).2),
      .sub (off N n - 2, j) (n + j, dimU n)⟩,
    ⟨(off N n + ((pairs n).getD j (0, 0)).2, ((pairs n).getD j (0, 0)).1),
      .sub (off N n - 2, j) (n + j, dimU n)⟩]

/-- Stage 3. -/
def assembleProg (N n : ℕ) : Prog F :=
  (List.range (npairs n)).flatMap (pairBlock N n) ++
  (List.range n).flatMap fun a => (List.range n).map fun b =>
    (⟨(off N n + a, n + b), .const (if a = b then 1 else 0)⟩ : Instr F)

lemma cost_assembleProg (N n : ℕ) : cost (assembleProg (F := F) N n) = 3 * npairs n + n * n := by
  simp [assembleProg, cost, List.length_flatMap, pairBlock, List.sum_replicate]
  ring

/-- Stage 5: `χ(D) = χ(-1) y0`, in the register `(off + n + 1, 2)`. -/
def chiProg (N n : ℕ) : Prog F :=
  [⟨(off N n + n + 1, 0), .const (-1)⟩, ⟨(off N n + n + 1, 1), .leg (off N n + n + 1, 0)⟩,
    ⟨(off N n + n + 1, 2), .mul (off N n + n + 1, 1) (yReg N n)⟩]

/-- The classical post-processing of Theorem 3 for `N` samples in dimension `n`. -/
def thm3Post (N n : ℕ) : Prog F :=
  rowsProg N n ++ elimProg N (dimU n) 1 ++ assembleProg N n ++
    renameProg (shiftRows (off N n)) (elimProg n n n) ++ chiProg N n

/-- **Cost of the post-processing of Theorem 3**, exact in terms of the stage costs. -/
theorem cost_thm3Post_le (N n : ℕ) :
    cost (thm3Post (F := F) N n) ≤
      (1 + N * (2 * n + npairs n + 3)) +
      (1 + dimU n * (N * (5 + 4 * (dimU n + 1)) + 1 + (dimU n + 1))) +
      (3 * npairs n + n * n) +
      (1 + n * (n * (5 + 4 * (n + n)) + 1 + (n + n))) + 3 := by
  have h1 := cost_elimProg (F := F) N (dimU n) 1
  have h2 := cost_elimProg (F := F) n n n
  simp only [thm3Post, cost_append, cost_renameProg, cost_rowsProg, cost_assembleProg]
  have : cost (chiProg (F := F) N n) = 3 := rfl
  omega

set_option maxHeartbeats 800000 in
/-- **Polynomial bound of the post-processing of Theorem 3.**  With `N ≤ 8 d + 16 ℓ` samples (`d` the number of
unknowns, `ℓ ≥ ln (1/δ)`), the post-processing uses at most `2000 (n + 1)^6 (ℓ + 1)` field operations and
Legendre symbols. -/
theorem thm3Post_cost_poly (N n ℓ : ℕ) (hN : N ≤ 8 * dimU n + 16 * ℓ) :
    cost (thm3Post (F := F) N n) ≤ 2000 * (n + 1) ^ 6 * (ℓ + 1) := by
  refine (cost_thm3Post_le N n).trans ?_
  set u := n + 1 with hu
  set v := ℓ + 1 with hv
  have hu1 : 1 ≤ u := by omega
  have hv1 : 1 ≤ v := by omega
  have hnu : n ≤ u := by omega
  have hnp : npairs n ≤ u ^ 2 := by
    have := npairs_le n
    nlinarith
  have hd : dimU n ≤ 2 * u ^ 2 := by
    unfold dimU; nlinarith
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have hu3 : u ^ 2 ≤ u ^ 3 := by nlinarith [pow_pos (show 0 < u by omega) 2]
  have hu4 : u ^ 3 ≤ u ^ 4 := by nlinarith [pow_pos (show 0 < u by omega) 3]
  have hu5 : u ^ 4 ≤ u ^ 5 := by nlinarith [pow_pos (show 0 < u by omega) 4]
  have hu6 : u ^ 5 ≤ u ^ 6 := by nlinarith [pow_pos (show 0 < u by omega) 5]
  have hN' : N ≤ 32 * u ^ 2 * v := by
    have : 16 * ℓ ≤ 16 * v := by omega
    nlinarith [Nat.mul_le_mul_left (u ^ 2) hv1, pow_pos (show 0 < u by omega) 2]
  set d := dimU n with hdd
  have hA : N * (2 * n + npairs n + 3) ≤ 32 * u ^ 2 * v * (6 * u ^ 2) := by
    apply Nat.mul_le_mul hN'
    nlinarith
  have hB : d * (N * (5 + 4 * (d + 1)) + 1 + (d + 1)) ≤ 2 * u ^ 2 * (32 * u ^ 2 * v * (17 * u ^ 2) + 4 * u ^ 4 * v) := by
    apply Nat.mul_le_mul hd
    have e1 : N * (5 + 4 * (d + 1)) ≤ 32 * u ^ 2 * v * (17 * u ^ 2) := by
      apply Nat.mul_le_mul hN'; nlinarith
    have e2 : 1 + (d + 1) ≤ 4 * u ^ 4 * v := by
      have : u ^ 4 * 1 ≤ u ^ 4 * v := Nat.mul_le_mul_left _ hv1
      nlinarith
    omega
  have hC : 3 * npairs n + n * n ≤ 4 * u ^ 2 := by nlinarith
  have hD : n * (n * (5 + 4 * (n + n)) + 1 + (n + n)) ≤ 16 * u ^ 3 := by
    have h1 : n * (n * (5 + 4 * (n + n)) + 1 + (n + n)) ≤ u * (u * (5 + 4 * (u + u)) + 1 + (u + u)) := by
      gcongr
    have h2 : u * (u * (5 + 4 * (u + u)) + 1 + (u + u)) = 8 * u ^ 3 + 7 * u ^ 2 + u := by ring
    have h3 : u ≤ u ^ 3 := hu2.trans hu3
    omega
  have hv6 : u ^ 6 * 1 ≤ u ^ 6 * v := Nat.mul_le_mul_left _ hv1
  have k4 : u ^ 4 * v ≤ u ^ 6 * v := Nat.mul_le_mul_right _ (by
    calc u ^ 4 ≤ u ^ 5 := hu5
      _ ≤ u ^ 6 := hu6)
  have k2 : u ^ 2 ≤ u ^ 6 * v := by
    calc u ^ 2 ≤ u ^ 6 := hu3.trans (hu4.trans (hu5.trans hu6))
      _ = u ^ 6 * 1 := by ring
      _ ≤ u ^ 6 * v := hv6
  have k3 : u ^ 3 ≤ u ^ 6 * v := by
    calc u ^ 3 ≤ u ^ 6 := hu4.trans (hu5.trans hu6)
      _ = u ^ 6 * 1 := by ring
      _ ≤ u ^ 6 * v := hv6
  have k0 : 1 ≤ u ^ 6 * v := by
    calc 1 ≤ u ^ 6 := Nat.one_le_pow _ _ (by omega)
      _ = u ^ 6 * 1 := by ring
      _ ≤ u ^ 6 * v := hv6
  have a1 : 32 * u ^ 2 * v * (6 * u ^ 2) = 192 * (u ^ 4 * v) := by ring
  have a2 : 2 * u ^ 2 * (32 * u ^ 2 * v * (17 * u ^ 2) + 4 * u ^ 4 * v) = 1096 * (u ^ 6 * v) := by ring
  rw [a1] at hA
  rw [a2] at hB
  have e : 2000 * u ^ 6 * v = 2000 * (u ^ 6 * v) := by ring
  rw [e]
  omega

lemma legVal_mul (a b : F) : legVal (a * b) = legVal a * legVal b := by
  unfold legVal
  rw [map_mul, Int.cast_mul]

/-- The last stage computes `χ(-1) y0`; if `y0 = χ(-D)` this is `χ(D)`. -/
theorem chiProg_value (N n : ℕ) (r : Reg → F) :
    run (chiProg N n) r (off N n + n + 1, 2) = legVal (-1) * r (yReg N n) := by
  have h : (off N n + n + 1, 1) ≠ yReg N n := by
    intro h; have := congrArg Prod.fst h; simp [off, yReg, B0] at this; omega
  have h2 : (off N n + n + 1, 2) ≠ (off N n + n + 1, 1) := by simp
  have h3 : (off N n + n + 1, 2) ≠ (off N n + n + 1, 0) := by simp
  have h4 : yReg N n ≠ (off N n + n + 1, 0) := by
    intro h; have := congrArg Prod.fst h; simp [off, yReg, B0] at this; omega
  simp only [chiProg, run, List.foldl_cons, List.foldl_nil, Instr.exec, Op.eval]
  simp [Function.update_of_ne h.symm, Function.update_of_ne h4]

/-- With the classical answer `y0 = χ(-D)`, the register holds `χ(D)`. -/
theorem chiProg_char (N n : ℕ) (r : Reg → F) (D : F) (hy : r (yReg N n) = legVal (-D)) :
    run (chiProg N n) r (off N n + n + 1, 2) = legVal D := by
  rw [chiProg_value, hy, ← legVal_mul]
  congr 1; ring

end LegH
