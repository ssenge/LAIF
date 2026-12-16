import Mathlib
import LegHCore

/-! # Classical post-processing of Theorems 1 and 2 as counted programs

Registers are pairs of naturals.  Inputs sit in the rows `0` to `3`.

* `halfProg`: from `t` in `(0, 0)` computes `s = t / 2` in `(1, 2)` (three operations).
* `quadTestBlocks k`: for `k` test points `x_i` in `(2, i)` with oracle values `y_i` in `(3, i)`, the monic quadratic
  `(x + s)^2 - D` (with `s` in `(1, 2)` and the candidate constant term `D` in `(0, 1)`) is evaluated and its
  Legendre symbol is compared with `y_i`: the register `(6, i)` holds `χ((x_i + s)^2 - D) - y_i` (five operations
  per point).  The candidate is confirmed when all these registers are zero.
* `nestedBlocks d k`: the same confirmation of `h(x) - D` for a polynomial `h` of degree `d` with coefficients in
  `(0, j)`, evaluated by nested evaluation (`2 d + 3` operations per point).
-/

open Finset

namespace LegH

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `s = t / 2`. -/
def halfProg : Prog F := [⟨(1, 0), .const 2⟩, ⟨(1, 1), .inv (1, 0)⟩, ⟨(1, 2), .mul (1, 1) (0, 0)⟩]

theorem halfProg_value (r : Reg → F) : run (halfProg (F := F)) r (1, 2) = (r (0, 0)) * (2 : F)⁻¹ := by
  simp [halfProg, run, Instr.exec, Op.eval, Function.update_of_ne, mul_comm]

/-- If the characteristic is not two, `s = t / 2` satisfies `2 s = t`. -/
theorem halfProg_correct (h2 : (2 : F) ≠ 0) (r : Reg → F) :
    2 * run (halfProg (F := F)) r (1, 2) = r (0, 0) := by
  rw [halfProg_value]; field_simp

@[simp] theorem cost_halfProg : cost (halfProg (F := F)) = 3 := rfl

/-- One test point of the monic quadratic. -/
def quadTestBlock (i : ℕ) : Prog F :=
  [⟨(4, i), .add (2, i) (1, 2)⟩, ⟨(5, i), .mul (4, i) (4, i)⟩, ⟨(7, i), .sub (5, i) (0, 1)⟩,
    ⟨(8, i), .leg (7, i)⟩, ⟨(6, i), .sub (8, i) (3, i)⟩]

/-- The test of `k` points. -/
def quadTestBlocks (k : ℕ) : Prog F := (List.range k).flatMap quadTestBlock

@[simp] theorem cost_quadTestBlocks (k : ℕ) : cost (quadTestBlocks (F := F) k) = 5 * k := by
  have : ∀ i, (quadTestBlock (F := F) i).length = 5 := fun i => rfl
  simp [quadTestBlocks, cost, List.length_flatMap, this, List.sum_replicate, mul_comm]

theorem quadTest_correct (k : ℕ) (r : Reg → F) (i : ℕ) (hi : i < k) :
    run (quadTestBlocks (F := F) k) r (6, i) =
      legVal ((r (2, i) + r (1, 2)) ^ 2 - r (0, 1)) - r (3, i) := by
  have hloop : ∀ (is : List ℕ), is.Nodup → ∀ r : Reg → F, ∀ i ∈ is,
      run (is.flatMap (quadTestBlock (F := F))) r (6, i) =
        legVal ((r (2, i) + r (1, 2)) ^ 2 - r (0, 1)) - r (3, i) := by
    intro is
    induction is with
    | nil => intro _ r i hi; simp at hi
    | cons j is ih =>
      intro hnd r i hi
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, run_append]
      have hpres : ∀ q : Reg, q.1 < 4 → run (quadTestBlock (F := F) j) r q = r q := by
        intro q hq
        apply run_eq_of_ne
        intro x hx
        simp only [quadTestBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> intro h <;> rw [← h] at hq <;> simp at hq
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [run_eq_of_ne]
        · simp [quadTestBlock, run, Instr.exec, Op.eval, Function.update_of_ne, sq]
        · intro x hx h
          simp only [List.mem_flatMap] at hx
          obtain ⟨j', hj', hx⟩ := hx
          have hj'i : j' ≠ i := fun e => hnd.1 (e ▸ hj')
          simp only [quadTestBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp at h <;> exact hj'i h
      · rw [ih hnd.2 _ i hi, hpres, hpres, hpres, hpres]
        all_goals simp
  exact hloop (List.range k) List.nodup_range r i (List.mem_range.mpr hi)

/-- The post-processing of Theorem 2: halve `t`, then test `k` points. -/
def thm2Post (k : ℕ) : Prog F := halfProg ++ quadTestBlocks k

/-- Cost of the post-processing of Theorem 2: `3 + 5 k` field operations. -/
@[simp] theorem cost_thm2Post (k : ℕ) : cost (thm2Post (F := F) k) = 3 + 5 * k := by
  simp [thm2Post]

/-- The post-processing of Theorem 2 computes the test values for `s = t / 2`. -/
theorem thm2Post_correct (k : ℕ) (r : Reg → F) (i : ℕ) (hi : i < k) :
    run (thm2Post (F := F) k) r (6, i) =
      legVal ((r (2, i) + r (0, 0) * (2 : F)⁻¹) ^ 2 - r (0, 1)) - r (3, i) := by
  unfold thm2Post
  rw [run_append, quadTest_correct k _ i hi]
  have hp : ∀ q : Reg, q.1 = 2 ∨ q.1 = 0 ∨ q.1 = 3 → run (halfProg (F := F)) r q = r q := by
    intro q hq
    apply run_eq_of_ne
    intro x hx
    simp only [halfProg, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> intro h <;> rw [← h] at hq <;> simp at hq
  rw [halfProg_value, hp (2, i) (by simp), hp (0, 1) (by simp), hp (3, i) (by simp)]

/-! ### Confirmation of a candidate constant term for a polynomial of degree `d` (Theorem 1) -/

/-- Blocks indexed by distinct points compute, in the register `(6, i)`, a value `Φ i r` that depends only on
the rows `< 4`. -/
lemma points_loop (blk : ℕ → Prog F) (Φ : ℕ → (Reg → F) → F)
    (hdst : ∀ i, ∀ x ∈ blk i, x.dst.2 = i ∧ 4 ≤ x.dst.1)
    (hval : ∀ i r, run (blk i) r (6, i) = Φ i r)
    (hΦ : ∀ i (r r' : Reg → F), (∀ q : Reg, q.1 < 4 → r q = r' q) → Φ i r = Φ i r') :
    ∀ (is : List ℕ), is.Nodup → ∀ (r : Reg → F), ∀ i ∈ is, run (is.flatMap blk) r (6, i) = Φ i r := by
  intro is
  induction is with
  | nil => intro _ r i hi; simp at hi
  | cons j is ih =>
    intro hnd r i hi
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, run_append]
    rcases List.mem_cons.mp hi with hij | hi
    · subst hij
      rw [run_eq_of_ne, hval]
      intro x hx h
      obtain ⟨j', hj', hx⟩ := List.mem_flatMap.mp hx
      have h2 := (hdst j' x hx).1
      rw [h] at h2
      exact hnd.1 (by simpa [← h2] using hj')
    · rw [ih hnd.2 _ i hi]
      refine hΦ i _ _ fun q hq => ?_
      rw [run_eq_of_ne]
      intro x hx h
      have := (hdst j x hx).2
      rw [h] at this; omega

/-- One Nested step: `A_j = A_{j+1} x + c_j` with `j = d - 1 - t`; `A_d` is the register `(0, d)` itself. -/
def nestedStep (d i t : ℕ) : Prog F :=
  [⟨(10 + d + (d - 1 - t), i), .mul (if d - t = d then (0, d) else (10 + (d - t), i)) (2, i)⟩,
    ⟨(10 + (d - 1 - t), i), .add (10 + d + (d - 1 - t), i) (0, d - 1 - t)⟩]

/-- The test of one point for `h(x) - D`, `h` of degree `d` with coefficients in `(0, j)`. -/
def nestedBlock (d i : ℕ) : Prog F :=
  (List.range d).flatMap (nestedStep d i) ++
    [⟨(7, i), .sub (if d - d = d then (0, d) else (10 + (d - d), i)) (1, 0)⟩, ⟨(8, i), .leg (7, i)⟩,
      ⟨(6, i), .sub (8, i) (3, i)⟩]

/-- The test of `k` points. -/
def nestedBlocks (d k : ℕ) : Prog F := (List.range k).flatMap (nestedBlock d)

lemma cost_nestedBlock (d i : ℕ) : cost (nestedBlock (F := F) d i) = 2 * d + 3 := by
  have : ∀ t, (nestedStep (F := F) d i t).length = 2 := fun t => rfl
  simp [nestedBlock, cost, List.length_flatMap, this, List.sum_replicate]
  ring

/-- Cost of the confirmation of Theorem 1 for `k` points: `k (2 d + 3)` operations. -/
theorem cost_nestedBlocks (d k : ℕ) : cost (nestedBlocks (F := F) d k) = k * (2 * d + 3) := by
  have : ∀ i, (nestedBlock (F := F) d i).length = 2 * d + 3 := fun i => cost_nestedBlock d i
  simp [nestedBlocks, cost, List.length_flatMap, this, List.sum_replicate]

lemma nestedBlock_dst (d i : ℕ) : ∀ x ∈ nestedBlock (F := F) d i, x.dst.2 = i ∧ 4 ≤ x.dst.1 := by
  intro x hx
  simp only [nestedBlock, List.mem_append, List.mem_flatMap, List.mem_range, nestedStep, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨t, -, rfl | rfl⟩ | rfl | rfl | rfl <;> simp <;> omega

lemma nested_steps (d i : ℕ) (r : Reg → F) :
    ∀ t, t ≤ d →
      run ((List.range t).flatMap (nestedStep d i)) r (if d - t = d then (0, d) else (10 + (d - t), i)) =
        ∑ u ∈ range (t + 1), r (0, d - t + u) * r (2, i) ^ u := by
  have hpres : ∀ t q, q.1 < 4 → run ((List.range t).flatMap (nestedStep (F := F) d i)) r q = r q := by
    intro t q hq
    apply run_eq_of_ne
    intro x hx
    obtain ⟨t', -, hx⟩ := List.mem_flatMap.mp hx
    simp only [nestedStep, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> intro h <;> rw [← h] at hq <;> simp at hq <;> omega
  intro t
  induction t with
  | zero =>
    intro _
    simp
  | succ t ih =>
    intro ht
    rw [List.range_succ, List.flatMap_append, run_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ih' := ih (by omega)
    set r1 := run ((List.range t).flatMap (nestedStep (F := F) d i)) r with hr1
    have hx : r1 (2, i) = r (2, i) := hpres t _ (by simp)
    have hc : r1 (0, d - 1 - t) = r (0, d - 1 - t) := hpres t _ (by simp)
    have hd : t < d := by omega
    have hpos : d - (t + 1) = d - 1 - t := by omega
    have hne : d - (t + 1) ≠ d := by omega
    have hne' : ¬ (d - (t + 1) = d) := hne
    rw [if_neg hne', hpos]
    have hAT : (10 + (d - 1 - t), i) ≠ (10 + d + (d - 1 - t), i) := by
      intro h; simp at h; omega
    have h0T : ((0 : ℕ), d - 1 - t) ≠ (10 + d + (d - 1 - t), i) := by
      intro h; have := congrArg Prod.fst h; simp at this; omega
    have e : run (nestedStep (F := F) d i t) r1 (10 + (d - 1 - t), i) =
        r1 (if d - t = d then (0, d) else (10 + (d - t), i)) * r1 (2, i) + r1 (0, d - 1 - t) := by
      simp only [nestedStep, run, List.foldl_cons, List.foldl_nil, Instr.exec, Op.eval]
      rw [Function.update_of_ne h0T]
      simp
    rw [e, ih', hx, hc, Finset.sum_range_succ' _ (t + 1), Finset.sum_mul]
    have : ∀ u ∈ range (t + 1), r (0, d - t + u) * r (2, i) ^ u * r (2, i) =
        r (0, d - (t + 1) + (u + 1)) * r (2, i) ^ (u + 1) := by
      intro u _
      rw [pow_succ]
      have : d - (t + 1) + (u + 1) = d - t + u := by omega
      rw [this]; ring
    rw [Finset.sum_congr rfl this]
    simp [hpos]

lemma nested_pres (d i : ℕ) (r : Reg → F) (q : Reg) (hq : q.1 < 4) :
    run ((List.range d).flatMap (nestedStep (F := F) d i)) r q = r q := by
  apply run_eq_of_ne
  intro x hx
  obtain ⟨t', -, hx⟩ := List.mem_flatMap.mp hx
  simp only [nestedStep, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> intro h <;> rw [← h] at hq <;> simp at hq <;> omega

theorem nestedBlock_value (d i : ℕ) (r : Reg → F) :
    run (nestedBlock (F := F) d i) r (6, i) =
      legVal (∑ t ∈ range (d + 1), r (0, t) * r (2, i) ^ t - r (1, 0)) - r (3, i) := by
  unfold nestedBlock
  rw [run_append]
  have h1 := nested_steps d i r d le_rfl
  set r1 := run ((List.range d).flatMap (nestedStep (F := F) d i)) r with hr1
  have h31 : r1 (3, i) = r (3, i) := nested_pres d i r _ (by simp)
  have h10 : r1 (1, 0) = r (1, 0) := nested_pres d i r _ (by simp)
  have hA : r1 (if 0 = d then (0, d) else (10, i)) =
      ∑ t ∈ range (d + 1), r (0, t) * r (2, i) ^ t := by
    simpa using h1
  simp [run, Instr.exec, Op.eval, Function.update_of_ne, h31, h10, hA]

/-- The confirmation of Theorem 1 for `k` points computes, for each point, the difference between the Legendre
symbol of `h(x_i) - D` and the oracle value. -/
theorem nestedBlocks_correct (d k : ℕ) (r : Reg → F) (i : ℕ) (hi : i < k) :
    run (nestedBlocks (F := F) d k) r (6, i) =
      legVal (∑ t ∈ range (d + 1), r (0, t) * r (2, i) ^ t - r (1, 0)) - r (3, i) := by
  unfold nestedBlocks
  refine points_loop (nestedBlock d)
    (fun i r => legVal (∑ t ∈ range (d + 1), r (0, t) * r (2, i) ^ t - r (1, 0)) - r (3, i))
    (nestedBlock_dst d) (fun i r => nestedBlock_value d i r) ?_ (List.range k) List.nodup_range r i
    (List.mem_range.mpr hi)
  intro i r r' h
  simp only [h (0, _) (by simp), h (2, i) (by simp), h (1, 0) (by simp), h (3, i) (by simp)]

end LegH
