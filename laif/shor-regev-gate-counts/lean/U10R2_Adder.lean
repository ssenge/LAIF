import Mathlib
import U10R0_Iface

/-!
# A two-tape bit adder as an oblivious machine

The state is the carry bit.  Tape 0 holds the first summand in cells `0..n-1`, tape 1 the second;
both heads move right in every step, tape 0 receives the sum bit.  After `n + 1` steps cell `k`
of tape 0 holds bit `k` of the sum.
-/

namespace U10R2
open U10T1 U10R

/-- Bit `k` of the sum of the two `n`-bit numbers in the input. -/
def addFn (n : ℕ) (x : ℕ → Bool) (k : ℕ) : Bool := (natOf x 0 n + natOf x n n).testBit k

/-! ### Bits of natural numbers -/

lemma natOf_succ' (s : ℕ → Bool) (m : ℕ) :
    natOf s 0 (m + 1) = natOf s 0 m + (if s m then 2 ^ m else 0) := by
  simp [natOf, Finset.sum_range_succ]

lemma natOf_lt (s : ℕ → Bool) (m : ℕ) : natOf s 0 m < 2 ^ m := by
  induction m with
  | zero => simp [natOf]
  | succ m ih => rw [natOf_succ', pow_succ]; split_ifs <;> omega

lemma testBit_natOf (s : ℕ → Bool) (m k : ℕ) :
    (natOf s 0 m).testBit k = (decide (k < m) && s k) := by
  induction m with
  | zero => simp [natOf]
  | succ m ih =>
    rw [natOf_succ']
    have hlt := natOf_lt s m
    by_cases hs : s m = true
    · rw [if_pos hs, add_comm]
      rcases lt_trichotomy k m with hk | hk | hk
      · rw [Nat.testBit_two_pow_add_gt hk, ih]
        simp [hk, show k < m + 1 by omega]
      · subst hk
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hs]
      · have : 2 ^ m + natOf s 0 m < 2 ^ k := by
          calc 2 ^ m + natOf s 0 m < 2 ^ m + 2 ^ m := by omega
            _ = 2 ^ (m + 1) := by ring
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        rw [Nat.testBit_lt_two_pow this]
        simp [show ¬ k < m + 1 by omega]
    · have hs' : s m = false := by simpa using hs
      rw [if_neg hs, add_zero, ih]
      by_cases hk : k = m
      · subst hk; simp [hs']
      · by_cases hk2 : k < m
        · simp [hk2, show k < m + 1 by omega]
        · simp [hk2, show ¬ k < m + 1 by omega]

/-! ### The machine -/

/-- Carry of three bits. -/
def maj3 (a b c : Bool) : Bool := (a && b) || (c && xor a b)

/-- Transition: write the sum bit on tape 0, new state is the carry, both heads move right. -/
def addδ (q : Bool) (a : Fin 2 → Bool) : Bool × (Fin 2 → Bool) × (Fin 2 → ℤ) :=
  (maj3 (a 0) (a 1) q, fun i => if i = 0 then xor (xor (a 0) (a 1)) q else a i, fun _ => 1)

/-- The adder machine. -/
def addM : TM 2 Bool Bool where
  q0 := false
  δ := addδ
  δ_move := by intro q a i; simp [addδ]

/-- The adder as a template: input bit `k < n` in cell `k` of tape 0, input bit `n + j` in cell `j`
of tape 1, output bit `k` in cell `k` of tape 0. -/
def addT' : Template 2 Bool Bool where
  M := addM
  Qb := fun _ => false
  blank := false
  enc := id
  dec := id
  enc_inj := Function.injective_id
  inLoc := fun n k => if k < n then (0, (k : ℤ)) else (1, ((k - n : ℕ) : ℤ))
  outLoc := fun _ k => (0, (k : ℤ))
  h0 := fun _ _ => 0
  inLoc_inj := by
    intro n k k' hk hk' h
    by_cases a : k < n <;> by_cases b : k' < n <;> simp [a, b] at h <;> omega

/-- Bit `j` of the first summand. -/
def aBit (n : ℕ) (x : ℕ → Bool) (j : ℕ) : Bool := if j < n then x j else false
/-- Bit `j` of the second summand. -/
def bBit (n : ℕ) (x : ℕ → Bool) (j : ℕ) : Bool := if j < n then x (n + j) else false

/-- Carry into position `t`. -/
def carryF (n : ℕ) (x : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 => maj3 (aBit n x t) (bBit n x t) (carryF n x t)

/-- Sum bit at position `j`. -/
def sBit (n : ℕ) (x : ℕ → Bool) (j : ℕ) : Bool :=
  xor (xor (aBit n x j) (bBit n x j)) (carryF n x j)

/-- First tape of the initial configuration. -/
def tape0init (n : ℕ) (x : ℕ → Bool) (u : ℤ) : Bool := if 0 ≤ u then aBit n x u.toNat else false
/-- Second tape of the initial configuration. -/
def tape1init (n : ℕ) (x : ℕ → Bool) (u : ℤ) : Bool := if 0 ≤ u then bBit n x u.toNat else false

lemma init_tape0 (n : ℕ) (x : ℕ → Bool) (u : ℤ) :
    (addT'.init n x).tape 0 u = tape0init n x u := by
  unfold Template.init
  simp only
  split_ifs with h
  · have hs := Classical.choose_spec h
    generalize Classical.choose h = k at hs
    obtain ⟨hk, hl⟩ := hs
    by_cases a : k < n
    · simp [addT', a] at hl
      subst hl
      simp [addT', tape0init, aBit, a]
    · simp [addT', a] at hl
  · unfold tape0init aBit
    by_cases h0 : 0 ≤ u
    · by_cases hu : u.toNat < n
      · exfalso; apply h
        refine ⟨u.toNat, by omega, ?_⟩
        simp [addT', hu, Int.toNat_of_nonneg h0]
      · simp [h0, hu, addT']
    · simp [h0, addT']

lemma init_tape1 (n : ℕ) (x : ℕ → Bool) (u : ℤ) :
    (addT'.init n x).tape 1 u = tape1init n x u := by
  unfold Template.init
  simp only
  split_ifs with h
  · have hs := Classical.choose_spec h
    generalize Classical.choose h = k at hs
    obtain ⟨hk, hl⟩ := hs
    by_cases a : k < n
    · simp [addT', a] at hl
    · simp [addT', a] at hl
      subst hl
      have : n + (k - n) = k := by omega
      simp [addT', tape1init, bBit, show k - n < n by omega, this]
  · unfold tape1init bBit
    by_cases h0 : 0 ≤ u
    · by_cases hu : u.toNat < n
      · exfalso; apply h
        refine ⟨n + u.toNat, by omega, ?_⟩
        have : ¬ (n + u.toNat < n) := by omega
        simp [addT', this, Int.toNat_of_nonneg h0]
      · simp [h0, hu, addT']
    · simp [h0, addT']

/-- Invariant of the run after `t` steps. -/
structure RunInv (n : ℕ) (x : ℕ → Bool) (t : ℕ) (c : Cfg 2 Bool Bool) : Prop where
  head : ∀ i, c.head i = (t : ℤ)
  q : c.q = carryF n x t
  t1 : ∀ u, c.tape 1 u = tape1init n x u
  t0 : ∀ u, c.tape 0 u = if 0 ≤ u ∧ u < (t : ℤ) then sBit n x u.toNat else tape0init n x u

lemma runInv_step (n : ℕ) (x : ℕ → Bool) (t : ℕ) (c : Cfg 2 Bool Bool) (h : RunInv n x t c) :
    RunInv n x (t + 1) (addM.step c) := by
  have hr0 : c.tape 0 (c.head 0) = aBit n x t := by
    rw [h.head, h.t0]
    simp [tape0init]
  have hr1 : c.tape 1 (c.head 1) = bBit n x t := by
    rw [h.head, h.t1]
    simp [tape1init]
  have hstep : addM.step c = ⟨maj3 (aBit n x t) (bBit n x t) (carryF n x t),
      fun i u => if u = (t : ℤ) then
        (if i = 0 then sBit n x t else c.tape i (t : ℤ)) else c.tape i u, fun _ => (t : ℤ) + 1⟩ := by
    have hr0' : c.tape 0 (t : ℤ) = aBit n x t := by rw [← h.head 0]; exact hr0
    have hr1' : c.tape 1 (t : ℤ) = bBit n x t := by rw [← h.head 1]; exact hr1
    simp only [TM.step, addM, addδ, hr0', hr1', h.q, h.head]
    congr 1
  rw [hstep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; simp
  · simp [carryF]
  · intro u
    by_cases hu : u = (t : ℤ)
    · subst hu; simp [h.t1, tape1init]
    · simp [hu, h.t1]
  · intro u
    by_cases hu : u = (t : ℤ)
    · subst hu; simp
    · simp only [hu, if_false]
      rw [h.t0]
      by_cases h1 : 0 ≤ u ∧ u < (t : ℤ)
      · simp [h1, show u < (t : ℤ) + 1 by omega]
      · have : ¬ (0 ≤ u ∧ u < ((t + 1 : ℕ) : ℤ)) := by push_cast; omega
        rw [if_neg h1, if_neg this]

lemma runInv_all (n : ℕ) (x : ℕ → Bool) (t : ℕ) : RunInv n x t (runCfg addT' n x t) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; simp [runCfg, Template.init, addT']
    · simp [runCfg, Template.init, addT', addM, carryF]
    · intro u; simpa [runCfg] using init_tape1 n x u
    · intro u
      rw [if_neg (by intro h; simp at h; omega)]
      simpa [runCfg] using init_tape0 n x u
  | succ t ih =>
    have : runCfg addT' n x (t + 1) = addM.step (runCfg addT' n x t) := by
      simp only [runCfg, Function.iterate_succ_apply']; rfl
    rw [this]
    exact runInv_step n x t _ ih

lemma natOf_succ_gen (x : ℕ → Bool) (a m : ℕ) :
    natOf x a (m + 1) = natOf x a m + (if x (a + m) then 2 ^ m else 0) := by
  simp [natOf, Finset.sum_range_succ]

lemma sum_inv (n : ℕ) (x : ℕ → Bool) :
    ∀ m ≤ n, natOf x 0 m + natOf x n m =
      natOf (sBit n x) 0 m + (carryF n x m).toNat * 2 ^ m := by
  intro m
  induction m with
  | zero => intro _; simp [natOf, carryF]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have hA : aBit n x m = x m := by simp [aBit, show m < n by omega]
    have hB : bBit n x m = x (n + m) := by simp [bBit, show m < n by omega]
    rw [natOf_succ_gen x 0 m, natOf_succ_gen x n m, natOf_succ' (sBit n x) m]
    simp only [zero_add]
    have hs : sBit n x m = xor (xor (x m) (x (n + m))) (carryF n x m) := by
      simp [sBit, hA, hB]
    have hc : carryF n x (m + 1) = maj3 (x m) (x (n + m)) (carryF n x m) := by
      simp [carryF, hA, hB]
    rw [hs, hc, pow_succ]
    generalize x m = p at *
    generalize x (n + m) = r at *
    generalize carryF n x m = c at *
    generalize (2 : ℕ) ^ m = e at *
    cases p <;> cases r <;> cases c <;> simp [maj3] at ih' ⊢ <;> omega

lemma add_eq_natOf (n : ℕ) (x : ℕ → Bool) :
    natOf x 0 n + natOf x n n = natOf (sBit n x) 0 (n + 1) := by
  rw [sum_inv n x n le_rfl, natOf_succ']
  have : sBit n x n = carryF n x n := by simp [sBit, aBit, bBit]
  rw [this]
  cases carryF n x n <;> simp

lemma addT'_computes (n : ℕ) : Computes addT' addFn n (n + 1) := by
  intro x k hk
  have hI := runInv_all n x (n + 1)
  show (runCfg addT' n x (n + 1)).tape (0 : Fin 2) (k : ℤ) = _
  rw [hI.t0, addFn, add_eq_natOf, testBit_natOf]
  by_cases h1 : k < n + 1
  · have h2 : 0 ≤ (k : ℤ) ∧ (k : ℤ) < ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [if_pos h2]
    simp [h1]
  · have h2 : ¬ (0 ≤ (k : ℤ) ∧ (k : ℤ) < ((n + 1 : ℕ) : ℤ)) := by push_cast; omega
    rw [if_neg h2]
    simp [h1, tape0init, aBit, show ¬ k < n by omega]

lemma addT'_oblivious (n τ : ℕ) : Oblivious addT' n τ := by
  intro x y t _
  funext i
  rw [(runInv_all n x t).head i, (runInv_all n y t).head i]

/-! ### A machine whose head movement depends on the data -/

/-- One-tape transition: the head moves right exactly when the symbol read is `true`. -/
def leakδ (_ : Unit) (a : Fin 1 → Bool) : Unit × (Fin 1 → Bool) × (Fin 1 → ℤ) :=
  ((), a, fun i => if a i then 1 else 0)

/-- The one-tape machine whose head moves right iff the symbol read is `true`. -/
def leakM : TM 1 Unit Bool where
  q0 := ()
  δ := leakδ
  δ_move := by intro q a i; simp only [leakδ]; split_ifs <;> simp

/-- Template of the data dependent machine, input bit `k` in cell `k`. -/
def leakT' : Template 1 Unit Bool where
  M := leakM
  Qb := fun _ => false
  blank := false
  enc := id
  dec := id
  enc_inj := Function.injective_id
  inLoc := fun _ k => (0, (k : ℤ))
  outLoc := fun _ k => (0, (k : ℤ))
  h0 := fun _ _ => 0
  inLoc_inj := by intro n k k' _ _ h; simpa using h

lemma leakT'_init (x : ℕ → Bool) : (leakT'.init 1 x).tape 0 0 = x 0 := by
  have h : ∃ k, k < 2 * 1 ∧ leakT'.inLoc 1 k = (0, (0 : ℤ)) := ⟨0, by norm_num, rfl⟩
  have hs := Classical.choose_spec h
  have h0 : Classical.choose h = 0 := by simpa [leakT'] using hs.2
  simp only [Template.init, dif_pos h, h0]
  rfl

/-- The data dependent machine is not oblivious: after one step the head position depends on the
first input bit. -/
theorem leakT'_not_oblivious : ¬ Oblivious leakT' 1 1 := by
  intro h
  have := congrFun (h (fun _ => true) (fun _ => false) 1 le_rfl) 0
  have e : ∀ x : ℕ → Bool, (runCfg leakT' 1 x 1).head 0 = if x 0 then 1 else 0 := by
    intro x
    have : runCfg leakT' 1 x 1 = leakM.step (leakT'.init 1 x) := by simp [runCfg]; rfl
    rw [this]
    have hh : (leakT'.init 1 x).head 0 = 0 := rfl
    simp [TM.step, leakM, leakδ, hh, leakT'_init]
  rw [e, e] at this
  simp at this

end U10R2
