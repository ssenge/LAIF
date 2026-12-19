import Mathlib
import U10R0_Iface

/-!
# Two small machines: the bit adder and a machine whose head positions depend on the input
-/

namespace U10R1
open U10T1 U10R

section Generic
variable {d : ℕ} {Q Γ : Type}

lemma runCfg_succ (T : Template d Q Γ) (n : ℕ) (x : ℕ → Bool) (t : ℕ) :
    runCfg T n x (t + 1) = T.M.step (runCfg T n x t) := by
  simp only [runCfg, Function.iterate_succ_apply']

lemma runCfg_zero (T : Template d Q Γ) (n : ℕ) (x : ℕ → Bool) : runCfg T n x 0 = T.init n x := rfl

/-- The input symbols sit at their input locations. -/
lemma init_tape_in (T : Template d Q Γ) (n : ℕ) (x : ℕ → Bool) {k : ℕ} (hk : k < 2 * n) :
    (T.init n x).tape (T.inLoc n k).1 (T.inLoc n k).2 = T.enc (x k) := by
  have h : ∃ k', k' < 2 * n ∧ T.inLoc n k' = ((T.inLoc n k).1, (T.inLoc n k).2) := ⟨k, hk, rfl⟩
  simp only [Template.init, dif_pos h]
  have := Classical.choose_spec h
  rw [T.inLoc_inj n _ _ this.1 hk this.2]

/-- Cells that are not input locations are blank. -/
lemma init_tape_blank (T : Template d Q Γ) (n : ℕ) (x : ℕ → Bool) {i : Fin d} {u : ℤ}
    (h : ∀ k, k < 2 * n → T.inLoc n k ≠ (i, u)) : (T.init n x).tape i u = T.blank := by
  have h' : ¬ ∃ k', k' < 2 * n ∧ T.inLoc n k' = (i, u) := fun ⟨k, hk, e⟩ => h k hk e
  simp only [Template.init, dif_neg h']

end Generic

/-! ### The bit adder -/

/-- Transition of the adder: the state is the carry; tape 0 receives the sum bit, tape 1 is kept. -/
def addδ (q : Bool) (a : Fin 2 → Bool) : Bool × (Fin 2 → Bool) × (Fin 2 → ℤ) :=
  (((q && a 0) || (q && a 1) || (a 0 && a 1)),
    fun i => if i = 0 then xor (xor q (a 0)) (a 1) else a i, fun _ => 1)

/-- The adder machine: two tapes, both heads move right in every step. -/
def addM : TM 2 Bool Bool := ⟨false, addδ, by intro q a i; simp [addδ]⟩

/-- The 2-tape bit adder.  The first number is on tape 0 (cells `0..n-1`), the second on tape 1
(cells `0..n-1`); the state is the carry and the sum is written on tape 0. -/
def addT : Template 2 Bool Bool where
  M := addM
  Qb := fun _ => false
  blank := false
  enc := id
  dec := id
  enc_inj := Function.injective_id
  inLoc := fun n k => if k < n then (0, (k : ℤ)) else (1, (k : ℤ) - n)
  outLoc := fun _ k => (0, (k : ℤ))
  h0 := fun _ _ => 0
  inLoc_inj := by
    intro n k k' _ _ h
    by_cases h1 : k < n <;> by_cases h2 : k' < n <;> simp [h1, h2, Prod.ext_iff] at h <;> omega

lemma addT_head (n : ℕ) (x : ℕ → Bool) (t : ℕ) :
    (runCfg addT n x t).head = fun _ => (t : ℤ) := by
  induction t with
  | zero => funext i; simp [runCfg_zero, Template.init, addT]
  | succ t ih =>
    rw [runCfg_succ]
    funext i
    have hi := congrFun ih i
    simp only [TM.step]
    rw [hi]
    simp [addT, addM, addδ]

/-- The head positions of the adder at step `t` are the cell `t`, for every input. -/
theorem addT_oblivious (n : ℕ) : Oblivious addT n (n + 1) := by
  intro x y t _
  rw [addT_head, addT_head]

/-! ### A machine that leaks the input into its head positions -/

/-- The head moves right exactly when the symbol read is `true`. -/
def leakM : TM 1 Bool Bool :=
  ⟨false, fun q a => (q, a, fun i => if a i then 1 else 0), by intro q a i; simp; split_ifs <;> simp⟩

/-- A one-tape machine whose head moves right iff the symbol read is `true`. -/
def leakT : Template 1 Bool Bool where
  M := leakM
  Qb := fun _ => false
  blank := false
  enc := id
  dec := id
  enc_inj := Function.injective_id
  inLoc := fun _ k => (0, (k : ℤ))
  outLoc := fun _ k => (0, (k : ℤ))
  h0 := fun _ _ => 0
  inLoc_inj := by
    intro n k k' _ _ h
    simpa [Prod.ext_iff] using h

/-- The head positions of `leakT` depend on the input. -/
theorem leakT_not_oblivious : ¬ Oblivious leakT 1 1 := by
  intro h
  have h1 := congrFun (h (fun _ => true) (fun _ => false) 1 le_rfl) 0
  have key : ∀ x : ℕ → Bool, (runCfg leakT 1 x 1).head 0 =
      0 + (if (leakT.init 1 x).tape 0 0 = true then 1 else 0) := by
    intro x
    rw [runCfg_succ, runCfg_zero]
    rfl
  have e1 : (leakT.init 1 (fun _ => true)).tape 0 0 = true := by
    have := init_tape_in leakT 1 (fun _ => true) (k := 0) (by omega)
    simpa [leakT] using this
  have e2 : (leakT.init 1 (fun _ => false)).tape 0 0 = false := by
    have := init_tape_in leakT 1 (fun _ => false) (k := 0) (by omega)
    simpa [leakT] using this
  rw [key, key, e1, e2] at h1
  simp at h1

/-! ### The adder computes the sum -/

/-- Bit `t` of the first number, zero beyond the length. -/
def ax (x : ℕ → Bool) (n t : ℕ) : Bool := if t < n then x t else false

/-- Bit `t` of the second number, zero beyond the length. -/
def bx (x : ℕ → Bool) (n t : ℕ) : Bool := if t < n then x (n + t) else false

/-- The number with the first `t` bits given by `f`. -/
def msum (f : ℕ → Bool) (t : ℕ) : ℕ := ∑ k ∈ Finset.range t, if f k then 2 ^ k else 0

/-- Sum of the first `t` bits of the two numbers. -/
def AA (x : ℕ → Bool) (n t : ℕ) : ℕ := msum (ax x n) t + msum (bx x n) t

lemma msum_succ (f : ℕ → Bool) (t : ℕ) :
    msum f (t + 1) = msum f t + if f t then 2 ^ t else 0 := Finset.sum_range_succ _ _

lemma msum_lt (f : ℕ → Bool) (t : ℕ) : msum f t < 2 ^ t := by
  induction t with
  | zero => simp [msum]
  | succ t ih =>
    rw [msum_succ, pow_succ]
    split_ifs <;> omega

lemma msum_mod (f : ℕ → Bool) {m t : ℕ} (h : m ≤ t) : msum f t % 2 ^ m = msum f m := by
  induction t, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (msum_lt f m)
  | succ t hmt ih =>
    rw [msum_succ]
    split_ifs
    · have : 2 ^ t = 2 ^ m * 2 ^ (t - m) := by rw [← pow_add]; congr 1; omega
      rw [this, Nat.add_mul_mod_self_left, ih]
    · simpa using ih

lemma AA_lt (x : ℕ → Bool) (n t : ℕ) : AA x n t < 2 ^ (t + 1) := by
  have := msum_lt (ax x n) t
  have := msum_lt (bx x n) t
  unfold AA; rw [pow_succ]; omega

lemma AA_succ (x : ℕ → Bool) (n t : ℕ) :
    AA x n (t + 1) = AA x n t + (if ax x n t then 2 ^ t else 0) + (if bx x n t then 2 ^ t else 0) := by
  unfold AA; rw [msum_succ, msum_succ]; omega

lemma AA_stable (x : ℕ → Bool) (n t : ℕ) (h : n ≤ t) : AA x n (t + 1) = AA x n t := by
  rw [AA_succ]
  have h1 : ax x n t = false := by simp [ax]; omega
  have h2 : bx x n t = false := by simp [bx]; omega
  simp [h1, h2]

lemma AA_mod (x : ℕ → Bool) (n : ℕ) {m t : ℕ} (h : m ≤ t) :
    AA x n t % 2 ^ m = AA x n m % 2 ^ m := by
  unfold AA
  rw [Nat.add_mod, msum_mod _ h, msum_mod _ h]

lemma AA_final (x : ℕ → Bool) (n : ℕ) : AA x n n = natOf x 0 n + natOf x n n := by
  unfold AA msum natOf
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    simp [ax, this]
  · apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    simp [bx, this]

lemma testBit_of_mod (N M k : ℕ) (h : N % 2 ^ (k + 1) = M % 2 ^ (k + 1)) :
    N.testBit k = M.testBit k := by
  have e : ∀ N : ℕ, N.testBit k = decide (N % 2 ^ (k + 1) / 2 ^ k = 1) := by
    intro N
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, Nat.mod_mul_right_div_self]
  rw [e N, e M, h]

lemma bit_add (t N : ℕ) (hN : N < 2 ^ (t + 1)) (a b : Bool) :
    (N + (if a then 2 ^ t else 0) + (if b then 2 ^ t else 0)).testBit t =
      xor (xor (N.testBit t) a) b ∧
    (N + (if a then 2 ^ t else 0) + (if b then 2 ^ t else 0)).testBit (t + 1) =
      ((N.testBit t && a) || (N.testBit t && b) || (a && b)) := by
  have hP : 0 < 2 ^ t := Nat.two_pow_pos t
  have tb : ∀ low m : ℕ, low < 2 ^ t → (low + 2 ^ t * m).testBit t = decide (m % 2 = 1) ∧
      (low + 2 ^ t * m).testBit (t + 1) = decide (m / 2 % 2 = 1) := by
    intro low m hlow
    have hd : (low + 2 ^ t * m) / 2 ^ t = m := by
      rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlow, zero_add]
    refine ⟨?_, ?_⟩
    · rw [Nat.testBit_eq_decide_div_mod_eq, hd]
    · rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul, hd]
  obtain ⟨low, hi, hlow, hhi, rfl⟩ : ∃ low hi, low < 2 ^ t ∧ hi < 2 ∧ N = low + 2 ^ t * hi := by
    refine ⟨N % 2 ^ t, N / 2 ^ t, Nat.mod_lt _ hP, ?_, (Nat.mod_add_div N (2 ^ t)).symm⟩
    rw [Nat.div_lt_iff_lt_mul hP]; rw [pow_succ] at hN; omega
  have e1 : (low + 2 ^ t * hi).testBit t = decide (hi % 2 = 1) := (tb low hi hlow).1
  have key : ∀ (a b : Bool), low + 2 ^ t * hi + (if a then 2 ^ t else 0) + (if b then 2 ^ t else 0) =
      low + 2 ^ t * (hi + (if a then 1 else 0) + (if b then 1 else 0)) := by
    intro a b; cases a <;> cases b <;> simp <;> ring
  rw [key, e1]
  have h2 := tb low (hi + (if a then 1 else 0) + (if b then 1 else 0)) hlow
  rw [h2.1, h2.2]
  interval_cases hi <;> cases a <;> cases b <;> decide

lemma addT_init0 (n : ℕ) (x : ℕ → Bool) (u : ℤ) :
    (addT.init n x).tape 0 u = if 0 ≤ u ∧ u < n then x u.toNat else false := by
  by_cases h : 0 ≤ u ∧ u < n
  · have hk : u.toNat < 2 * n := by omega
    have := init_tape_in addT n x hk
    have e : addT.inLoc n u.toNat = (0, u) := by
      simp [addT, show u.toNat < n by omega]; omega
    rw [e] at this
    simpa [h, addT] using this
  · rw [if_neg h]
    apply init_tape_blank
    intro k hk e
    by_cases hkn : k < n
    · simp [addT, hkn, Prod.ext_iff] at e; omega
    · simp [addT, hkn, Prod.ext_iff] at e

lemma addT_init1 (n : ℕ) (x : ℕ → Bool) (u : ℤ) :
    (addT.init n x).tape 1 u = if 0 ≤ u ∧ u < n then x (n + u.toNat) else false := by
  by_cases h : 0 ≤ u ∧ u < n
  · have hk : n + u.toNat < 2 * n := by omega
    have := init_tape_in addT n x hk
    have e : addT.inLoc n (n + u.toNat) = (1, u) := by
      simp [addT]; omega
    rw [e] at this
    simpa [h, addT] using this
  · rw [if_neg h]
    apply init_tape_blank
    intro k hk e
    by_cases hkn : k < n
    · simp [addT, hkn, Prod.ext_iff] at e
    · simp [addT, hkn, Prod.ext_iff] at e; omega

lemma addStep (c : Cfg 2 Bool Bool) (t : ℤ) (hh : c.head = fun _ => t) :
    (addT.M.step c).q = ((c.q && c.tape 0 t) || (c.q && c.tape 1 t) || (c.tape 0 t && c.tape 1 t)) ∧
    (addT.M.step c).head = (fun _ => t + 1) ∧
    (∀ u, (addT.M.step c).tape 0 u =
      if u = t then xor (xor c.q (c.tape 0 t)) (c.tape 1 t) else c.tape 0 u) ∧
    (∀ u, (addT.M.step c).tape 1 u = c.tape 1 u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [TM.step, hh, addT, addM, addδ]
  · funext i; simp [TM.step, hh, addT, addM, addδ]
  · intro u; simp [TM.step, hh, addT, addM, addδ]
  · intro u; by_cases h : u = t <;> simp [TM.step, hh, addT, addM, addδ, h]

lemma addT_inv (n : ℕ) (x : ℕ → Bool) (t : ℕ) :
    (runCfg addT n x t).q = (AA x n t).testBit t ∧
    (runCfg addT n x t).head = (fun _ => (t : ℤ)) ∧
    (∀ u : ℤ, (runCfg addT n x t).tape 0 u =
      if 0 ≤ u ∧ u < t then (AA x n (u.toNat + 1)).testBit u.toNat else (addT.init n x).tape 0 u) ∧
    (∀ u : ℤ, (runCfg addT n x t).tape 1 u = (addT.init n x).tape 1 u) := by
  induction t with
  | zero =>
    refine ⟨?_, addT_head n x 0, ?_, ?_⟩
    · simp [runCfg_zero, addT, AA, msum, Template.init, addM]
    · intro u; simp [runCfg_zero]
    · intro u; simp [runCfg_zero]
  | succ t ih =>
    obtain ⟨hq, hh, h0, h1⟩ := ih
    have hr0 : (runCfg addT n x t).tape 0 (t : ℤ) = ax x n t := by
      rw [h0]
      have : ¬ (0 ≤ (t : ℤ) ∧ (t : ℤ) < t) := by omega
      rw [if_neg this, addT_init0]
      simp [ax]
    have hr1 : (runCfg addT n x t).tape 1 (t : ℤ) = bx x n t := by
      rw [h1, addT_init1]
      simp [bx]
    have hb := bit_add t (AA x n t) (AA_lt x n t) (ax x n t) (bx x n t)
    have hA := AA_succ x n t
    rw [← hA] at hb
    obtain ⟨s1, s2, s3, s4⟩ := addStep (runCfg addT n x t) (t : ℤ) hh
    rw [← runCfg_succ] at s1 s2 s3 s4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s1, hr0, hr1, hq]; exact hb.2.symm
    · rw [s2]; funext i; push_cast; rfl
    · intro u
      rw [s3 u]
      by_cases hu : u = (t : ℤ)
      · subst hu
        rw [if_pos rfl, hr0, hr1, hq, if_pos (by push_cast; omega)]
        simpa using hb.1.symm
      · rw [if_neg hu, h0]
        by_cases hlt : u < t
        · simp [hlt, show u < (t : ℤ) + 1 by omega]
        · have : ¬ u < (t : ℤ) + 1 := by omega
          simp [hlt, this]
    · intro u; rw [s4, h1]

/-- After `n + 1` steps the output cells `k < 2n` hold the bits of the sum of the two input numbers. -/
theorem addT_computes (n : ℕ) :
    Computes addT (fun n x k => (natOf x 0 n + natOf x n n).testBit k) n (n + 1) := by
  intro x k hk
  obtain ⟨_, _, h0, _⟩ := addT_inv n x (n + 1)
  show (runCfg addT n x (n + 1)).tape 0 (k : ℤ) = _
  show _ = (natOf x 0 n + natOf x n n).testBit k
  rw [h0, ← AA_final]
  by_cases hk1 : k < n + 1
  · rw [if_pos ⟨by omega, by push_cast; omega⟩]
    simp only [Int.toNat_natCast]
    by_cases hkn : k < n
    · exact testBit_of_mod _ _ _ (AA_mod x n (m := k + 1) (t := n) (by omega)).symm
    · have : k = n := by omega
      subst this
      rw [AA_stable x k k le_rfl]
  · rw [if_neg (by omega), addT_init0, if_neg (by omega)]
    symm
    apply Nat.testBit_eq_false_of_lt
    calc AA x n n < 2 ^ (n + 1) := AA_lt x n n
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)

end U10R1
