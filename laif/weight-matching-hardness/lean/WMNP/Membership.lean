import WMNP.Toolkit
import WMNP.Codes

/-!
# Weight matching with two hidden layers and 0/1 weights is in NP
-/

namespace WeightMatching

open PEqualNP.Library

namespace Mem

/-- Sorts of the verifier expressions. -/
inductive Ty | n | b | s

/-- Meaning of a sort. -/
abbrev Ty.sem : Ty → Type
  | .n => ℕ
  | .b => Bool
  | .s => List Bool

/-- Expressions evaluated in a context string. -/
inductive E : Ty → Type
  | self : E .s
  | ev : E .s → E .s
  | ar : E .s → E .s
  | rs : E .s → E .s
  | const : ℕ → E .n
  | add : E .n → E .n → E .n
  | mul : E .n → E .n → E .n
  | div : E .n → E .n → E .n
  | mod : E .n → E .n → E .n
  | bl : E .s → E .n
  | len : E .s → E .n
  | count : E .b → E .n → E .n
  | le : E .n → E .n → E .b
  | eq : E .n → E .n → E .b
  | and : E .b → E .b → E .b
  | not : E .b → E .b
  | getD : E .s → E .n → E .b
  | all : E .b → E .n → E .b
  | any : E .b → E .n → E .b

/-- Evaluation. A binder runs its body in the context extended by the unary index. -/
def E.eval : {t : Ty} → E t → List Bool → t.sem
  | _, .self, c => c
  | _, .ev e, c => env (e.eval c)
  | _, .ar e, c => arg (e.eval c)
  | _, .rs e, c => rest (e.eval c)
  | _, .const k, _ => k
  | _, .add a b, c => a.eval c + b.eval c
  | _, .mul a b, c => a.eval c * b.eval c
  | _, .div a b, c => a.eval c / b.eval c
  | _, .mod a b, c => a.eval c % b.eval c
  | _, .bl e, c => blk (e.eval c)
  | _, .len e, c => (e.eval c).length
  | _, .count b N, c => (List.range (N.eval c)).countP fun j => b.eval (pack c (List.replicate j true))
  | _, .le a b, c => decide (a.eval c ≤ b.eval c)
  | _, .eq a b, c => decide (a.eval c = b.eval c)
  | _, .and a b, c => a.eval c && b.eval c
  | _, .not a, c => !a.eval c
  | _, .getD s i, c => (s.eval c).getD (i.eval c) false
  | _, .all b N, c => (List.range (N.eval c)).all fun j => b.eval (pack c (List.replicate j true))
  | _, .any b N, c => (List.range (N.eval c)).any fun j => b.eval (pack c (List.replicate j true))

/-- Every expression is polynomial-time computable. -/
abbrev Good : (t : Ty) → (List Bool → t.sem) → Prop
  | .n, f => UT f
  | .b, f => BT f
  | .s, f => PT f

theorem E.good : ∀ {t : Ty} (e : E t), Good t e.eval := by
  intro t e
  induction e with
  | self => exact pt_id
  | ev e ih => exact pt_comp (f := e.eval) (g := env) ih pt_env
  | ar e ih => exact pt_comp (f := e.eval) (g := arg) ih pt_arg
  | rs e ih => exact pt_comp (f := e.eval) (g := rest) ih pt_rest
  | const k => exact ut_const k
  | add a b iha ihb => exact ut_add iha ihb
  | mul a b iha ihb => exact ut_mul iha ihb
  | div a b iha ihb => exact ut_div iha ihb
  | mod a b iha ihb => exact ut_mod iha ihb
  | bl e ih => exact ut_comp (f := e.eval) (e := blk) ih ut_blk
  | len e ih => exact ut_length ih
  | count b N ihb ihN =>
    exact ut_count (ψ := fun c j => b.eval (pack c (List.replicate j true)))
      (bt_comp (pt_pack pt_env (ut_length pt_arg)) ihb) ihN
  | le a b iha ihb => exact bt_le iha ihb
  | eq a b iha ihb => exact bt_eq iha ihb
  | and a b iha ihb => exact bt_and iha ihb
  | not a ih => exact bt_not ih
  | getD s i ihs ihi => exact bt_getD ihs ihi
  | all b N ihb ihN =>
    exact bt_all (ψ := fun c j => b.eval (pack c (List.replicate j true)))
      (bt_comp (pt_pack pt_env (ut_length pt_arg)) ihb) ihN
  | any b N ihb ihN =>
    exact bt_any (ψ := fun c j => b.eval (pack c (List.replicate j true)))
      (bt_comp (pt_pack pt_env (ut_length pt_arg)) ihb) ihN


/-! ### The verifier -/

/-- The context `k` levels up from the current one; the root context holds the pair. -/
def ctx : ℕ → E .s
  | 0 => .self
  | k + 1 => .ev (ctx k)

def xE (k : ℕ) : E .s := .ev (ctx k)
def wE (k : ℕ) : E .s := .ar (ctx k)
def nE (k : ℕ) : E .n := .bl (xE k)
def dE (k : ℕ) : E .n := .bl (.rs (xE k))
def oE (k : ℕ) : E .n := .bl (.rs (.rs (xE k)))
def tE (k : ℕ) : E .n := .bl (.rs (.rs (.rs (xE k))))
def yE (k : ℕ) : E .s := .rs (.rs (.rs (.rs (xE k))))
/-- The index bound `j` binders above the innermost one (`j = 0`). -/
def vE (j : ℕ) : E .n := .len (.ar (ctx j))

local infixl:65 " +ₑ " => E.add
local infixl:70 " *ₑ " => E.mul
local infixl:70 " /ₑ " => E.div
local infixl:70 " %ₑ " => E.mod

def V1E : E .b :=
  .eq (.len (xE 0)) (nE 0 +ₑ dE 0 +ₑ oE 0 +ₑ tE 0 +ₑ .const 4 +ₑ .const 2 *ₑ nE 0 *ₑ dE 0 +ₑ
    .const 2 *ₑ nE 0 *ₑ nE 0 +ₑ .const 2 *ₑ oE 0 *ₑ nE 0)

def V2E : E .b := .eq (.len (wE 0)) (.const 2 *ₑ nE 0 *ₑ nE 0)

def rowsE (off : ℕ → E .n) : E .b :=
  .all (.eq (.count (.getD (wE 2) (off 2 +ₑ vE 1 *ₑ nE 2 +ₑ vE 0)) (nE 1)) (.const 1)) (nE 0)

def colsE (off : ℕ → E .n) : E .b :=
  .all (.eq (.count (.getD (wE 2) (off 2 +ₑ vE 0 *ₑ nE 2 +ₑ vE 1)) (nE 1)) (.const 1)) (nE 0)

def off1 : ℕ → E .n := fun _ => .const 0
def off2 : ℕ → E .n := fun k => nE k *ₑ nE k

def V3E : E .b := .and (.and (rowsE off1) (colsE off1)) (.and (rowsE off2) (colsE off2))

/-- Offsets of the six matrices in the matrix part. -/
def m1 : ℕ → E .n := fun _ => .const 0
def m1' : ℕ → E .n := fun k => nE k *ₑ dE k
def m2 : ℕ → E .n := fun k => .const 2 *ₑ nE k *ₑ dE k
def m2' : ℕ → E .n := fun k => m2 k +ₑ nE k *ₑ nE k
def m3 : ℕ → E .n := fun k => m2 k +ₑ .const 2 *ₑ nE k *ₑ nE k
def m3' : ℕ → E .n := fun k => m3 k +ₑ oE k *ₑ nE k

def S1E : E .n :=
  .count (.and (.getD (yE 1) (m1 1 +ₑ vE 0))
    (.any (.and (.getD (wE 2) (off1 2 +ₑ (vE 1 /ₑ dE 2) *ₑ nE 2 +ₑ vE 0))
      (.getD (yE 2) (m1' 2 +ₑ vE 0 *ₑ dE 2 +ₑ vE 1 %ₑ dE 2))) (nE 1))) (nE 0 *ₑ dE 0)

def S2E : E .n :=
  .count (.and (.getD (yE 1) (m2 1 +ₑ vE 0))
    (.any (.and (.getD (wE 2) (off2 2 +ₑ (vE 1 /ₑ nE 2) *ₑ nE 2 +ₑ vE 0 /ₑ nE 2))
      (.and (.getD (wE 2) (off1 2 +ₑ (vE 1 %ₑ nE 2) *ₑ nE 2 +ₑ vE 0 %ₑ nE 2))
        (.getD (yE 2) (m2' 2 +ₑ (vE 0 /ₑ nE 2) *ₑ nE 2 +ₑ vE 0 %ₑ nE 2)))) (nE 1 *ₑ nE 1))) (nE 0 *ₑ nE 0)

def S3E : E .n :=
  .count (.and (.getD (yE 1) (m3 1 +ₑ vE 0))
    (.any (.and (.getD (wE 2) (off2 2 +ₑ (vE 1 %ₑ nE 2) *ₑ nE 2 +ₑ vE 0))
      (.getD (yE 2) (m3' 2 +ₑ (vE 1 /ₑ nE 2) *ₑ nE 2 +ₑ vE 0))) (nE 1))) (oE 0 *ₑ nE 0)

def V4E : E .b := .le (tE 0) (S1E +ₑ S2E +ₑ S3E)

def VE : E .b := .and V1E (.and V2E (.and V3E V4E))

theorem bt_VE : BT VE.eval := E.good VE


/-! ### Semantics of the pieces -/

def rest4 (x : List Bool) : List Bool := rest (rest (rest (rest x)))

def sS1 (n d : ℕ) (y w : List Bool) : ℕ := (List.range (n * d)).countP fun p =>
  y.getD (0 + p) false && (List.range n).any fun a' =>
    w.getD (0 + p / d * n + a') false && y.getD (n * d + a' * d + p % d) false

def sS2 (n d : ℕ) (y w : List Bool) : ℕ := (List.range (n * n)).countP fun p =>
  y.getD (2 * n * d + p) false && (List.range (n * n)).any fun k =>
    w.getD (n * n + p / n * n + k / n) false &&
      (w.getD (0 + p % n * n + k % n) false && y.getD (2 * n * d + n * n + k / n * n + k % n) false)

def sS3 (n d o : ℕ) (y w : List Bool) : ℕ := (List.range (o * n)).countP fun p =>
  y.getD (2 * n * d + 2 * n * n + p) false && (List.range n).any fun a' =>
    w.getD (n * n + p % n * n + a') false &&
      y.getD (2 * n * d + 2 * n * n + o * n + p / n * n + a') false

theorem eval_S1 (x w : List Bool) :
    S1E.eval (pack x w) = sS1 (blk x) (blk (rest x)) (rest4 x) w := by
  simp only [S1E, m1, m1', off1, nE, dE, yE, wE, xE, vE, ctx, E.eval, env_pack, arg_pack, List.length_replicate]
  rfl

theorem eval_S2 (x w : List Bool) :
    S2E.eval (pack x w) = sS2 (blk x) (blk (rest x)) (rest4 x) w := by
  simp only [S2E, m2, m2', off1, off2, nE, dE, yE, wE, xE, vE, ctx, E.eval, env_pack, arg_pack, List.length_replicate]
  rfl

theorem eval_S3 (x w : List Bool) :
    S3E.eval (pack x w) = sS3 (blk x) (blk (rest x)) (blk (rest (rest x))) (rest4 x) w := by
  simp only [S3E, m3, m3', m2, off2, nE, dE, oE, yE, wE, xE, vE, ctx, E.eval, env_pack, arg_pack, List.length_replicate]
  rfl


def sRows (n off : ℕ) (w : List Bool) : Bool := (List.range n).all fun a =>
  decide ((List.range n).countP (fun a' => w.getD (off + a * n + a') false) = 1)

def sCols (n off : ℕ) (w : List Bool) : Bool := (List.range n).all fun a' =>
  decide ((List.range n).countP (fun a => w.getD (off + a * n + a') false) = 1)

theorem eval_VE (x w : List Bool) :
    VE.eval (pack x w) =
      (decide (x.length = blk x + blk (rest x) + blk (rest (rest x)) + blk (rest (rest (rest x))) + 4 +
          2 * blk x * blk (rest x) + 2 * blk x * blk x + 2 * blk (rest (rest x)) * blk x) &&
        (decide (w.length = 2 * blk x * blk x) &&
          ((sRows (blk x) 0 w && sCols (blk x) 0 w) &&
            (sRows (blk x) (blk x * blk x) w && sCols (blk x) (blk x * blk x) w) &&
            decide (blk (rest (rest (rest x))) ≤
              sS1 (blk x) (blk (rest x)) (rest4 x) w + sS2 (blk x) (blk (rest x)) (rest4 x) w +
                sS3 (blk x) (blk (rest x)) (blk (rest (rest x))) (rest4 x) w)))) := by
  have h1 := eval_S1 x w
  have h2 := eval_S2 x w
  have h3 := eval_S3 x w
  simp only [VE, V1E, V2E, V3E, V4E, rowsE, colsE, off1, off2, nE, dE, oE, tE, wE, xE, vE, ctx, E.eval,
    env_pack, arg_pack, List.length_replicate, h1, h2, h3]
  rfl


/-! ### Counting -/

theorem countP_range_eq_sum (N : ℕ) (f : ℕ → Bool) :
    (List.range N).countP f = ∑ p ∈ Finset.range N, if f p = true then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.countP_append, Finset.sum_range_succ, ih]; simp

theorem countP_eq_one_iff (n : ℕ) (f : ℕ → Bool) :
    (List.range n).countP f = 1 ↔ ∃ a0 < n, f a0 = true ∧ ∀ a < n, f a = true → a = a0 := by
  rw [countP_range_eq_sum, ← Finset.card_filter, Finset.card_eq_one]
  constructor
  · rintro ⟨a0, h⟩
    have h0 : a0 ∈ Finset.filter (fun p => f p = true) (Finset.range n) := by rw [h]; simp
    simp only [Finset.mem_filter, Finset.mem_range] at h0
    refine ⟨a0, h0.1, h0.2, fun a ha hfa => ?_⟩
    have : a ∈ Finset.filter (fun p => f p = true) (Finset.range n) := by simp [ha, hfa]
    rw [h] at this; simpa using this
  · rintro ⟨a0, h0, hf, hu⟩
    refine ⟨a0, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hfa⟩; exact hu a ha hfa
    · rintro rfl; exact ⟨h0, hf⟩


/-! ### Permutation matrices -/

theorem perm_iff (n off : ℕ) (w : List Bool) :
    (sRows n off w = true ∧ sCols n off w = true) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ a a' : Fin n,
        w.getD (off + a.val * n + a'.val) false = decide (a' = σ.symm a) := by
  simp only [sRows, sCols, List.all_eq_true, List.mem_range, decide_eq_true_eq, countP_eq_one_iff]
  constructor
  · rintro ⟨hr, hc⟩
    have hr' : ∀ a : Fin n, ∃ a0 : Fin n, w.getD (off + a.val * n + a0.val) false = true ∧
        ∀ a' : Fin n, w.getD (off + a.val * n + a'.val) false = true → a' = a0 := by
      intro a
      obtain ⟨a0, h0, hf, hu⟩ := hr a.val a.2
      exact ⟨⟨a0, h0⟩, hf, fun a' ha' => Fin.ext (hu a'.val a'.2 ha')⟩
    choose s hs hsu using hr'
    have hinj : Function.Injective s := by
      intro a b hab
      obtain ⟨a0, h0, hf, hu⟩ := hc (s a).val (s a).2
      have h1 := hu a.val a.2 (hs a)
      have h2 := hu b.val b.2 (by rw [hab] at *; exact hs b)
      exact Fin.ext (h1.trans h2.symm)
    have hb : Function.Bijective s := Finite.injective_iff_bijective.mp hinj
    refine ⟨(Equiv.ofBijective s hb).symm, fun a a' => ?_⟩
    rw [Equiv.symm_symm, Equiv.ofBijective_apply]
    by_cases h : a' = s a
    · subst h; simpa using hs a
    · have : w.getD (off + a.val * n + a'.val) false ≠ true := fun h' => h (hsu a a' h')
      simp [h]; simpa using this
  · rintro ⟨σ, hσ⟩
    constructor
    · intro a ha
      refine ⟨(σ.symm ⟨a, ha⟩).val, (σ.symm ⟨a, ha⟩).2, by simpa using hσ ⟨a, ha⟩ (σ.symm ⟨a, ha⟩), fun a' ha' h => ?_⟩
      have := hσ ⟨a, ha⟩ ⟨a', ha'⟩
      simp only at this
      rw [this] at h
      simpa using congrArg Fin.val (of_decide_eq_true h)
    · intro a' ha'
      refine ⟨(σ ⟨a', ha'⟩).val, (σ ⟨a', ha'⟩).2, by simpa using hσ (σ ⟨a', ha'⟩) ⟨a', ha'⟩, fun a ha h => ?_⟩
      have := hσ ⟨a, ha⟩ ⟨a', ha'⟩
      simp only at this
      rw [this] at h
      have h' := of_decide_eq_true h
      have : σ ⟨a', ha'⟩ = ⟨a, ha⟩ := by rw [h']; simp
      simpa using (congrArg Fin.val this).symm


/-! ### Reading codes -/

/-- The matrix part of the code of an instance. -/
def Ymat (I : WM01) : List Bool :=
  rows I.W1 ++ (rows I.W1' ++ (rows I.W2 ++ (rows I.W2' ++ (rows I.W3 ++ rows I.W3'))))

theorem enc_shape (I : WM01) :
    I.enc = unary I.n ++ (unary I.d ++ (unary I.o ++ (unary I.t ++ Ymat I))) := by
  simp [WM01.enc, Ymat, List.append_assoc]

theorem length_unary (n : ℕ) : (unary n).length = n + 1 := by simp [unary]

theorem enc_blk1 (I : WM01) : blk I.enc = I.n := by rw [enc_shape, blk_unary]
theorem enc_blk2 (I : WM01) : blk (rest I.enc) = I.d := by rw [enc_shape, rest_unary, blk_unary]
theorem enc_blk3 (I : WM01) : blk (rest (rest I.enc)) = I.o := by
  rw [enc_shape, rest_unary, rest_unary, blk_unary]
theorem enc_blk4 (I : WM01) : blk (rest (rest (rest I.enc))) = I.t := by
  rw [enc_shape, rest_unary, rest_unary, rest_unary, blk_unary]
theorem enc_rest4 (I : WM01) : rest4 I.enc = Ymat I := by
  rw [rest4, enc_shape, rest_unary, rest_unary, rest_unary, rest_unary]

theorem length_Ymat (I : WM01) :
    (Ymat I).length = I.n * I.d + (I.n * I.d + (I.n * I.n + (I.n * I.n + (I.o * I.n + I.o * I.n)))) := by
  simp [Ymat, length_rows]

theorem enc_length (I : WM01) :
    I.enc.length = I.n + I.d + I.o + I.t + 4 + 2 * I.n * I.d + 2 * I.n * I.n + 2 * I.o * I.n := by
  rw [enc_shape]
  simp only [List.length_append, length_unary, length_Ymat]
  ring

theorem split6 (y : List Bool) (a b c d e f : ℕ) (h : y.length = a + (b + (c + (d + (e + f))))) :
    ∃ p1 p2 p3 p4 p5 p6 : List Bool, p1.length = a ∧ p2.length = b ∧ p3.length = c ∧ p4.length = d ∧
      p5.length = e ∧ p6.length = f ∧ y = p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ p6)))) := by
  refine ⟨y.take a, (y.drop a).take b, ((y.drop a).drop b).take c, (((y.drop a).drop b).drop c).take d,
    ((((y.drop a).drop b).drop c).drop d).take e, ((((y.drop a).drop b).drop c).drop d).drop e, ?_⟩
  simp only [List.length_take, List.length_drop, List.take_append_drop]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> omega

theorem decode (x : List Bool)
    (h : x.length = blk x + blk (rest x) + blk (rest (rest x)) + blk (rest (rest (rest x))) + 4 +
      2 * blk x * blk (rest x) + 2 * blk x * blk x + 2 * blk (rest (rest x)) * blk x) :
    ∃ I : WM01, I.enc = x := by
  generalize hn : blk x = n at h
  generalize hd : blk (rest x) = d at h
  generalize ho : blk (rest (rest x)) = o at h
  generalize ht : blk (rest (rest (rest x))) = t at h
  have h1 : blk x < x.length := by omega
  have e1 := unary_split x h1
  have l1 := congrArg List.length e1
  simp only [List.length_append, length_unary] at l1
  rw [hn] at l1 e1
  have h2 : blk (rest x) < (rest x).length := by omega
  have e2 := unary_split (rest x) h2
  have l2 := congrArg List.length e2
  simp only [List.length_append, length_unary] at l2
  rw [hd] at l2 e2
  have h3 : blk (rest (rest x)) < (rest (rest x)).length := by omega
  have e3 := unary_split (rest (rest x)) h3
  have l3 := congrArg List.length e3
  simp only [List.length_append, length_unary] at l3
  rw [ho] at l3 e3
  have h4 : blk (rest (rest (rest x))) < (rest (rest (rest x))).length := by omega
  have e4 := unary_split (rest (rest (rest x))) h4
  have l4 := congrArg List.length e4
  simp only [List.length_append, length_unary] at l4
  rw [ht] at l4 e4
  have hy : (rest4 x).length = n * d + (n * d + (n * n + (n * n + (o * n + o * n)))) := by
    unfold rest4
    have : 2 * n * d = n * d + n * d := by ring
    have : 2 * n * n = n * n + n * n := by ring
    have : 2 * o * n = o * n + o * n := by ring
    omega
  obtain ⟨p1, p2, p3, p4, p5, p6, q1, q2, q3, q4, q5, q6, hp⟩ := split6 _ _ _ _ _ _ _ hy
  obtain ⟨W1, r1⟩ := rows_surj (m := n) (l := d) p1 q1
  obtain ⟨W1', r2⟩ := rows_surj (m := n) (l := d) p2 q2
  obtain ⟨W2, r3⟩ := rows_surj (m := n) (l := n) p3 q3
  obtain ⟨W2', r4⟩ := rows_surj (m := n) (l := n) p4 q4
  obtain ⟨W3, r5⟩ := rows_surj (m := o) (l := n) p5 q5
  obtain ⟨W3', r6⟩ := rows_surj (m := o) (l := n) p6 q6
  refine ⟨⟨n, d, o, t, W1, W1', W2, W2', W3, W3'⟩, ?_⟩
  rw [enc_shape]
  simp only [Ymat, r1, r2, r3, r4, r5, r6, ← hp]
  show unary n ++ (unary d ++ (unary o ++ (unary t ++ rest4 x))) = x
  unfold rest4
  rw [← e4, ← e3, ← e2, ← e1]


/-! ### Reading matrices -/

/-- A Boolean matrix extended by `false` to all natural-number indices. -/
def bx {m l : ℕ} (M : Fin m → Fin l → Bool) (a b : ℕ) : Bool :=
  if h : a < m ∧ b < l then M ⟨a, h.1⟩ ⟨b, h.2⟩ else false

theorem getD_rows_bx {m l : ℕ} (M : Fin m → Fin l → Bool) (a b : ℕ) (hb : b < l) :
    (rows M).getD (a * l + b) false = bx M a b := by
  by_cases ha : a < m
  · have := getD_rows M ⟨a, ha⟩ ⟨b, hb⟩
    simpa [bx, ha, hb] using this
  · have h1 : (rows M).length ≤ a * l + b := by
      rw [length_rows]; nlinarith [Nat.mul_le_mul_right l (not_lt.mp ha)]
    rw [List.getD_eq_default _ _ h1]
    simp [bx, ha]

theorem getD_rows_div {m l : ℕ} (M : Fin m → Fin l → Bool) (p : ℕ) (hl : 0 < l) :
    (rows M).getD p false = bx M (p / l) (p % l) := by
  have h := Nat.div_add_mod p l
  have hb := Nat.mod_lt p hl
  rw [← getD_rows_bx M (p / l) (p % l) hb, mul_comm (p / l) l, h]

theorem Y_W1 (I : WM01) (i : ℕ) (hi : i < I.n * I.d) : (Ymat I).getD i false = (rows I.W1).getD i false := by
  unfold Ymat
  rw [List.getD_append _ _ _ _ (by rw [length_rows]; exact hi)]

theorem Y_tail (I : WM01) (i : ℕ) : (Ymat I).getD (I.n * I.d + i) false =
    (rows I.W1' ++ (rows I.W2 ++ (rows I.W2' ++ (rows I.W3 ++ rows I.W3')))).getD i false := by
  unfold Ymat
  rw [List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  congr 1; omega

theorem Y_W1' (I : WM01) (i : ℕ) (hi : i < I.n * I.d) :
    (Ymat I).getD (I.n * I.d + i) false = (rows I.W1').getD i false := by
  rw [Y_tail, List.getD_append _ _ _ _ (by rw [length_rows]; exact hi)]

theorem Y_W2 (I : WM01) (i : ℕ) (hi : i < I.n * I.n) :
    (Ymat I).getD (2 * I.n * I.d + i) false = (rows I.W2).getD i false := by
  have : 2 * I.n * I.d + i = I.n * I.d + (I.n * I.d + i) := by ring
  rw [this, Y_tail, List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.n * I.d + i - I.n * I.d = i by omega]
  rw [List.getD_append _ _ _ _ (by rw [length_rows]; exact hi)]

theorem Y_W2' (I : WM01) (i : ℕ) (hi : i < I.n * I.n) :
    (Ymat I).getD (2 * I.n * I.d + I.n * I.n + i) false = (rows I.W2').getD i false := by
  have : 2 * I.n * I.d + I.n * I.n + i = I.n * I.d + (I.n * I.d + I.n * I.n + i) := by ring
  rw [this, Y_tail, List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.n * I.d + I.n * I.n + i - I.n * I.d = I.n * I.n + i by omega]
  rw [List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.n * I.n + i - I.n * I.n = i by omega]
  rw [List.getD_append _ _ _ _ (by rw [length_rows]; exact hi)]

theorem Y_W3 (I : WM01) (i : ℕ) (hi : i < I.o * I.n) :
    (Ymat I).getD (2 * I.n * I.d + 2 * I.n * I.n + i) false = (rows I.W3).getD i false := by
  have : 2 * I.n * I.d + 2 * I.n * I.n + i = I.n * I.d + (I.n * I.d + 2 * I.n * I.n + i) := by ring
  rw [this, Y_tail, List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.n * I.d + 2 * I.n * I.n + i - I.n * I.d = I.n * I.n + (I.n * I.n + i) by ring_nf; omega]
  rw [List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.n * I.n + (I.n * I.n + i) - I.n * I.n = I.n * I.n + i by omega]
  rw [List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.n * I.n + i - I.n * I.n = i by omega]
  rw [List.getD_append _ _ _ _ (by rw [length_rows]; exact hi)]

theorem Y_W3' (I : WM01) (i : ℕ) (hi : i < I.o * I.n) :
    (Ymat I).getD (2 * I.n * I.d + 2 * I.n * I.n + I.o * I.n + i) false = (rows I.W3').getD i false := by
  have : 2 * I.n * I.d + 2 * I.n * I.n + I.o * I.n + i =
      I.n * I.d + (I.n * I.d + 2 * I.n * I.n + I.o * I.n + i) := by ring
  rw [this, Y_tail, List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.n * I.d + 2 * I.n * I.n + I.o * I.n + i - I.n * I.d = I.n * I.n + (I.n * I.n + (I.o * I.n + i)) by
    ring_nf; omega]
  rw [List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.n * I.n + (I.n * I.n + (I.o * I.n + i)) - I.n * I.n = I.n * I.n + (I.o * I.n + i) by omega]
  rw [List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.n * I.n + (I.o * I.n + i) - I.n * I.n = I.o * I.n + i by omega]
  rw [List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows]
  rw [show I.o * I.n + i - I.o * I.n = i by omega]


/-! ### Sums -/

theorem grid_sum (n d : ℕ) (g : ℕ → ℕ → ℕ) :
    ∑ p ∈ Finset.range (n * d), g (p / d) (p % d) = ∑ a ∈ Finset.range n, ∑ c ∈ Finset.range d, g a c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hd : 0 < d := by omega
    have e1 : (n * d + x) / d = n := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hx']; simp
    have e2 : (n * d + x) % d = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx']
    rw [e1, e2]

/-- A matrix of naturals extended by zero. -/
def nx {m l : ℕ} (M : Fin m → Fin l → ℕ) (a b : ℕ) : ℕ :=
  if h : a < m ∧ b < l then M ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem sum_fin2 {m l : ℕ} (M : Fin m → Fin l → ℕ) :
    ∑ a, ∑ b, M a b = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range l, nx M a b := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range l, nx M a b) m]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fin.sum_univ_eq_sum_range (fun b => nx M a b) l]
  apply Finset.sum_congr rfl
  intro b _
  simp [nx, a.2, b.2]

theorem any_unique (N s : ℕ) (hs : s < N) (f R : ℕ → Bool) (hf : ∀ a' < N, f a' = decide (a' = s)) :
    (List.range N).any (fun a' => f a' && R a') = R s := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨a', ha', h⟩
    have ha := List.mem_range.mp ha'
    simp only [Bool.and_eq_true, hf a' ha, decide_eq_true_eq] at h
    rw [← h.1]; exact h.2
  · intro h
    exact ⟨s, List.mem_range.mpr hs, by simp [hf s hs, h]⟩

theorem toNat_mul_ite (u v : Bool) : (if (u && v) = true then 1 else 0) = u.toNat * v.toNat := by
  cases u <;> cases v <;> simp

theorem S1_eq (I : WM01) (w : List Bool) (σ₁ : Equiv.Perm (Fin I.n))
    (hQ1 : ∀ a a' : Fin I.n, w.getD (0 + a.val * I.n + a'.val) false = decide (a' = σ₁.symm a)) :
    sS1 I.n I.d (Ymat I) w = ∑ a, ∑ c, (I.W1 a c).toNat * (I.W1' (σ₁.symm a) c).toNat := by
  rw [sum_fin2 (fun a c => (I.W1 a c).toNat * (I.W1' (σ₁.symm a) c).toNat), ← grid_sum, sS1,
    countP_range_eq_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_range.mp hp
  have hd : 0 < I.d := by
    rcases Nat.eq_zero_or_pos I.d with h | h
    · rw [h] at hp'; omega
    · exact h
  have ha : p / I.d < I.n := (Nat.div_lt_iff_lt_mul hd).mpr (by linarith [hp'])
  have hc : p % I.d < I.d := Nat.mod_lt _ hd
  have hs := (σ₁.symm ⟨p / I.d, ha⟩).2
  have h1 : (Ymat I).getD (0 + p) false = I.W1 ⟨p / I.d, ha⟩ ⟨p % I.d, hc⟩ := by
    rw [zero_add, Y_W1 I p hp', getD_rows_div _ _ hd]; simp [bx, ha, hc]
  have h2 : (List.range I.n).any (fun a' => w.getD (0 + p / I.d * I.n + a') false &&
      (Ymat I).getD (I.n * I.d + a' * I.d + p % I.d) false) =
        I.W1' (σ₁.symm ⟨p / I.d, ha⟩) ⟨p % I.d, hc⟩ := by
    rw [any_unique I.n _ hs (fun a' => w.getD (0 + p / I.d * I.n + a') false)
      (fun a' => (Ymat I).getD (I.n * I.d + a' * I.d + p % I.d) false)]
    · rw [add_assoc, Y_W1' I _ (by nlinarith), getD_rows_bx _ _ _ hc]
      simp [bx, hs, hc]
    · intro a' ha'
      have := hQ1 ⟨p / I.d, ha⟩ ⟨a', ha'⟩
      simp only at this
      rw [this]; simp [Fin.ext_iff]
  rw [h1, h2, toNat_mul_ite]
  simp [nx, ha, hc]

theorem divmod_iff (n k q r : ℕ) (hn : 0 < n) (hr : r < n) :
    (k / n = q ∧ k % n = r) ↔ k = q * n + r := by
  constructor
  · rintro ⟨h1, h2⟩
    have := Nat.div_add_mod k n
    rw [h1, h2] at this
    rw [← this, mul_comm]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr]; simp
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem S2_eq (I : WM01) (w : List Bool) (σ₁ σ₂ : Equiv.Perm (Fin I.n))
    (hQ1 : ∀ a a' : Fin I.n, w.getD (0 + a.val * I.n + a'.val) false = decide (a' = σ₁.symm a))
    (hQ2 : ∀ a a' : Fin I.n, w.getD (I.n * I.n + a.val * I.n + a'.val) false = decide (a' = σ₂.symm a)) :
    sS2 I.n I.d (Ymat I) w = ∑ a, ∑ b, (I.W2 a b).toNat * (I.W2' (σ₂.symm a) (σ₁.symm b)).toNat := by
  rw [sum_fin2 (fun a b => (I.W2 a b).toNat * (I.W2' (σ₂.symm a) (σ₁.symm b)).toNat), ← grid_sum, sS2,
    countP_range_eq_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_range.mp hp
  have hn : 0 < I.n := by
    rcases Nat.eq_zero_or_pos I.n with h | h
    · rw [h] at hp'; omega
    · exact h
  have ha : p / I.n < I.n := (Nat.div_lt_iff_lt_mul hn).mpr hp'
  have hb : p % I.n < I.n := Nat.mod_lt _ hn
  set A := σ₂.symm ⟨p / I.n, ha⟩ with hA
  set B := σ₁.symm ⟨p % I.n, hb⟩ with hB
  have hk : A.val * I.n + B.val < I.n * I.n := by nlinarith [A.2, B.2]
  have h1 : (Ymat I).getD (2 * I.n * I.d + p) false = I.W2 ⟨p / I.n, ha⟩ ⟨p % I.n, hb⟩ := by
    rw [Y_W2 I p hp', getD_rows_div _ _ hn]; simp [bx, ha, hb]
  have h2 : (List.range (I.n * I.n)).any (fun k => w.getD (I.n * I.n + p / I.n * I.n + k / I.n) false &&
      (w.getD (0 + p % I.n * I.n + k % I.n) false &&
        (Ymat I).getD (2 * I.n * I.d + I.n * I.n + k / I.n * I.n + k % I.n) false)) =
        I.W2' A B := by
    simp only [← Bool.and_assoc]
    rw [any_unique (I.n * I.n) (A.val * I.n + B.val) hk
      (fun k => w.getD (I.n * I.n + p / I.n * I.n + k / I.n) false && w.getD (0 + p % I.n * I.n + k % I.n) false)
      (fun k => (Ymat I).getD (2 * I.n * I.d + I.n * I.n + k / I.n * I.n + k % I.n) false)]
    · have e := (divmod_iff I.n (A.val * I.n + B.val) A.val B.val hn B.2).mpr rfl
      rw [e.1, e.2, add_assoc, Y_W2' I _ hk, getD_rows_bx _ _ _ B.2]
      simp [bx, A.2, B.2]
    · intro k hk'
      have hq1 := hQ2 ⟨p / I.n, ha⟩ ⟨k / I.n, (Nat.div_lt_iff_lt_mul hn).mpr hk'⟩
      have hq2 := hQ1 ⟨p % I.n, hb⟩ ⟨k % I.n, Nat.mod_lt _ hn⟩
      simp only at hq1 hq2
      rw [hq1, hq2, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
      exact divmod_iff I.n k A.val B.val hn B.2
  rw [h1, h2, toNat_mul_ite]
  simp [nx, ha, hb, hA, hB]

theorem S3_eq (I : WM01) (w : List Bool) (σ₂ : Equiv.Perm (Fin I.n))
    (hQ2 : ∀ a a' : Fin I.n, w.getD (I.n * I.n + a.val * I.n + a'.val) false = decide (a' = σ₂.symm a)) :
    sS3 I.n I.d I.o (Ymat I) w = ∑ r, ∑ a, (I.W3 r a).toNat * (I.W3' r (σ₂.symm a)).toNat := by
  rw [sum_fin2 (fun r a => (I.W3 r a).toNat * (I.W3' r (σ₂.symm a)).toNat), ← grid_sum, sS3,
    countP_range_eq_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_range.mp hp
  have hn : 0 < I.n := by
    rcases Nat.eq_zero_or_pos I.n with h | h
    · rw [h] at hp'; omega
    · exact h
  have ha : p / I.n < I.o := (Nat.div_lt_iff_lt_mul hn).mpr hp'
  have hb : p % I.n < I.n := Nat.mod_lt _ hn
  set B := σ₂.symm ⟨p % I.n, hb⟩ with hB
  have h1 : (Ymat I).getD (2 * I.n * I.d + 2 * I.n * I.n + p) false = I.W3 ⟨p / I.n, ha⟩ ⟨p % I.n, hb⟩ := by
    rw [Y_W3 I p hp', getD_rows_div _ _ hn]; simp [bx, ha, hb]
  have h2 : (List.range I.n).any (fun a' => w.getD (I.n * I.n + p % I.n * I.n + a') false &&
      (Ymat I).getD (2 * I.n * I.d + 2 * I.n * I.n + I.o * I.n + p / I.n * I.n + a') false) =
        I.W3' ⟨p / I.n, ha⟩ B := by
    rw [any_unique I.n B.val B.2 (fun a' => w.getD (I.n * I.n + p % I.n * I.n + a') false)
      (fun a' => (Ymat I).getD (2 * I.n * I.d + 2 * I.n * I.n + I.o * I.n + p / I.n * I.n + a') false)]
    · have hi : p / I.n * I.n + B.val < I.o * I.n := by nlinarith [B.2]
      rw [add_assoc, Y_W3' I _ hi, getD_rows_bx _ _ _ B.2]
      simp [bx, ha, B.2]
    · intro a' ha'
      have := hQ2 ⟨p % I.n, hb⟩ ⟨a', ha'⟩
      simp only at this
      rw [this]; simp [Fin.ext_iff, hB]
  rw [h1, h2, toNat_mul_ite]
  simp [nx, ha, hb, hB]


/-! ### Correctness of the verifier -/

theorem wit_exists (n : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    ∃ w : List Bool, w.length = n * n + n * n ∧
    (∀ a a' : Fin n, w.getD (0 + a.val * n + a'.val) false = decide (a' = σ₁.symm a)) ∧
    (∀ a a' : Fin n, w.getD (n * n + a.val * n + a'.val) false = decide (a' = σ₂.symm a)) := by
  refine ⟨rows (fun a a' : Fin n => decide (a' = σ₁.symm a)) ++
    rows (fun a a' : Fin n => decide (a' = σ₂.symm a)), by simp [length_rows], ?_, ?_⟩
  · intro a a'
    have hlt : a.val * n + a'.val < n * n := by nlinarith [a.2, a'.2]
    rw [zero_add, List.getD_append _ _ _ _ (by rw [length_rows]; exact hlt)]
    exact getD_rows _ a a'
  · intro a a'
    rw [add_assoc, List.getD_append_right _ _ _ _ (by rw [length_rows]; omega), length_rows,
      Nat.add_sub_cancel_left]
    exact getD_rows _ a a'

theorem correct (x : List Bool) :
    x ∈ WMLang ↔ ∃ w : List Bool, w.length ≤ (Polynomial.C 2 * Polynomial.X : Polynomial ℕ).eval x.length ∧
      VE.eval (pack x w) = true := by
  constructor
  · rintro ⟨I, rfl, hH⟩
    obtain ⟨σ₁, σ₂, ht⟩ : ∃ σ₁ σ₂ : Equiv.Perm (Fin I.n), I.t ≤ I.toInst.F σ₁ σ₂ := hH
    obtain ⟨w, hwl, hQ1, hQ2⟩ := wit_exists I.n σ₁ σ₂
    have p1 := (perm_iff I.n 0 w).mpr ⟨σ₁, hQ1⟩
    have p2 := (perm_iff I.n (I.n * I.n) w).mpr ⟨σ₂, hQ2⟩
    refine ⟨w, ?_, ?_⟩
    · have := enc_length I
      have e : 2 * I.n * I.n = I.n * I.n + I.n * I.n := by ring
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · rw [eval_VE]
      simp only [enc_blk1, enc_blk2, enc_blk3, enc_blk4, enc_rest4, enc_length]
      have e : 2 * I.n * I.n = I.n * I.n + I.n * I.n := by ring
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨trivial, by rw [hwl]; omega, ⟨⟨p1.1, p1.2⟩, ⟨p2.1, p2.2⟩⟩, ?_⟩
      rw [S1_eq I w σ₁ hQ1, S2_eq I w σ₁ σ₂ hQ1 hQ2, S3_eq I w σ₂ hQ2]
      exact ht
  · rintro ⟨w, -, hV⟩
    rw [eval_VE] at hV
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨hlen, -, ⟨⟨hr0, hc0⟩, ⟨hr1, hc1⟩⟩, hV4⟩ := hV
    obtain ⟨I, rfl⟩ := decode x hlen
    simp only [enc_blk1, enc_blk2, enc_blk3, enc_blk4, enc_rest4] at hr0 hc0 hr1 hc1 hV4
    obtain ⟨σ₁, hQ1⟩ := (perm_iff I.n 0 w).mp ⟨hr0, hc0⟩
    obtain ⟨σ₂, hQ2⟩ := (perm_iff I.n (I.n * I.n) w).mp ⟨hr1, hc1⟩
    rw [S1_eq I w σ₁ hQ1, S2_eq I w σ₁ σ₂ hQ1 hQ2, S3_eq I w σ₂ hQ2] at hV4
    exact ⟨I, rfl, σ₁, σ₂, hV4⟩


end Mem

open Mem in
/-- **Membership in NP.** The witness is the pair of permutation matrices. -/
theorem wmLang_mem_NP : WMLang ∈ NP :=
  PEqualNP.MetaComplexity.Helpers.Machines.np_of_verifier WMLang (fun p => VE.eval (pack p.1 p.2))
    (Polynomial.C 2 * Polynomial.X)
    (PEqualNP.Library.Machines.cpt_comp PEqualNP.MetaComplexity.Helpers.Machines.cpt_pack
      (PEqualNP.MetaComplexity.Helpers.Machines.cpt_dec_of_bit bt_VE))
    correct

end WeightMatching
