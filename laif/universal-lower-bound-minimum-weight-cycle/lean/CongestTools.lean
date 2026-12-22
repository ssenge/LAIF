import Mathlib
import Cslib.Computability.Distributed.Congest.LowerBound

/-!
# Composition and message splitting in the message model

* `seq A₀ r₀ g A₁` runs `A₀` for `r₀` rounds and then `A₁`, whose input at a node is `g` of the
  state of `A₀` there (`seq_run`).
* `pad A B'` runs an algorithm with `B`-bit messages with `B'`-bit messages for `B ≤ B'`
  (`pad_run`).
* `split A hk` runs an algorithm with `B * k`-bit messages with `B`-bit messages, `k` rounds for
  each round (`split_run`).

All three keep broadcast algorithms, in which every message of a node goes to all neighbours
alike (`IsBroadcast`).
-/

namespace CongestTools

open Cslib.Congest SimpleGraph

variable {V : Type} {I : Type}

/-- Every message of a node is the same for all neighbours. -/
def IsBroadcast {σ : Type} {B : ℕ} (A : Algorithm V I σ B) : Prop :=
  ∀ v s w w', A.send v s w = A.send v s w'

/-! ## Sequential composition -/

/-- Run `A₀` for `r₀` rounds, then `A₁` with input `g v s₀` at `v`. -/
def seq {σ₀ σ₁ J : Type} {B : ℕ} (A₀ : Algorithm V I σ₀ B) (r₀ : ℕ) (g : V → σ₀ → J)
    (A₁ : Algorithm V J σ₁ B) : Algorithm V I (ℕ × σ₀ × σ₁) B where
  init v i := (0, A₀.init v i, A₁.init v (g v (A₀.init v i)))
  send v s w := if s.1 < r₀ then A₀.send v s.2.1 w else A₁.send v s.2.2 w
  step v s m :=
    if s.1 < r₀ then (s.1 + 1, A₀.step v s.2.1 m, A₁.init v (g v (A₀.step v s.2.1 m)))
    else (s.1 + 1, s.2.1, A₁.step v s.2.2 m)
  out v s := A₁.out v s.2.2

section Seq

variable {σ₀ σ₁ J : Type} {B : ℕ} (A₀ : Algorithm V I σ₀ B) (r₀ : ℕ) (g : V → σ₀ → J)
  (A₁ : Algorithm V J σ₁ B) (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → I)

theorem seq_run_pre : ∀ t, t ≤ r₀ → ∀ v, (seq A₀ r₀ g A₁).run G inp t v =
    (t, A₀.run G inp t v, A₁.init v (g v (A₀.run G inp t v)))
  | 0, _, v => rfl
  | t + 1, ht, v => by
    have ih := seq_run_pre t (by omega)
    simp only [Algorithm.run, ih]
    simp only [seq, if_pos (show t < r₀ by omega)]

/-- After `r₀ + t` rounds, `A₀` has run `r₀` rounds and `A₁` has run `t` rounds. -/
theorem seq_run : ∀ t v, (seq A₀ r₀ g A₁).run G inp (r₀ + t) v =
    (r₀ + t, A₀.run G inp r₀ v, A₁.run G (fun u => g u (A₀.run G inp r₀ u)) t v)
  | 0, v => by rw [Nat.add_zero, seq_run_pre A₀ r₀ g A₁ G inp r₀ le_rfl]; rfl
  | t + 1, v => by
    have ih := seq_run t
    rw [← Nat.add_assoc]
    simp only [Algorithm.run, ih]
    simp only [seq, if_neg (show ¬ r₀ + t < r₀ by omega)]

theorem seq_out (t : ℕ) (v : V) :
    (seq A₀ r₀ g A₁).out v ((seq A₀ r₀ g A₁).run G inp (r₀ + t) v) =
      A₁.out v (A₁.run G (fun u => g u (A₀.run G inp r₀ u)) t v) := by
  rw [seq_run]; rfl

theorem seq_broadcast (h₀ : IsBroadcast A₀) (h₁ : IsBroadcast A₁) :
    IsBroadcast (seq A₀ r₀ g A₁) := by
  intro v s w w'
  simp only [seq]
  split_ifs
  · exact h₀ _ _ _ _
  · exact h₁ _ _ _ _

end Seq

/-! ## Padding -/

/-- Run an algorithm with `B`-bit messages with `B'`-bit messages. -/
def pad {σ : Type} {B : ℕ} (A : Algorithm V I σ B) (B' : ℕ) (hB : B ≤ B') :
    Algorithm V I σ B' where
  init := A.init
  send v s w := fun i => if h : i.1 < B then A.send v s w ⟨i.1, h⟩ else false
  step v s m := A.step v s (fun w => (m w).map (fun c i => c ⟨i.1, lt_of_lt_of_le i.2 hB⟩))
  out := A.out

theorem pad_run {σ : Type} {B : ℕ} (A : Algorithm V I σ B) (B' : ℕ) (hB : B ≤ B')
    (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → I) :
    ∀ t v, (pad A B' hB).run G inp t v = A.run G inp t v
  | 0, v => rfl
  | t + 1, v => by
    simp only [Algorithm.run, pad_run A B' hB G inp t]
    simp only [pad]
    congr 1
    funext w
    split_ifs
    · simp
    · rfl

theorem pad_broadcast {σ : Type} {B : ℕ} (A : Algorithm V I σ B) (B' : ℕ) (hB : B ≤ B')
    (h : IsBroadcast A) : IsBroadcast (pad A B' hB) := by
  intro v s w w'
  simp only [pad, h v s w w']

/-! ## Splitting messages -/

/-- Piece `j` of a message of `B * k` bits. -/
def piece {B k : ℕ} (m : Msg (B * k)) (j : Fin k) : Msg B :=
  fun b => m ⟨j.1 * B + b.1, by
    have := j.2; have := b.2
    calc j.1 * B + b.1 < j.1 * B + B := by omega
      _ = (j.1 + 1) * B := by ring
      _ ≤ k * B := Nat.mul_le_mul_right _ (by omega)
      _ = B * k := by ring⟩

/-- The message of `B * k` bits made from its pieces. -/
def join {B k : ℕ} (c : Fin k → Msg B) : Msg (B * k) :=
  fun i =>
    have hi : i.1 < B * k := i.2
    have hB : 0 < B := Nat.pos_of_ne_zero (fun h => by subst h; simp at hi)
    c ⟨i.1 / B, (Nat.div_lt_iff_lt_mul hB).mpr (lt_of_lt_of_eq hi (mul_comm B k))⟩
      ⟨i.1 % B, Nat.mod_lt _ hB⟩

theorem join_piece {B k : ℕ} (m : Msg (B * k)) : join (piece m) = m := by
  funext i
  exact congrArg m (Fin.ext (Nat.div_add_mod' i.1 B))

/-- Run an algorithm with `B * k`-bit messages with `B`-bit messages: round `t` of `A` takes the
rounds `k t, …, k t + k - 1`, in round `k t + j` every node sends piece `j`, and in the last of
them every node applies the step of `A` to the joined messages. -/
def split {σ : Type} {B k : ℕ} (A : Algorithm V I σ (B * k)) (hk : 0 < k) :
    Algorithm V I (σ × ℕ × (V → Fin k → Msg B)) B where
  init v i := (A.init v i, 0, fun _ _ => fun _ => false)
  send v s w := piece (A.send v s.1 w) ⟨s.2.1 % k, Nat.mod_lt _ hk⟩
  step v s m :=
    let buf : V → Fin k → Msg B := fun w i =>
      if i.1 = s.2.1 % k then (match m w with | some c => c | none => s.2.2 w i) else s.2.2 w i
    if s.2.1 + 1 < k then (s.1, s.2.1 + 1, buf)
    else (A.step v s.1 (fun w => (m w).map (fun _ => join (buf w))), 0, buf)
  out v s := A.out v s.1

section Split

variable {σ : Type} {B k : ℕ} (A : Algorithm V I σ (B * k)) (hk : 0 < k)
  (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → I)

/-- One round of `split`. -/
theorem split_step (n j : ℕ) (hj : j < k) (s : V → σ)
    (hs : ∀ u, ((split A hk).run G inp n u).1 = s u ∧ ((split A hk).run G inp n u).2.1 = j)
    (v : V) :
    (∀ w, G.Adj w v → ((split A hk).run G inp (n + 1) v).2.2 w ⟨j, hj⟩ =
      piece (A.send w (s w) v) ⟨j, hj⟩) ∧
    (∀ w (i : Fin k), i.1 ≠ j →
      ((split A hk).run G inp (n + 1) v).2.2 w i = ((split A hk).run G inp n v).2.2 w i) ∧
    (j + 1 < k → ((split A hk).run G inp (n + 1) v).1 = s v ∧
      ((split A hk).run G inp (n + 1) v).2.1 = j + 1) ∧
    (¬ j + 1 < k → ((split A hk).run G inp (n + 1) v).1 = A.step v (s v)
        (fun w => if G.Adj w v then
          some (join (((split A hk).run G inp (n + 1) v).2.2 w)) else none) ∧
      ((split A hk).run G inp (n + 1) v).2.1 = 0) := by
  have hm : j % k = j := Nat.mod_eq_of_lt hj
  have hrun : (split A hk).run G inp (n + 1) v = (split A hk).step v ((split A hk).run G inp n v)
      (fun w => if G.Adj w v then
        some ((split A hk).send w ((split A hk).run G inp n w) v) else none) := rfl
  have hsend : ∀ w, (split A hk).send w ((split A hk).run G inp n w) v =
      piece (A.send w (s w) v) ⟨j, hj⟩ := by
    intro w
    show piece (A.send w ((split A hk).run G inp n w).1 v)
      ⟨((split A hk).run G inp n w).2.1 % k, _⟩ = _
    simp only [(hs w).1, (hs w).2, hm]
  have hstep : ∀ (st : σ × ℕ × (V → Fin k → Msg B)) (m : V → Option (Msg B)),
      (split A hk).step v st m =
        if st.2.1 + 1 < k then (st.1, st.2.1 + 1, fun w i =>
          if i.1 = st.2.1 % k then (match m w with | some c => c | none => st.2.2 w i) else st.2.2 w i)
        else (A.step v st.1 (fun w => (m w).map (fun _ => join (fun i =>
          if i.1 = st.2.1 % k then (match m w with | some c => c | none => st.2.2 w i)
          else st.2.2 w i))), 0, fun w i =>
          if i.1 = st.2.1 % k then (match m w with | some c => c | none => st.2.2 w i) else st.2.2 w i) :=
    fun _ _ => rfl
  rw [hrun, hstep]
  simp only [hsend, (hs v).1, (hs v).2, hm]
  refine ⟨fun w hw => ?_, fun w i hi => ?_, fun h => ?_, fun h => ?_⟩
  · split_ifs <;> simp [hw]
  · split_ifs <;> simp_all
  · rw [if_pos h]; exact ⟨rfl, rfl⟩
  · rw [if_neg h]
    refine ⟨?_, rfl⟩
    dsimp only
    congr 1
    funext w
    by_cases hw : G.Adj w v <;> simp [hw]

/-- Inside round `t` of `A`: after `k t + j` rounds the state of `A` is `A.run t`, the counter is
`j`, and the pieces `0, …, j - 1` of the messages of all neighbours are stored. -/
def Inv (t j : ℕ) : Prop :=
  ∀ v, ((split A hk).run G inp (k * t + j) v).1 = A.run G inp t v ∧
    ((split A hk).run G inp (k * t + j) v).2.1 = j ∧
    ∀ w, G.Adj w v → ∀ i : Fin k, i.1 < j →
      ((split A hk).run G inp (k * t + j) v).2.2 w i = piece (A.send w (A.run G inp t w) v) i

theorem inv_zero : Inv A hk G inp 0 0 := fun _ => ⟨rfl, rfl, fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem inv_succ {t j : ℕ} (h : Inv A hk G inp t j) (hj : j + 1 < k) : Inv A hk G inp t (j + 1) := by
  intro v
  obtain ⟨h1, h2, h3, -⟩ := split_step A hk G inp (k * t + j) j (by omega) (fun u => A.run G inp t u)
    (fun u => ⟨(h u).1, (h u).2.1⟩) v
  obtain ⟨h4, h5⟩ := h3 hj
  rw [← Nat.add_assoc]
  refine ⟨h4, h5, fun w hw i hi => ?_⟩
  by_cases hij : i.1 = j
  · have : i = ⟨j, by omega⟩ := Fin.ext hij
    rw [this]; exact h1 w hw
  · rw [h2 w i hij]; exact (h v).2.2 w hw i (by omega)

theorem inv_block {t : ℕ} (h : Inv A hk G inp t (k - 1)) : Inv A hk G inp (t + 1) 0 := by
  intro v
  obtain ⟨h1, h2, -, h3⟩ := split_step A hk G inp (k * t + (k - 1)) (k - 1) (by omega)
    (fun u => A.run G inp t u) (fun u => ⟨(h u).1, (h u).2.1⟩) v
  obtain ⟨h4, h5⟩ := h3 (by omega)
  have he : k * (t + 1) + 0 = k * t + (k - 1) + 1 := by rw [Nat.mul_succ]; omega
  rw [he]
  refine ⟨?_, h5, fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [h4, show A.run G inp (t + 1) v = A.step v (A.run G inp t v)
    (fun w => if G.Adj w v then some (A.send w (A.run G inp t w) v) else none) from rfl]
  congr 1
  funext w
  by_cases hw : G.Adj w v
  · simp only [hw, if_true, Option.some.injEq]
    have : ((split A hk).run G inp (k * t + (k - 1) + 1) v).2.2 w =
        piece (A.send w (A.run G inp t w) v) := by
      funext i
      by_cases hij : i.1 = k - 1
      · have : i = ⟨k - 1, by omega⟩ := Fin.ext hij
        rw [this]; exact h1 w hw
      · rw [h2 w i hij]; exact (h v).2.2 w hw i (by omega)
    rw [this, join_piece]
  · simp [hw]

theorem inv_all : ∀ t j, j < k → Inv A hk G inp t j := by
  have inner : ∀ t, Inv A hk G inp t 0 → ∀ j, j < k → Inv A hk G inp t j := by
    intro t h0 j
    induction j with
    | zero => intro _; exact h0
    | succ j ih => intro hj; exact inv_succ A hk G inp (ih (by omega)) hj
  intro t
  induction t with
  | zero => exact inner 0 (inv_zero A hk G inp)
  | succ t ih => exact inner (t + 1) (inv_block A hk G inp (ih (k - 1) (by omega)))

/-- After `k t` rounds, `split A k` holds the state of `A` after `t` rounds. -/
theorem split_run (t : ℕ) (v : V) : ((split A hk).run G inp (k * t) v).1 = A.run G inp t v :=
  (inv_all A hk G inp t 0 hk v).1

theorem split_out (t : ℕ) (v : V) :
    (split A hk).out v ((split A hk).run G inp (k * t) v) = A.out v (A.run G inp t v) := by
  show A.out v ((split A hk).run G inp (k * t) v).1 = _
  rw [split_run]

theorem split_broadcast (h : IsBroadcast A) : IsBroadcast (split A hk) := by
  intro v s w w'
  simp only [split, h v s.1 w w']

end Split

end CongestTools
