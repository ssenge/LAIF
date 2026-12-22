import Mathlib
import CongestTools

/-!
# Values of finite types as messages

* `enc` writes a value of a finite type `α` as a message of `nbits α = ⌈log₂ |α|⌉` bits, and
  `dec` reads it back (`dec_enc`).
* `piece_join`: the pieces of a joined message are the parts it was joined from.
* `nbits_le`: `nbits α ≤ b` whenever `|α| ≤ 2 ^ b`.
-/

namespace CongestCode

open Cslib.Congest CongestTools

/-- Messages of `b` bits as numbers below `2 ^ b`. -/
def msgEquiv (b : ℕ) : Msg b ≃ Fin (2 ^ b) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The number of bits for the values of a finite type. -/
noncomputable def nbits (α : Type) [Fintype α] : ℕ := Nat.clog 2 (Fintype.card α)

/-- A value as a message. -/
noncomputable def enc {α : Type} [Fintype α] (a : α) : Msg (nbits α) :=
  (msgEquiv _).symm ⟨(Fintype.equivFin α a).1,
    lt_of_lt_of_le (Fintype.equivFin α a).2 (Nat.le_pow_clog one_lt_two _)⟩

/-- A message read back as a value. -/
noncomputable def dec {α : Type} [Fintype α] [Inhabited α] (m : Msg (nbits α)) : α :=
  if h : (msgEquiv _ m).1 < Fintype.card α then (Fintype.equivFin α).symm ⟨_, h⟩ else default

theorem dec_enc {α : Type} [Fintype α] [Inhabited α] (a : α) : dec (enc a) = a := by
  simp only [dec, enc, Equiv.apply_symm_apply, Fin.is_lt, dite_true, Fin.eta,
    Equiv.symm_apply_apply]

theorem nbits_le {α : Type} [Fintype α] {b : ℕ} (h : Fintype.card α ≤ 2 ^ b) : nbits α ≤ b :=
  Nat.clog_le_of_le_pow h

theorem piece_join {B k : ℕ} (c : Fin k → Msg B) (j : Fin k) : piece (join c) j = c j := by
  funext b
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) b.2
  have h1 : (j.1 * B + b.1) / B = j.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt b.2, zero_add]
  have h2 : (j.1 * B + b.1) % B = b.1 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]
  simp only [piece, join, h1, h2, Fin.eta]

end CongestCode

namespace CongestCode

open Cslib.Congest CongestTools SimpleGraph

/-- An algorithm whose messages are values of a type `α`; it has the same synchronous rounds as
the algorithms of the message model. -/
structure TAlg (V I σ α : Type) where
  init : V → I → σ
  send : V → σ → V → α
  step : V → σ → (V → Option α) → σ
  out : V → σ → Bool

namespace TAlg

variable {V I σ α : Type}

/-- The state of every node after `t` rounds. -/
def run (A : TAlg V I σ α) (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → I) : ℕ → V → σ
  | 0 => fun v => A.init v (inp v)
  | t + 1 => fun v => A.step v (A.run G inp t v)
      (fun w => if G.Adj w v then some (A.send w (A.run G inp t w) v) else none)

/-- Every message of a node is the same for all neighbours. -/
def IsBroadcast (A : TAlg V I σ α) : Prop := ∀ v s w w', A.send v s w = A.send v s w'

/-- An algorithm whose messages are `k` values of a finite type `β`, in the message model with
`nbits β * k` bits. -/
noncomputable def toBits {β : Type} [Fintype β] [Inhabited β] {k : ℕ} (A : TAlg V I σ (Fin k → β)) :
    Algorithm V I σ (nbits β * k) where
  init := A.init
  send v s w := join (fun j => enc (A.send v s w j))
  step v s m := A.step v s (fun w => (m w).map (fun c j => dec (piece c j)))
  out := A.out

theorem toBits_run {β : Type} [Fintype β] [Inhabited β] {k : ℕ} (A : TAlg V I σ (Fin k → β))
    (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → I) :
    ∀ t v, (toBits A).run G inp t v = A.run G inp t v
  | 0, v => rfl
  | t + 1, v => by
    simp only [Algorithm.run, run, toBits_run A G inp t]
    simp only [toBits]
    congr 1
    funext w
    split_ifs
    · simp only [Option.map_some, piece_join, dec_enc]
    · rfl

theorem toBits_broadcast {β : Type} [Fintype β] [Inhabited β] {k : ℕ} (A : TAlg V I σ (Fin k → β))
    (h : A.IsBroadcast) : CongestTools.IsBroadcast (toBits A) := by
  intro v s w w'
  simp only [toBits, h v s w w']

end TAlg

/-! ## Keeping data along -/

/-- Run `A` on the second part of the input and keep the first part. -/
def carry {V I σ X : Type} {B : ℕ} (A : Algorithm V I σ B) : Algorithm V (X × I) (X × σ) B where
  init v i := (i.1, A.init v i.2)
  send v s w := A.send v s.2 w
  step v s m := (s.1, A.step v s.2 m)
  out v s := A.out v s.2

theorem carry_run {V I σ X : Type} {B : ℕ} (A : Algorithm V I σ B) (G : SimpleGraph V)
    [DecidableRel G.Adj] (inp : V → X × I) :
    ∀ t v, (carry A).run G inp t v = ((inp v).1, A.run G (fun u => (inp u).2) t v)
  | 0, v => rfl
  | t + 1, v => by
    simp only [Algorithm.run, carry_run A G inp t]
    rfl

theorem carry_broadcast {V I σ X : Type} {B : ℕ} (A : Algorithm V I σ B) (h : IsBroadcast A) :
    IsBroadcast (carry (X := X) A) := fun v s w w' => h v s.2 w w'

/-- Run `A` and keep the input. -/
def keep {V I σ : Type} {B : ℕ} (A : Algorithm V I σ B) : Algorithm V I (I × σ) B where
  init v i := (i, A.init v i)
  send v s w := A.send v s.2 w
  step v s m := (s.1, A.step v s.2 m)
  out v s := A.out v s.2

theorem keep_run {V I σ : Type} {B : ℕ} (A : Algorithm V I σ B) (G : SimpleGraph V)
    [DecidableRel G.Adj] (inp : V → I) :
    ∀ t v, (keep A).run G inp t v = (inp v, A.run G inp t v)
  | 0, v => rfl
  | t + 1, v => by
    simp only [Algorithm.run, keep_run A G inp t]
    rfl

theorem keep_broadcast {V I σ : Type} {B : ℕ} (A : Algorithm V I σ B) (h : IsBroadcast A) :
    IsBroadcast (keep A) := fun v s w w' => h v s.2 w w'

end CongestCode
