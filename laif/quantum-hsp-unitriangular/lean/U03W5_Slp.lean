import Mathlib
import U03M3_Comp

/-!
# Straight-line reversible programs

A program is a list of steps; step number `i` writes a fresh wire with a Boolean function of earlier wires
(conjunction, exclusive or, negation, constants). It is compiled to Toffoli, CNOT and X gates acting on wires
that start clean, the wire values are computed by `evalS`, and the compute-copy-uncompute construction yields a
`Cap` statement.
-/

namespace U03W5
open Targets U03M3

/-- Steps of a straight-line program. -/
inductive St
  | and (a b : ℕ)
  | xor (a b : ℕ)
  | not (a : ℕ)
  | one
  | zero

namespace St

/-- Value written by a step, given the current wire values. -/
def val : St → (ℕ → Bool) → Bool
  | and a b, ev => ev a && ev b
  | xor a b, ev => Bool.xor (ev a) (ev b)
  | not a, ev => !ev a
  | one, _ => true
  | zero, _ => false

/-- A step written at wire `t` only reads wires before `t`. -/
def Ok (t : ℕ) : St → Prop
  | and a b => a < t ∧ b < t
  | xor a b => a < t ∧ b < t
  | not a => a < t
  | one => True
  | zero => True

end St

/-- Wire `t` as a qubit of `m` qubits (wires are taken modulo `m`). -/
def fo (m : ℕ) [NeZero m] (t : ℕ) : Fin m := ⟨t % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

theorem fo_val {m : ℕ} [NeZero m] {t : ℕ} (h : t < m) : (fo m t).val = t := Nat.mod_eq_of_lt h

/-- Gates of a step written at wire `t`. -/
def St.gates (m : ℕ) [NeZero m] (t : ℕ) : St → List (CG m)
  | .and a b => if a = b then [CG.cnot (fo m a) (fo m t)] else [CG.ccx (fo m a) (fo m b) (fo m t)]
  | .xor a b => [CG.cnot (fo m a) (fo m t), CG.cnot (fo m b) (fo m t)]
  | .not a => [CG.cnot (fo m a) (fo m t), CG.x (fo m t)]
  | .one => [CG.x (fo m t)]
  | .zero => []

/-- Wire values of a basis state. -/
def vl {m : ℕ} (b : Bits m) : ℕ → Bool := fun q => if h : q < m then b ⟨q, h⟩ else false

/-- Values of all wires after running the steps `S` from wire `t` on. -/
def evalS : (ℕ → Bool) → ℕ → List St → (ℕ → Bool)
  | ev, _, [] => ev
  | ev, t, s :: S => evalS (Function.update ev t (s.val ev)) (t + 1) S

/-- All steps only read earlier wires. -/
def OkS : ℕ → List St → Prop
  | _, [] => True
  | t, s :: S => s.Ok t ∧ OkS (t + 1) S

/-- Gates of a program starting at wire `t`. -/
def compS (m : ℕ) [NeZero m] : ℕ → List St → List (CG m)
  | _, [] => []
  | t, s :: S => s.gates m t ++ compS m (t + 1) S

theorem evalS_nil (ev : ℕ → Bool) (t : ℕ) : evalS ev t [] = ev := rfl
theorem evalS_cons (ev : ℕ → Bool) (t : ℕ) (s : St) (S : List St) :
    evalS ev t (s :: S) = evalS (Function.update ev t (s.val ev)) (t + 1) S := rfl

theorem evalS_append (ev : ℕ → Bool) (t : ℕ) (A B : List St) :
    evalS ev t (A ++ B) = evalS (evalS ev t A) (t + A.length) B := by
  induction A generalizing ev t with
  | nil => rfl
  | cons s A ih => simp only [List.cons_append, evalS_cons, ih, List.length_cons]; rw [Nat.add_assoc, Nat.add_comm 1]

theorem evalS_lt (ev : ℕ → Bool) (t : ℕ) (S : List St) {q : ℕ} (hq : q < t) : evalS ev t S q = ev q := by
  induction S generalizing ev t with
  | nil => rfl
  | cons s S ih =>
    rw [evalS_cons, ih _ _ (by omega), Function.update_of_ne (by omega)]

theorem evalS_ge (ev : ℕ → Bool) (t : ℕ) (S : List St) {q : ℕ} (hq : t + S.length ≤ q) :
    evalS ev t S q = ev q := by
  induction S generalizing ev t with
  | nil => rfl
  | cons s S ih =>
    simp only [List.length_cons] at hq
    rw [evalS_cons, ih _ _ (by omega), Function.update_of_ne (by omega)]

theorem OkS_append {t : ℕ} {A B : List St} : OkS t (A ++ B) ↔ OkS t A ∧ OkS (t + A.length) B := by
  induction A generalizing t with
  | nil => simp [OkS]
  | cons s A ih =>
    simp only [List.cons_append, OkS, ih, List.length_cons, and_assoc]
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem compS_append (m : ℕ) [NeZero m] (t : ℕ) (A B : List St) :
    compS m t (A ++ B) = compS m t A ++ compS m (t + A.length) B := by
  induction A generalizing t with
  | nil => rfl
  | cons s A ih =>
    simp only [List.cons_append, compS, ih, List.length_cons, List.append_assoc]
    rw [Nat.add_assoc, Nat.add_comm 1]

/-! ### Semantics of the gates -/

section
variable {m : ℕ} [NeZero m]

theorem vl_upd (b : Bits m) (i : Fin m) (v : Bool) :
    vl (Function.update b i v) = Function.update (vl b) i.val v := by
  funext q
  unfold vl
  by_cases h : q < m
  · by_cases hq : q = i.val
    · subst hq; simp [h]
    · have : (⟨q, h⟩ : Fin m) ≠ i := fun e => hq (by rw [← e])
      simp [h, Function.update_of_ne this, Function.update_of_ne hq]
  · have hq : q ≠ i.val := fun e => h (e ▸ i.2)
    simp [h, Function.update_of_ne hq]

theorem vl_fo {b : Bits m} {t : ℕ} (h : t < m) : b (fo m t) = vl b t := by
  unfold vl; rw [dif_pos h]; congr 1; exact Fin.ext (fo_val h)

theorem vl_cnot (b : Bits m) {a t : ℕ} (ha : a < m) (ht : t < m) :
    vl ((CG.cnot (fo m a) (fo m t)).eff b) = Function.update (vl b) t (xor (vl b t) (vl b a)) := by
  rw [CG.eff_eq, vl_upd]
  simp only [CG.tgt, CG.val, fo_val ht, vl_fo ht, vl_fo ha]

theorem vl_ccx (b : Bits m) {a c t : ℕ} (ha : a < m) (hc : c < m) (ht : t < m) :
    vl ((CG.ccx (fo m a) (fo m c) (fo m t)).eff b) =
      Function.update (vl b) t (xor (vl b t) (vl b a && vl b c)) := by
  rw [CG.eff_eq, vl_upd]
  simp only [CG.tgt, CG.val, fo_val ht, vl_fo ht, vl_fo ha, vl_fo hc]

theorem vl_x (b : Bits m) {t : ℕ} (ht : t < m) :
    vl ((CG.x (fo m t)).eff b) = Function.update (vl b) t (!vl b t) := by
  rw [CG.eff_eq, vl_upd]
  simp only [CG.tgt, CG.val, fo_val ht, vl_fo ht]
  simp

theorem vl_effC_gates {t : ℕ} (ht : t < m) (s : St) (hs : s.Ok t) (b : Bits m) (hb : vl b t = false) :
    vl (effC (s.gates m t) b) = Function.update (vl b) t (s.val (vl b)) := by
  cases s with
  | and a b' =>
    obtain ⟨ha, hb'⟩ := hs
    have ha' : a < m := by omega
    have hb'' : b' < m := by omega
    by_cases hab : a = b'
    · subst hab
      simp only [St.gates, ite_true, effC, List.foldl_cons, List.foldl_nil]
      rw [vl_cnot b ha' ht]
      simp [hb, St.val]
    · simp only [St.gates, hab, ite_false, effC, List.foldl_cons, List.foldl_nil]
      rw [vl_ccx b ha' hb'' ht]
      simp [hb, St.val]
  | xor a b' =>
    obtain ⟨ha, hb'⟩ := hs
    have ha' : a < m := by omega
    have hb'' : b' < m := by omega
    simp only [St.gates, effC, List.foldl_cons, List.foldl_nil]
    rw [vl_cnot _ hb'' ht, vl_cnot b ha' ht]
    funext q
    by_cases hq : q = t
    · subst hq; simp [hb, St.val, Function.update_of_ne (show b' ≠ q by omega)]
    · simp [Function.update_of_ne hq]
  | not a =>
    simp only [St.Ok] at hs
    have ha' : a < m := by omega
    simp only [St.gates, effC, List.foldl_cons, List.foldl_nil]
    rw [vl_x _ ht, vl_cnot b ha' ht]
    funext q
    by_cases hq : q = t
    · subst hq; simp [hb, St.val]
    · simp [Function.update_of_ne hq, St.val]
  | one =>
    simp only [St.gates, effC, List.foldl_cons, List.foldl_nil]
    rw [vl_x _ ht]
    funext q
    by_cases hq : q = t
    · subst hq; simp [hb, St.val]
    · simp [Function.update_of_ne hq, St.val]
  | zero =>
    simp only [St.gates, effC, List.foldl_nil]
    funext q
    by_cases hq : q = t
    · subst hq; simp [hb, St.val]
    · simp [Function.update_of_ne hq, St.val]

theorem compS_correct (S : List St) : ∀ (t : ℕ), OkS t S → t + S.length ≤ m → ∀ b : Bits m,
    (∀ q, t ≤ q → q < t + S.length → vl b q = false) → vl (effC (compS m t S) b) = evalS (vl b) t S := by
  induction S with
  | nil => intro t _ _ b _; rfl
  | cons s S ih =>
    intro t hok hlen b hz
    simp only [List.length_cons] at hlen
    rw [compS, effC_append, evalS_cons]
    have h1 := vl_effC_gates (show t < m by omega) s hok.1 b (hz t le_rfl (by simp))
    rw [← h1]
    apply ih (t + 1) hok.2 (by omega)
    intro q hq hq2
    rw [h1, Function.update_of_ne (show q ≠ t by omega)]
    exact hz q (by omega) (by simp at hq2 ⊢; omega)

theorem St.val_congr {s : St} {t : ℕ} (hs : s.Ok t) {ev ev' : ℕ → Bool} (h : ∀ q, q < t → ev q = ev' q) :
    s.val ev = s.val ev' := by
  cases s <;> simp only [St.Ok, St.val] at hs ⊢
  · rw [h _ hs.1, h _ hs.2]
  · rw [h _ hs.1, h _ hs.2]
  · rw [h _ hs]

theorem evalS_congr (S : List St) : ∀ (t : ℕ) (ev ev' : ℕ → Bool), OkS t S → (∀ q, q < t → ev q = ev' q) →
    ∀ q, q < t + S.length → evalS ev t S q = evalS ev' t S q := by
  induction S with
  | nil => intro t ev ev' _ h q hq; exact h q (by simpa using hq)
  | cons s S ih =>
    intro t ev ev' hok h q hq
    rw [evalS_cons, evalS_cons]
    refine ih (t + 1) _ _ hok.2 ?_ q (by simp at hq; omega)
    intro q' hq'
    by_cases e : q' = t
    · subst e; simp [St.val_congr hok.1 h]
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h q' (by omega)

theorem gates_length_le (t : ℕ) (s : St) : (s.gates m t).length ≤ 2 := by
  cases s <;> simp only [St.gates] <;> (try split_ifs) <;> simp

theorem compS_length_le (S : List St) : ∀ t : ℕ, (compS m t S).length ≤ 2 * S.length := by
  induction S with
  | nil => intro t; simp [compS]
  | cons s S ih =>
    intro t
    simp only [compS, List.length_append, List.length_cons]
    have := gates_length_le (m := m) t s
    have := ih (t + 1)
    omega

theorem compS_prop (S : List St) (B : ℕ) (P : CG m → Prop)
    (hP : ∀ t, ∀ s : St, s.Ok t → t < B → ∀ g ∈ s.gates m t, P g) :
    ∀ t : ℕ, OkS t S → t + S.length ≤ B → ∀ g ∈ compS m t S, P g := by
  induction S with
  | nil => intro t _ _ g hg; simp [compS] at hg
  | cons s S ih =>
    intro t hok hlen g hg
    simp only [List.length_cons] at hlen
    rw [compS, List.mem_append] at hg
    rcases hg with hg | hg
    · exact hP t s hok.1 (by omega) g hg
    · exact ih (t + 1) hok.2 (by omega) g hg

theorem fo_ne {a t : ℕ} (ha : a < m) (ht : t < m) (h : a ≠ t) : fo m a ≠ fo m t := by
  intro e; have := congrArg Fin.val e; rw [fo_val ha, fo_val ht] at this; exact h this

/-- Gates of a program are well formed. -/
theorem compS_wf (S : List St) (B : ℕ) (hB : B ≤ m) :
    ∀ t : ℕ, OkS t S → t + S.length ≤ B → ∀ g ∈ compS m t S, g.WF := by
  apply compS_prop S B
  intro t s hs htB g hg
  have ht : t < m := by omega
  cases s with
  | and a b =>
    obtain ⟨ha, hb⟩ := hs
    by_cases hab : a = b
    · simp only [St.gates, hab, ite_true, List.mem_singleton] at hg
      subst hg; exact fo_ne (by omega) ht (by omega)
    · simp only [St.gates, hab, ite_false, List.mem_singleton] at hg
      subst hg
      exact ⟨fo_ne (by omega) (by omega) hab, fo_ne (by omega) ht (by omega), fo_ne (by omega) ht (by omega)⟩
  | xor a b =>
    obtain ⟨ha, hb⟩ := hs
    simp only [St.gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact fo_ne (by omega) ht (by omega)
    · exact fo_ne (by omega) ht (by omega)
  | not a =>
    simp only [St.gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact fo_ne (by simp only [St.Ok] at hs; omega) ht (by simp only [St.Ok] at hs; omega)
    · trivial
  | one =>
    simp only [St.gates, List.mem_singleton] at hg
    subst hg; trivial
  | zero => simp [St.gates] at hg

theorem compS_in (S : List St) (B : ℕ) (hB : B ≤ m) (P : Fin m → Prop) (hP : ∀ q : ℕ, q < B → P (fo m q)) :
    ∀ t : ℕ, OkS t S → t + S.length ≤ B → ∀ g ∈ compS m t S, g.In P := by
  apply compS_prop S B
  intro t s hs htB g hg
  have ht : t < B := htB
  cases s with
  | and a b =>
    obtain ⟨ha, hb⟩ := hs
    by_cases hab : a = b
    · simp only [St.gates, hab, ite_true, List.mem_singleton] at hg
      subst hg
      refine ⟨hP _ ht, ?_⟩
      intro q hq; simp [CG.ctl] at hq; subst hq; exact hP _ (by omega)
    · simp only [St.gates, hab, ite_false, List.mem_singleton] at hg
      subst hg
      refine ⟨hP _ ht, ?_⟩
      intro q hq; simp [CG.ctl] at hq; rcases hq with rfl | rfl <;> exact hP _ (by omega)
  | xor a b =>
    obtain ⟨ha, hb⟩ := hs
    simp only [St.gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> refine ⟨hP _ ht, ?_⟩ <;> intro q hq <;> simp [CG.ctl] at hq <;> subst hq <;>
      exact hP _ (by omega)
  | not a =>
    simp only [St.Ok] at hs
    simp only [St.gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨hP _ ht, ?_⟩
      intro q hq; simp [CG.ctl] at hq; subst hq; exact hP _ (by omega)
    · exact ⟨hP _ ht, fun q hq => by simp [CG.ctl] at hq⟩
  | one =>
    simp only [St.gates, List.mem_singleton] at hg
    subst hg; exact ⟨hP _ ht, fun q hq => by simp [CG.ctl] at hq⟩
  | zero => simp [St.gates] at hg

end

/-- Compute, copy, uncompute: a straight-line program with outputs read from wires `r j` gives a `Cap`. -/
theorem slp_cap {a k : ℕ} (S : List St) (hok : OkS a S) (r : Fin k → ℕ) (hr : ∀ j, r j < a + S.length)
    (F : (Fin a → Bool) → (Fin k → Bool))
    (hF : ∀ v : Fin a → Bool, ∀ j,
      evalS (fun q => if h : q < a then v ⟨q, h⟩ else false) a S (r j) = F v j) :
    Cap F (a + S.length + k + 1) (2 * (2 * S.length) + k) := by
  set m := a + S.length + k + 1 with hm
  haveI : NeZero m := ⟨Nat.succ_ne_zero _⟩
  let inp : Fin a → Fin m := fun i => fo m i.val
  let out : Fin k → Fin m := fun j => fo m (a + S.length + j.val)
  have hinp : ∀ i : Fin a, (inp i).val = i.val := fun i => fo_val (by have := i.2; omega)
  have hout : ∀ j : Fin k, (out j).val = a + S.length + j.val := fun j => fo_val (by have := j.2; omega)
  have hI : Function.Injective inp := fun i i' h => Fin.ext (by
    have := congrArg Fin.val h; rwa [hinp, hinp] at this)
  have hO : Function.Injective out := fun j j' h => Fin.ext (by
    have := congrArg Fin.val h; rw [hout, hout] at this; omega)
  have hd : ∀ i j, inp i ≠ out j := fun i j h => by
    have := congrArg Fin.val h; rw [hinp, hout] at this; have := i.2; omega
  let A : List (CG m) := compS m a S
  let cp : List (CG m) := (List.finRange k).flatMap (fun j => [CG.cnot (fo m (r j)) (out j)])
  have hAwf : ∀ g ∈ A, g.WF := compS_wf S (a + S.length) (by omega) a hok le_rfl
  have hAin : ∀ g ∈ A, g.In (fun q => ∀ j, out j ≠ q) := by
    refine compS_in S (a + S.length) (by omega) _ ?_ a hok le_rfl
    intro q hq
    show ∀ j, out j ≠ fo m q
    intro j h
    have := congrArg Fin.val h; rw [hout, fo_val (by omega)] at this; omega
  have hcpwf : ∀ g ∈ cp, g.WF := by
    intro g hg
    simp only [cp, List.mem_flatMap, List.mem_singleton] at hg
    obtain ⟨j, _, rfl⟩ := hg
    have := hr j
    exact fo_ne (by omega) (by have := j.2; omega) (by have := j.2; omega)
  refine ⟨m, A ++ cp ++ A.reverse, inp, out, ?_, hI, hO, hd, le_rfl, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_reverse] at hg
    rcases hg with (hg | hg) | hg
    · exact hAwf g hg
    · exact hcpwf g hg
    · exact hAwf g hg
  · simp only [List.length_append, List.length_reverse, cp, List.length_flatMap]
    have := compS_length_le (m := m) S a
    simp [A]
    omega
  · intro b hb
    set v : Fin a → Bool := fun i => b (inp i) with hv
    have hz : ∀ q, a ≤ q → q < a + S.length → vl b q = false := by
      intro q h1 h2
      have hqm : q < m := by omega
      rw [← vl_fo hqm]
      refine hb (fo m q) ⟨?_, ?_⟩
      · intro i h; have := congrArg Fin.val h; rw [hinp, fo_val hqm] at this; have := i.2; omega
      · intro j h; have := congrArg Fin.val h; rw [hout, fo_val hqm] at this; omega
    have hc := compS_correct S a hok (by omega) b hz
    set c := effC A b with hcdef
    have hvl : ∀ j, vl c (r j) = F v j := by
      intro j
      rw [hc, ← hF v j]
      apply evalS_congr S a _ _ hok _ _ (hr j)
      intro q hq
      unfold vl
      rw [dif_pos (by omega : q < m), dif_pos hq]
      simp only [hv, hinp]
      congr 1
      exact Fin.ext (by simp [hinp])
    have hcp : effC cp c = xr out (fun j => c (fo m (r j))) c := by
      have := effC_blocks out hO (fun j => [CG.cnot (fo m (r j)) (out j)]) (fun j b => b (fo m (r j)))
        (by intro j b; simp [effC, CG.eff]) (by
          intro j b b' h
          apply h
          intro j' e
          have := congrArg Fin.val e
          rw [hout, fo_val (by have := hr j; omega)] at this
          have := hr j; omega) (List.finRange k) (List.nodup_finRange k) c
      simpa [cp] using this
    rw [effC_append, effC_append, hcp, effC_xr A.reverse out _ (by
      intro g hg; exact hAin g (List.mem_reverse.mp hg)) _, effC_rev A hAwf b]
    congr 1
    funext j
    rw [vl_fo (b := c) (t := r j) (by have := hr j; omega)]
    exact hvl j

end U03W5
