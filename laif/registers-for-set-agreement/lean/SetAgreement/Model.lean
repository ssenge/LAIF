import Mathlib

/-!
# Protocols on a snapshot object with two components

Processes `Fin n` alternate scans of both components and updates of one component.
A process outputs only after a scan. The protocol is fixed before inputs and schedule.
-/

namespace SetAgreement

universe u v w

/-- Memory with two components, empty at the start. -/
abbrev Mem (V : Type v) := Fin 2 → Option V

/-- Local situation of a process: about to scan, about to update a component, or finished. -/
inductive Cell (I : Type u) (V : Type v) (A : Type w) where
  | read (s : A)
  | put (j : Fin 2) (a : V) (s : A)
  | done (y : I)

/-- A deterministic protocol for `n` processes with identifiers, inputs `I` and stored values `V`. -/
structure Protocol (n : ℕ) (I : Type u) (V : Type v) where
  S : Fin n → Type w
  initial : ∀ p, I → S p
  scan : ∀ p, S p → Mem V → I ⊕ (Fin 2 × V × S p)

variable {n : ℕ} {I : Type u} {V : Type v} (P : Protocol.{u, v, w} n I V)

/-- A configuration: the memory and the local situation of every process. -/
structure Cfg where
  mem : Mem V
  loc : ∀ p, Cell I V (P.S p)

variable {P}

/-- One step of process `p` on its own situation and the memory. -/
def act (p : Fin n) (c : Cell I V (P.S p)) (m : Mem V) : Mem V × Cell I V (P.S p) :=
  match c with
  | .done y => (m, .done y)
  | .put j a s => (Function.update m j (some a), .read s)
  | .read s =>
    match P.scan p s m with
    | .inl y => (m, .done y)
    | .inr (j, a, t) => (m, .put j a t)

/-- One step of process `p`. -/
def step (C : Cfg P) (p : Fin n) : Cfg P :=
  ⟨(act p (C.loc p) C.mem).1, Function.update C.loc p (act p (C.loc p) C.mem).2⟩

/-- The configuration after a schedule. -/
def run (C : Cfg P) (s : List (Fin n)) : Cfg P := s.foldl step C

variable (P) in
/-- The initial configuration for an input assignment. -/
def start (x : Fin n → I) : Cfg P := ⟨fun _ => none, fun p => .read (P.initial p (x p))⟩

/-- `p`, running alone from `C`, outputs `y` (or has already output `y`). -/
def Solo (C : Cfg P) (p : Fin n) (y : I) : Prop :=
  ∃ m, (run C (List.replicate m p)).loc p = .done y

variable (P) in
/-- Obstruction-freedom: from every reachable configuration every process that runs alone outputs. -/
def ObstructionFree : Prop := ∀ x s p, ∃ y, Solo (run (start P x) s) p y

variable (P) in
/-- Validity: every output is the input of some process. -/
def Valid : Prop := ∀ x s p y, (run (start P x) s).loc p = .done y → ∃ q, x q = y

variable (P) in
/-- `k`-agreement: in every execution at most `k` different values are output. -/
def KAgree (k : ℕ) : Prop :=
  ∀ x s (A : Finset I), (∀ y ∈ A, ∃ p, (run (start P x) s).loc p = .done y) → A.card ≤ k

@[ext] theorem Cfg.ext' {C D : Cfg P} (hm : C.mem = D.mem) (hl : ∀ p, C.loc p = D.loc p) : C = D := by
  cases C; cases D; simp only at hm hl; subst hm; congr; exact funext hl

@[simp] theorem run_nil (C : Cfg P) : run C [] = C := rfl
@[simp] theorem run_cons (C : Cfg P) (p) (s) : run C (p :: s) = run (step C p) s := rfl
theorem run_append (C : Cfg P) (s t) : run C (s ++ t) = run (run C s) t := List.foldl_append ..

@[simp] theorem step_mem (C : Cfg P) (p) : (step C p).mem = (act p (C.loc p) C.mem).1 := rfl
@[simp] theorem step_loc_self (C : Cfg P) (p) :
    (step C p).loc p = (act p (C.loc p) C.mem).2 := by simp [step]
theorem step_loc_ne (C : Cfg P) {p q} (h : q ≠ p) : (step C p).loc q = C.loc q := by
  simp [step, Function.update_of_ne h]

/-- Processes outside the schedule do not change. -/
theorem run_loc_of_notMem (C : Cfg P) (s : List (Fin n)) {q} (h : q ∉ s) :
    (run C s).loc q = C.loc q := by
  induction s generalizing C with
  | nil => rfl
  | cons p s ih =>
    rw [List.mem_cons, not_or] at h
    rw [run_cons, ih _ h.2, step_loc_ne _ h.1]

/-- An output is final. -/
theorem run_done (C : Cfg P) (s : List (Fin n)) {p y} (h : C.loc p = .done y) :
    (run C s).loc p = .done y := by
  induction s generalizing C with
  | nil => exact h
  | cons q s ih =>
    refine ih _ ?_
    by_cases e : p = q
    · subst e; rw [step_loc_self, h]; rfl
    · rw [step_loc_ne _ e, h]

/-- Configurations that agree on the memory and on a set of processes stay so under its steps. -/
theorem run_congr {A : Set (Fin n)} {C D : Cfg P} (hm : C.mem = D.mem)
    (hl : ∀ p ∈ A, C.loc p = D.loc p) (s : List (Fin n)) (hs : ∀ p ∈ s, p ∈ A) :
    (run C s).mem = (run D s).mem ∧ ∀ p ∈ A, (run C s).loc p = (run D s).loc p := by
  induction s generalizing C D with
  | nil => exact ⟨hm, hl⟩
  | cons q s ih =>
    have hq := hs q (by simp)
    refine ih ?_ ?_ (fun p hp => hs p (by simp [hp]))
    · rw [step_mem, step_mem, hm, hl q hq]
    · intro p hp
      by_cases e : p = q
      · subst e; rw [step_loc_self, step_loc_self, hm, hl p hp]
      · rw [step_loc_ne _ e, step_loc_ne _ e, hl p hp]

/-- Two pending updates to different components erase the memory. -/
theorem two_puts {C : Cfg P} {p q : Fin n} (hpq : p ≠ q) {i j : Fin 2} (hij : i ≠ j) {a b s t}
    (hp : C.loc p = .put i a s) (hq : C.loc q = .put j b t) :
    (run C [p, q]).mem = (fun k => if k = i then some a else some b) ∧
    (run C [p, q]).loc p = .read s ∧ (run C [p, q]).loc q = .read t := by
  have h1 : (step C p).loc q = .put j b t := by rw [step_loc_ne _ hpq.symm, hq]
  refine ⟨?_, ?_, ?_⟩
  · funext k
    simp only [run_cons, run_nil, step_mem, h1, hp, act]
    by_cases hk : k = i
    · subst hk; simp [Function.update_of_ne hij]
    · have : k = j := by omega
      subst this; simp [hk]
  · rw [run_cons, run_cons, run_nil, step_loc_ne _ hpq, step_loc_self, hp]; rfl
  · rw [run_cons, run_cons, run_nil, step_loc_self, h1]; rfl

/-! ### Solo outputs -/

theorem Solo.unique {C : Cfg P} {p y z} (h : Solo C p y) (h' : Solo C p z) : y = z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  have key : ∀ {a b : ℕ} {y z : I}, a ≤ b → (run C (List.replicate a p)).loc p = .done y →
      (run C (List.replicate b p)).loc p = .done z → y = z := by
    intro a b y z hab ha hb
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [List.replicate_add, run_append, run_done _ _ ha] at hb
    exact Cell.done.inj hb
  rcases le_total a b with hab | hab
  · exact key hab ha hb
  · exact (key hab hb ha).symm

theorem Solo.of_done {C : Cfg P} {p y} (h : C.loc p = .done y) : Solo C p y := ⟨0, h⟩

theorem solo_congr {C D : Cfg P} {p y} (hm : C.mem = D.mem) (hl : C.loc p = D.loc p) :
    Solo C p y ↔ Solo D p y := by
  have h m := (run_congr (A := {p}) hm (by simpa using hl) (List.replicate m p)
    (fun q hq => List.eq_of_mem_replicate hq)).2 p rfl
  exact exists_congr fun m => by rw [h m]

/-- A step of `p` does not change its solo output. -/
theorem solo_step {C : Cfg P} {p y} : Solo (step C p) p y ↔ Solo C p y := by
  constructor
  · rintro ⟨m, h⟩; exact ⟨m + 1, h⟩
  · rintro ⟨m, h⟩
    refine ⟨m, ?_⟩
    have := run_done _ [p] h
    rwa [← run_append, ← List.replicate_one, ← List.replicate_add, Nat.add_comm,
      List.replicate_add, List.replicate_one, run_append] at this

theorem solo_run_replicate {C : Cfg P} {p y} (m : ℕ) :
    Solo (run C (List.replicate m p)) p y ↔ Solo C p y := by
  induction m generalizing C with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, run_cons, ih, solo_step]

end SetAgreement
