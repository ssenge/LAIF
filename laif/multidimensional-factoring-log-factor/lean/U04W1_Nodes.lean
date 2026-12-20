import Mathlib
import U04W1_Abs

/-!
# Programs for single nodes of a Boolean circuit

A binary gate is a polynomial of degree at most two over `F₂`, a unary gate is of degree at
most one. Each is written into a zero cell with at most four, respectively two, gates.
-/

namespace U04W1

/-- A list that is `L` when `c` holds and empty otherwise. -/
def optL (c : Bool) (L : List AG) : List AG := if c = true then L else []

theorem mem_optL {c : Bool} {L : List AG} {g : AG} (h : g ∈ optL c L) : g ∈ L := by
  unfold optL at h; split_ifs at h <;> simp_all

theorem length_optL (c : Bool) (L : List AG) : (optL c L).length ≤ L.length := by
  unfold optL; split_ifs <;> simp

theorem poly2 (f : Bool → Bool → Bool) (a b : Bool) :
    f a b = xor (xor (xor (f false false && true)
      ((xor (f true false) (f false false)) && a))
      ((xor (f false true) (f false false)) && b))
      ((xor (xor (f true true) (f true false)) (xor (f false true) (f false false)) && (a && b))) := by
  cases a <;> cases b <;> cases h1 : f false false <;> cases h2 : f true false <;>
    cases h3 : f false true <;> cases h4 : f true true <;> simp_all

/-- Program writing `f (s p) (s q)` into the cell `t`. -/
def gate2prog (f : Bool → Bool → Bool) (p q t : ℕ) : List AG :=
  optL (f false false) [AG.x t] ++
  optL (xor (f true false) (f false false)) [AG.cnot p t] ++
  optL (xor (f false true) (f false false)) [AG.cnot q t] ++
  optL (xor (xor (f true true) (f true false)) (xor (f false true) (f false false)))
    [AG.toff p q t]

theorem gate2prog_xor (f : Bool → Bool → Bool) {p q t : ℕ} (hp : p ≠ t) (hq : q ≠ t) :
    XorInto (gate2prog f p q t) t (fun s => f (s p) (s q)) := by
  have h0 := XorInto.opt (f false false) (XorInto.x t)
  have h1 := XorInto.opt (xor (f true false) (f false false)) (XorInto.cnot hp)
  have h2 := XorInto.opt (xor (f false true) (f false false)) (XorInto.cnot hq)
  have h3 := XorInto.opt
    (xor (xor (f true true) (f true false)) (xor (f false true) (f false false)))
    (XorInto.toff (p := p) (q := q) (t := t))
  have a1 := XorInto.append h0 h1 (fun s s' h => by simp [h p hp])
  have a2 := XorInto.append a1 h2 (fun s s' h => by simp [h q hq])
  have a3 := XorInto.append a2 h3 (fun s s' h => by simp [h p hp, h q hq])
  refine XorInto.congr a3 (fun s => ?_)
  rw [← poly2]

theorem mem_gate2prog {f : Bool → Bool → Bool} {p q t : ℕ} {g : AG} (h : g ∈ gate2prog f p q t) :
    g = AG.x t ∨ g = AG.cnot p t ∨ g = AG.cnot q t ∨ g = AG.toff p q t := by
  unfold gate2prog at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h <;> have := mem_optL h <;> simp at this <;> simp [this]

theorem length_gate2prog (f : Bool → Bool → Bool) (p q t : ℕ) : (gate2prog f p q t).length ≤ 4 := by
  unfold gate2prog
  simp only [List.length_append]
  have := length_optL (f false false) [AG.x t]
  have := length_optL (xor (f true false) (f false false)) [AG.cnot p t]
  have := length_optL (xor (f false true) (f false false)) [AG.cnot q t]
  have := length_optL (xor (xor (f true true) (f true false)) (xor (f false true) (f false false)))
    [AG.toff p q t]
  simp at *; omega

/-- Program writing `g (s p)` into the cell `t`. -/
def unaryprog (g : Bool → Bool) (p t : ℕ) : List AG :=
  optL (g false) [AG.x t] ++ optL (xor (g true) (g false)) [AG.cnot p t]

theorem unaryprog_xor (g : Bool → Bool) {p t : ℕ} (hp : p ≠ t) :
    XorInto (unaryprog g p t) t (fun s => g (s p)) := by
  have h0 := XorInto.opt (g false) (XorInto.x t)
  have h1 := XorInto.opt (xor (g true) (g false)) (XorInto.cnot hp)
  have a1 := XorInto.append h0 h1 (fun s s' h => by simp [h p hp])
  refine XorInto.congr a1 (fun s => ?_)
  cases hs : s p <;> cases h1 : g false <;> cases h2 : g true <;> simp

theorem mem_unaryprog {g : Bool → Bool} {p t : ℕ} {a : AG} (h : a ∈ unaryprog g p t) :
    a = AG.x t ∨ a = AG.cnot p t := by
  unfold unaryprog at h
  simp only [List.mem_append] at h
  rcases h with h | h <;> have := mem_optL h <;> simp at this <;> simp [this]

theorem length_unaryprog (g : Bool → Bool) (p t : ℕ) : (unaryprog g p t).length ≤ 2 := by
  unfold unaryprog
  simp only [List.length_append]
  have := length_optL (g false) [AG.x t]
  have := length_optL (xor (g true) (g false)) [AG.cnot p t]
  simp at *; omega

/-- One program per cell of a vector of `o` cells. -/
def vecProg (o : ℕ) (G : Fin o → List AG) : List AG :=
  (List.range o).flatMap (fun j => if h : j < o then G ⟨j, h⟩ else [])

theorem vecProg_spec (o b : ℕ) (G : Fin o → List AG) (V : Fin o → Mem → Bool)
    (hG : ∀ j : Fin o, XorInto (G j) (b + j) (V j))
    (hV : ∀ (j : Fin o) s s', (∀ m, (m < b ∨ b + o ≤ m ∨ m = b + j) → s m = s' m) →
      V j s = V j s') (s : Mem) :
    (∀ m, (m < b ∨ b + o ≤ m) → runA (vecProg o G) s m = s m) ∧
    ∀ j : Fin o, runA (vecProg o G) s (b + j) = xor (s (b + j)) (V j s) := by
  have h := run_vec b o (fun j => if h : j < o then G ⟨j, h⟩ else [])
    (fun j => if h : j < o then V ⟨j, h⟩ else fun _ => false)
    (fun j s s' hss => by
      by_cases hj : j < o
      · simp only [hj, dite_true]; exact hV ⟨j, hj⟩ s s' hss
      · simp [hj])
    (fun j hj => by simpa [hj] using hG ⟨j, hj⟩) o le_rfl s
  refine ⟨fun m hm => ?_, fun j => ?_⟩
  · unfold vecProg; rw [h]; have : ¬ (b ≤ m ∧ m < b + o) := by omega
    simp [this]
  · unfold vecProg; rw [h]
    have : b ≤ b + (j : ℕ) ∧ b + (j : ℕ) < b + o := ⟨by omega, by omega⟩
    simp [this, j.2]

theorem mem_vecProg {o : ℕ} {G : Fin o → List AG} {g : AG} (h : g ∈ vecProg o G) :
    ∃ j, g ∈ G j := by
  unfold vecProg at h
  rw [List.mem_flatMap] at h
  obtain ⟨j, _, hj⟩ := h
  by_cases hjo : j < o
  · exact ⟨⟨j, hjo⟩, by simpa [hjo] using hj⟩
  · simp [hjo] at hj

theorem length_vecProg (o k : ℕ) (G : Fin o → List AG) (hk : ∀ j, (G j).length ≤ k) :
    (vecProg o G).length ≤ o * k := by
  have key : ∀ n, n ≤ o → ((List.range n).flatMap
      (fun j => if h : j < o then G ⟨j, h⟩ else [])).length ≤ n * k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append, List.length_append]
      have := ih (by omega)
      have h2 : n < o := by omega
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h2, dite_true]
      have := hk ⟨n, h2⟩
      rw [Nat.succ_mul]; omega
  exact key o le_rfl

end U04W1
