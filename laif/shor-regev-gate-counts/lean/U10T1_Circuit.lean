import Mathlib

/-!
# Boolean circuits as straight-line gate lists

A circuit on `n` inputs is a list of gates; gate `i` reads wires of index below `n + i`
(inputs first, then earlier gates).  Gates are constants (fan-in 0), unary gates (fan-in 1:
copy, NOT) and binary gates (fan-in 2).  The size is the number of gates.
-/

namespace U10T1

/-- A gate: a constant, a unary gate or a binary gate, reading wires by index. -/
inductive Gate
  | const (b : Bool)
  | un (f : Bool → Bool) (a : ℕ)
  | bin (f : Bool → Bool → Bool) (a b : ℕ)

/-- Value of a gate on the wire values `w`. -/
def Gate.eval : Gate → List Bool → Bool
  | .const b, _ => b
  | .un f a, w => f (w.getD a false)
  | .bin f a b, w => f (w.getD a false) (w.getD b false)

/-- Source wires read by a gate. -/
def Gate.srcs : Gate → List ℕ
  | .const _ => []
  | .un _ a => [a]
  | .bin _ a b => [a, b]

/-- Re-index the sources of a gate by `φ`. -/
def Gate.remap (φ : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .un f a => .un f (φ a)
  | .bin f a b => .bin f (φ a) (φ b)

/-- All wire values: the input values followed by the values of the gates, in order. -/
def wires (w0 : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun w g => w ++ [g.eval w]) w0

/-- A circuit with `n` inputs: gates and designated output wires. -/
structure Circuit (n : ℕ) where
  gates : List Gate
  outs : List ℕ

/-- Number of gates. -/
def Circuit.size {n : ℕ} (C : Circuit n) : ℕ := C.gates.length

/-- Well-formedness: gate `i` reads only wires of index below `n + i`; outputs are wires. -/
def Circuit.WF {n : ℕ} (C : Circuit n) : Prop :=
  (∀ i (h : i < C.gates.length), ∀ s ∈ (C.gates[i]).srcs, s < n + i) ∧
  (∀ o ∈ C.outs, o < n + C.gates.length)

/-- Output values on input values `x`. -/
def Circuit.eval {n : ℕ} (C : Circuit n) (x : List Bool) : List Bool :=
  C.outs.map (fun o => (wires x C.gates).getD o false)

/-- Well-formedness of a gate list over `k` wires. -/
def GWF (k : ℕ) (gs : List Gate) : Prop :=
  ∀ i (h : i < gs.length), ∀ s ∈ (gs[i]).srcs, s < k + i

lemma wires_append (w : List Bool) (gs hs : List Gate) :
    wires w (gs ++ hs) = wires (wires w gs) hs := by
  simp [wires, List.foldl_append]

lemma wires_nil (w : List Bool) : wires w [] = w := rfl

lemma wires_concat (w : List Bool) (gs : List Gate) (g : Gate) :
    wires w (gs ++ [g]) = wires w gs ++ [g.eval (wires w gs)] := by
  simp [wires, List.foldl_append]

lemma wires_length (w : List Bool) (gs : List Gate) :
    (wires w gs).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires_nil]
  | append_singleton gs g ih => simp [wires_concat, ih]; omega

lemma wires_prefix (w : List Bool) (gs : List Gate) :
    ∃ t, wires w gs = w ++ t := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[], by simp [wires_nil]⟩
  | append_singleton gs g ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ [g.eval (wires w gs)], by simp [wires_concat, ht]⟩

lemma wires_getD_lt (w : List Bool) (gs : List Gate) {i : ℕ} (hi : i < w.length) :
    (wires w gs).getD i false = w.getD i false := by
  obtain ⟨t, ht⟩ := wires_prefix w gs
  rw [ht]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma GWF_append {k : ℕ} {gs hs : List Gate} (h1 : GWF k gs) (h2 : GWF (k + gs.length) hs) :
    GWF k (gs ++ hs) := by
  intro i hi s hs'
  by_cases h : i < gs.length
  · simp only [List.getElem_append_left h] at hs'
    exact h1 i h s hs'
  · push_neg at h
    simp only [List.getElem_append_right h] at hs'
    have := h2 (i - gs.length) (by simp at hi; omega) s hs'
    omega

/-! ### Instantiating a circuit on given wires -/

/-- Instantiate gate list `D` (over `k = ins.length` inputs) on the wires `ins` of an ambient
wire list of length `off`; its own gates become wires `off, off+1, ...`. -/
def instMap (ins : List ℕ) (off : ℕ) (j : ℕ) : ℕ :=
  if j < ins.length then ins.getD j 0 else j - ins.length + off

/-- The instantiated gate list. -/
def inst (D : List Gate) (ins : List ℕ) (off : ℕ) : List Gate :=
  D.map (Gate.remap (instMap ins off))

lemma inst_length (D : List Gate) (ins : List ℕ) (off : ℕ) :
    (inst D ins off).length = D.length := by simp [inst]

/-- Evaluation of an instantiated gate list. -/
lemma wires_inst (w : List Bool) (D : List Gate) (ins : List ℕ)
    (hins : ∀ j ∈ ins, j < w.length) (hD : GWF ins.length D) :
    wires w (inst D ins w.length) =
      w ++ (wires (ins.map (fun j => w.getD j false)) D).drop ins.length := by
  induction D using List.reverseRecOn with
  | nil => simp [inst, wires_nil]
  | append_singleton D g ih =>
    have hD' : GWF ins.length D := by
      intro i hi s hs
      have := hD i (by simp; omega) s (by simpa [List.getElem_append_left hi] using hs)
      exact this
    have ih := ih hD'
    have hgw : ∀ s ∈ g.srcs, s < ins.length + D.length := by
      intro s hs
      have := hD D.length (by simp) s (by simpa using hs)
      exact this
    simp only [inst, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [wires_concat, ih]
    set v := ins.map (fun j => w.getD j false) with hv
    have hvl : v.length = ins.length := by simp [hv]
    have hwl : (wires v D).length = ins.length + D.length := by
      rw [wires_length, hvl]
    rw [wires_concat, List.drop_append_of_le_length (l₁ := wires v D) (by omega), ← List.append_assoc]
    congr 1
    -- the new gate
    have key : ∀ s, s < ins.length + D.length →
        (w ++ (wires v D).drop ins.length).getD (instMap ins w.length s) false =
          (wires v D).getD s false := by
      intro s hs
      unfold instMap
      have hpre : ∀ t, t < v.length → (wires v D)[t]? = v[t]? := by
        intro t ht
        obtain ⟨u, hu⟩ := wires_prefix v D
        rw [hu]; exact List.getElem?_append_left ht
      by_cases hsk : s < ins.length
      · rw [if_pos hsk]
        have hj : ins.getD s 0 < w.length := hins _ (by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsk])
        obtain ⟨j, hjdef⟩ : ∃ j, j = ins.getD s 0 := ⟨_, rfl⟩
        rw [← hjdef] at hj ⊢
        have e1 : (w ++ (wires v D).drop ins.length).getD j false
            = w.getD j false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        have e2 : (wires v D).getD s false = v.getD s false := by
          simp [List.getD_eq_getElem?_getD, hpre s (by omega)]
        rw [e1, e2, hjdef]
        simp [hv, List.getElem?_eq_getElem hsk, List.getD_eq_getElem?_getD]
      · rw [if_neg hsk]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [show s - ins.length + w.length - w.length = s - ins.length by omega,
          show ins.length + (s - ins.length) = s by omega]
    cases g with
    | const b => simp only [Gate.remap, Gate.eval]
    | un f a =>
      have ha : a < ins.length + D.length := hgw a (by simp [Gate.srcs])
      simp only [Gate.remap, Gate.eval, key a ha]
    | bin f a b =>
      have ha : a < ins.length + D.length := hgw a (by simp [Gate.srcs])
      have hb : b < ins.length + D.length := hgw b (by simp [Gate.srcs])
      simp only [Gate.remap, Gate.eval, key a ha, key b hb]

/-- A wire of an instantiated gate list carries the value of the corresponding wire of the
original gate list. -/
lemma inst_getD (w : List Bool) (D : List Gate) (ins : List ℕ)
    (hins : ∀ j ∈ ins, j < w.length) {s : ℕ} (hs : s < ins.length + D.length) :
    (w ++ (wires (ins.map (fun j => w.getD j false)) D).drop ins.length).getD
        (instMap ins w.length s) false
      = (wires (ins.map (fun j => w.getD j false)) D).getD s false := by
  set v := ins.map (fun j => w.getD j false) with hv
  have hvl : v.length = ins.length := by simp [hv]
  have hwl : (wires v D).length = ins.length + D.length := by rw [wires_length, hvl]
  unfold instMap
  have hpre : ∀ t, t < v.length → (wires v D)[t]? = v[t]? := by
    intro t ht
    obtain ⟨u, hu⟩ := wires_prefix v D
    rw [hu]; exact List.getElem?_append_left ht
  by_cases hsk : s < ins.length
  · rw [if_pos hsk]
    have hj : ins.getD s 0 < w.length := hins _ (by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsk])
    obtain ⟨j, hjdef⟩ : ∃ j, j = ins.getD s 0 := ⟨_, rfl⟩
    rw [← hjdef] at hj ⊢
    have e1 : (w ++ (wires v D).drop ins.length).getD j false = w.getD j false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have e2 : (wires v D).getD s false = v.getD s false := by
      simp [List.getD_eq_getElem?_getD, hpre s (by omega)]
    rw [e1, e2, hjdef]
    simp [hv, List.getElem?_eq_getElem hsk, List.getD_eq_getElem?_getD]
  · rw [if_neg hsk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [show s - ins.length + w.length - w.length = s - ins.length by omega,
      show ins.length + (s - ins.length) = s by omega]

/-- Specification of calling a circuit on given wires of an ambient wire list. -/
theorem call_spec {k : ℕ} (C : Circuit k) (hC : C.WF) (w : List Bool) (ins : List ℕ)
    (hk : ins.length = k) (hins : ∀ j ∈ ins, j < w.length) :
    wires w (inst C.gates ins w.length) =
        w ++ (wires (ins.map (fun j => w.getD j false)) C.gates).drop k ∧
    (C.outs.map (fun o => (wires w (inst C.gates ins w.length)).getD (instMap ins w.length o) false))
        = C.eval (ins.map (fun j => w.getD j false)) := by
  subst hk
  have h1 := wires_inst w C.gates ins hins hC.1
  refine ⟨h1, ?_⟩
  unfold Circuit.eval
  apply List.map_congr_left
  intro o ho
  rw [h1]
  exact inst_getD w C.gates ins hins (by have := hC.2 o ho; omega)

end U10T1
