import U10T1_Circuit
import U10T1_AnyFn

/-!
# Register programs made of local circuit steps (composition of local maps)

A register program has registers of an arbitrary type `ι`, each holding one bit, and a sequence of steps.
Step `p` names an input window `Ωi_p`, an output window `Ωo_p` and a circuit `C_p` from the input
window contents to the new output window contents; all other registers are unchanged.  The unrolled circuit has size equal to the sum of
the sizes of the `C_p`, and computes the composed map.
-/

namespace U10T1

variable {ι : Type} [DecidableEq ι]

/-- One step of a register program. -/
structure Step (ι : Type) [DecidableEq ι] where
  Ωi : List ι
  Ωo : List ι
  C : Circuit Ωi.length
  hwf : C.WF
  hout : C.outs.length = Ωo.length

/-- Semantics of one step on a register valuation. -/
def Step.sem (s : Step ι) (V : ι → Bool) : ι → Bool := fun i =>
  if i ∈ s.Ωo then (s.C.eval (s.Ωi.map V)).getD (s.Ωo.idxOf i) false else V i

/-- Semantics of a program. -/
def progSem (P : List (Step ι)) (V : ι → Bool) : ι → Bool :=
  P.foldl (fun V s => s.sem V) V

/-- Total size of the step circuits. -/
def progSize (P : List (Step ι)) : ℕ := (P.map (fun s => s.C.size)).sum

/-- Builder state: gates so far and the wire carrying each register. -/
structure St (ι : Type) where
  gs : List Gate
  ρ : ι → ℕ

/-- Append the gates of a step to the circuit under construction (`n` input wires). -/
def Step.apply (s : Step ι) (n : ℕ) (st : St ι) : St ι :=
  ⟨st.gs ++ inst s.C.gates (s.Ωi.map st.ρ) (n + st.gs.length),
   fun i => if i ∈ s.Ωo
     then instMap (s.Ωi.map st.ρ) (n + st.gs.length) (s.C.outs.getD (s.Ωo.idxOf i) 0)
     else st.ρ i⟩

/-- Build the circuit of a whole program. -/
def build (n : ℕ) (P : List (Step ι)) (st : St ι) : St ι :=
  P.foldl (fun st s => s.apply n st) st

/-- Invariant: gate list well formed, and each register is carried by a wire holding `V i`. -/
def Inv (n : ℕ) (x : List Bool) (st : St ι) (V : ι → Bool) : Prop :=
  x.length = n ∧ GWF n st.gs ∧
    ∀ i, st.ρ i < n + st.gs.length ∧ (wires x st.gs).getD (st.ρ i) false = V i

lemma instMap_lt {ins : List ℕ} {off : ℕ} (hins : ∀ j ∈ ins, j < off) {k m : ℕ}
    (hk : ins.length = k) {o : ℕ} (ho : o < k + m) : instMap ins off o < off + m := by
  unfold instMap
  split_ifs with h
  · have hm : ins.getD o 0 ∈ ins := by
      have : ins.getD o 0 = ins[o] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rw [this]; exact List.getElem_mem h
    have := hins _ hm
    omega
  · omega

lemma Step.apply_inv (s : Step ι) {n : ℕ} {x : List Bool} {st : St ι} {V : ι → Bool}
    (h : Inv n x st V) : Inv n x (s.apply n st) (s.sem V) := by
  obtain ⟨hx, hg, hr⟩ := h
  set w := wires x st.gs with hw
  have hwl : w.length = n + st.gs.length := by rw [hw, wires_length, hx]
  have hins : ∀ j ∈ s.Ωi.map st.ρ, j < w.length := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    rw [hwl]; exact (hr i).1
  have hv : (s.Ωi.map st.ρ).map (fun j => w.getD j false) = s.Ωi.map V := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact (hr i).2
  obtain ⟨h1, h2⟩ := call_spec s.C s.hwf w (s.Ωi.map st.ρ) (by simp) hins
  rw [hv] at h1 h2
  have hg' : GWF n (st.gs ++ inst s.C.gates (s.Ωi.map st.ρ) (n + st.gs.length)) := by
    refine GWF_append hg ?_
    rw [← hwl]
    exact GWF_inst (by simp) s.hwf.1 hins
  refine ⟨hx, hg', ?_⟩
  intro i
  have hnew : wires x (st.gs ++ inst s.C.gates (s.Ωi.map st.ρ) (n + st.gs.length)) =
      w ++ (wires (s.Ωi.map V) s.C.gates).drop s.Ωi.length := by
    rw [wires_append, ← hw, ← hwl]; exact h1
  have hlen : (st.gs ++ inst s.C.gates (s.Ωi.map st.ρ) (n + st.gs.length)).length =
      st.gs.length + s.C.gates.length := by simp [inst_length]
  by_cases hi : i ∈ s.Ωo
  · have hidx : s.Ωo.idxOf i < s.C.outs.length := by
      rw [s.hout]; exact List.idxOf_lt_length_of_mem hi
    have hget : s.C.outs.getD (s.Ωo.idxOf i) 0 = s.C.outs[s.Ωo.idxOf i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    have hmem : s.C.outs.getD (s.Ωo.idxOf i) 0 ∈ s.C.outs := by
      rw [hget]; exact List.getElem_mem hidx
    constructor
    · simp only [Step.apply, if_pos hi, hlen]
      have := s.hwf.2 _ hmem
      have := instMap_lt (off := n + st.gs.length) (by intro j hj; rw [← hwl]; exact hins j hj)
        (by simp) this
      omega
    · simp only [Step.apply, if_pos hi, Step.sem]
      rw [hnew, ← hwl]
      rw [← h2, hget]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx, h1]
  · have hlt := (hr i).1
    constructor
    · simp only [Step.apply, if_neg hi, hlen]; omega
    · simp only [Step.apply, if_neg hi, Step.sem]
      rw [hnew, ← (hr i).2]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : st.ρ i < w.length)]

/-- Composition of local maps: the unrolled circuit computes the composed map, with
size the sum of the sizes of the step circuits. -/
theorem lemma1 {n : ℕ} {x : List Bool} (P : List (Step ι)) :
    ∀ (st0 : St ι) (V0 : ι → Bool), Inv n x st0 V0 →
      Inv n x (build n P st0) (progSem P V0) ∧
        (build n P st0).gs.length = st0.gs.length + progSize P := by
  induction P with
  | nil => intro st0 V0 h; exact ⟨h, by simp [build, progSize]⟩
  | cons s P ih =>
    intro st0 V0 h
    have h1 := Step.apply_inv s h
    obtain ⟨h2, h3⟩ := ih (s.apply n st0) (s.sem V0) h1
    refine ⟨h2, ?_⟩
    simp only [build, progSem, List.foldl_cons] at h2 h3 ⊢
    rw [h3]
    simp [Step.apply, inst_length, progSize, Circuit.size]
    omega

end U10T1
