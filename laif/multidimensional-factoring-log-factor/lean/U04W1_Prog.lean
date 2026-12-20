import Mathlib
import U04T1_Circuit
import U04W1_Wires
import U04W1_Nodes

/-!
# Computing every node of a Boolean circuit into fresh cells

`prog C ins b` computes all node outputs of `C` into the cells `b, ..., b + wires C - 1`,
reading the inputs from the cells `ins`. The outputs sit at the cells `outp C ins b`.
-/

namespace U04W1

open U04T1 U04T1.Circ

/-- Cells holding the outputs. -/
def outp : {i o : ℕ} → Circ i o → (Fin i → ℕ) → ℕ → (Fin o → ℕ)
  | _, _, .wire _, _, b => fun j => b + j
  | _, _, .gate2 _, _, b => fun _ => b
  | _, _, .gates1 _, _, b => fun j => b + j
  | _, _, .consts _, _, b => fun j => b + j
  | _, _, .comp C D, ins, b => outp D (outp C ins b) (b + C.wires)
  | _, _, .par C D, ins, b =>
      Fin.append (outp C (fun j => ins (Fin.castAdd _ j)) b)
        (outp D (fun j => ins (Fin.natAdd _ j)) (b + C.wires))

/-- Program computing all nodes. -/
def prog : {i o : ℕ} → Circ i o → (Fin i → ℕ) → ℕ → List AG
  | _, _, .wire f, ins, b => vecProg _ (fun j => [AG.cnot (ins (f j)) (b + j)])
  | _, _, .gate2 f, ins, b => gate2prog f (ins 0) (ins 1) b
  | _, _, .gates1 f, ins, b => vecProg _ (fun j => unaryprog (f j) (ins j) (b + j))
  | _, _, .consts v, _, b => vecProg _ (fun j => optL (v j) [AG.x (b + j)])
  | _, _, .comp C D, ins, b => prog C ins b ++ prog D (outp C ins b) (b + C.wires)
  | _, _, .par C D, ins, b =>
      prog C (fun j => ins (Fin.castAdd _ j)) b ++
        prog D (fun j => ins (Fin.natAdd _ j)) (b + C.wires)

theorem outp_range {i o : ℕ} (C : Circ i o) (ins : Fin i → ℕ) (b : ℕ) (j : Fin o) :
    b ≤ outp C ins b j ∧ outp C ins b j < b + C.wires := by
  induction C generalizing b with
  | wire f => simp [outp, wires]
  | gate2 f => simp [outp, wires]
  | gates1 f => simp [outp, wires]
  | consts v => simp [outp, wires]
  | comp C D ihC ihD =>
    have := ihD (outp C ins b) (b + C.wires) j
    simp only [outp, wires]; omega
  | par C D ihC ihD =>
    simp only [outp, wires]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have := ihC (fun j => ins (Fin.castAdd _ j)) b j
      simp only [Fin.append_left]; omega
    · have := ihD (fun j => ins (Fin.natAdd _ j)) (b + C.wires) j
      simp only [Fin.append_right]; omega

theorem outp_inj {i o : ℕ} (C : Circ i o) (ins : Fin i → ℕ) (b : ℕ) :
    Function.Injective (outp C ins b) := by
  induction C generalizing b with
  | wire f => intro j k h; simpa [outp, Fin.ext_iff] using h
  | gate2 f => intro j k _; exact Subsingleton.elim _ _
  | gates1 f => intro j k h; simpa [outp, Fin.ext_iff] using h
  | consts v => intro j k h; simpa [outp, Fin.ext_iff] using h
  | comp C D ihC ihD => exact ihD (outp C ins b) (b + C.wires)
  | par C D ihC ihD =>
    intro j k h
    simp only [outp] at h
    revert h
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> intro h
    · simp only [Fin.append_left] at h
      rw [ihC (fun j => ins (Fin.castAdd _ j)) b h]
    · simp only [Fin.append_left, Fin.append_right] at h
      have h1 := outp_range C (fun j => ins (Fin.castAdd _ j)) b j
      have h2 := outp_range D (fun j => ins (Fin.natAdd _ j)) (b + C.wires) k
      omega
    · simp only [Fin.append_left, Fin.append_right] at h
      have h1 := outp_range C (fun j => ins (Fin.castAdd _ j)) b k
      have h2 := outp_range D (fun j => ins (Fin.natAdd _ j)) (b + C.wires) j
      omega
    · simp only [Fin.append_right] at h
      rw [ihD (fun j => ins (Fin.natAdd _ j)) (b + C.wires) h]

theorem prog_length {i o : ℕ} (C : Circ i o) (ins : Fin i → ℕ) (b : ℕ) :
    (prog C ins b).length ≤ 4 * C.wires := by
  induction C generalizing b with
  | wire f =>
    have := length_vecProg _ 1 (fun j => [AG.cnot (ins (f j)) (b + j)]) (fun j => by simp)
    simp only [prog, wires]; omega
  | gate2 f =>
    have := length_gate2prog f (ins 0) (ins 1) b
    simp only [prog, wires]; omega
  | gates1 f =>
    have := length_vecProg _ 2 (fun j => unaryprog (f j) (ins j) (b + j))
      (fun j => length_unaryprog _ _ _)
    simp only [prog, wires]; omega
  | consts v =>
    have := length_vecProg _ 1 (fun j => optL (v j) [AG.x (b + j)])
      (fun j => (length_optL _ _).trans (by simp))
    simp only [prog, wires]; omega
  | comp C D ihC ihD =>
    have := ihC ins b
    have := ihD (outp C ins b) (b + C.wires)
    simp only [prog, wires, List.length_append]; omega
  | par C D ihC ihD =>
    have := ihC (fun j => ins (Fin.castAdd _ j)) b
    have := ihD (fun j => ins (Fin.natAdd _ j)) (b + C.wires)
    simp only [prog, wires, List.length_append]; omega

/-- Gates are valid and mention only input cells or cells of the block. -/
theorem prog_gates {i o : ℕ} (C : Circ i o) (ins : Fin i → ℕ) (b : ℕ)
    (hinj : Function.Injective ins) (hlt : ∀ k, ins k < b) :
    ∀ g ∈ prog C ins b, g.valid ∧ ∀ a ∈ g.addrs,
      (∃ k, ins k = a) ∨ (b ≤ a ∧ a < b + C.wires) := by
  induction C generalizing b with
  | wire f =>
    intro g hg
    obtain ⟨j, hj⟩ := mem_vecProg hg
    simp only [List.mem_singleton] at hj
    subst hj
    have := hlt (f j)
    refine ⟨?_, ?_⟩
    · simp [AG.valid]; omega
    · intro a ha
      simp [AG.addrs] at ha
      rcases ha with rfl | rfl
      · exact Or.inl ⟨_, rfl⟩
      · right; simp [wires]
  | gate2 f =>
    intro g hg
    have h0 := hlt 0
    have h1 := hlt 1
    have hne : ins 0 ≠ ins 1 := fun h => by have := hinj h; exact absurd this (by decide)
    rcases mem_gate2prog hg with rfl | rfl | rfl | rfl
    · refine ⟨trivial, fun a ha => ?_⟩
      simp [AG.addrs] at ha; subst ha; right; simp [wires]
    · refine ⟨by simp [AG.valid]; omega, fun a ha => ?_⟩
      simp [AG.addrs] at ha
      rcases ha with rfl | rfl
      · exact Or.inl ⟨0, rfl⟩
      · right; simp [wires]
    · refine ⟨by simp [AG.valid]; omega, fun a ha => ?_⟩
      simp [AG.addrs] at ha
      rcases ha with rfl | rfl
      · exact Or.inl ⟨1, rfl⟩
      · right; simp [wires]
    · refine ⟨by simp [AG.valid]; omega, fun a ha => ?_⟩
      simp [AG.addrs] at ha
      rcases ha with rfl | rfl | rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · right; simp [wires]
  | gates1 f =>
    intro g hg
    obtain ⟨j, hj⟩ := mem_vecProg hg
    have := hlt j
    rcases mem_unaryprog hj with rfl | rfl
    · refine ⟨trivial, fun a ha => ?_⟩
      simp [AG.addrs] at ha; subst ha; right; simp [wires]
    · refine ⟨by simp [AG.valid]; omega, fun a ha => ?_⟩
      simp [AG.addrs] at ha
      rcases ha with rfl | rfl
      · exact Or.inl ⟨_, rfl⟩
      · right; simp [wires]
  | consts v =>
    intro g hg
    obtain ⟨j, hj⟩ := mem_vecProg hg
    have := mem_optL hj
    simp only [List.mem_singleton] at this
    subst this
    refine ⟨trivial, fun a ha => ?_⟩
    simp [AG.addrs] at ha; subst ha; right; simp [wires]
  | comp C D ihC ihD =>
    intro g hg
    simp only [prog, List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨h1, h2⟩ := ihC ins b hinj hlt g hg
      refine ⟨h1, fun a ha => ?_⟩
      rcases h2 a ha with h | h
      · exact Or.inl h
      · right; simp only [wires]; omega
    · have hl : ∀ k, outp C ins b k < b + C.wires := fun k => (outp_range C ins b k).2
      obtain ⟨h1, h2⟩ := ihD (outp C ins b) (b + C.wires) (outp_inj C ins b) hl g hg
      refine ⟨h1, fun a ha => ?_⟩
      rcases h2 a ha with ⟨k, hk⟩ | h
      · right; have := outp_range C ins b k; simp only [wires]; omega
      · right; simp only [wires]; omega
  | par C D ihC ihD =>
    intro g hg
    simp only [prog, List.mem_append] at hg
    have hinjC : Function.Injective (fun j => ins (Fin.castAdd _ j)) :=
      fun j k h => Fin.castAdd_injective _ _ (hinj h)
    have hinjD : Function.Injective (fun j => ins (Fin.natAdd _ j)) :=
      fun j k h => Fin.natAdd_injective _ _ (hinj h)
    rcases hg with hg | hg
    · obtain ⟨h1, h2⟩ := ihC _ b hinjC (fun k => hlt _) g hg
      refine ⟨h1, fun a ha => ?_⟩
      rcases h2 a ha with ⟨k, hk⟩ | h
      · exact Or.inl ⟨_, hk⟩
      · right; simp only [wires]; omega
    · obtain ⟨h1, h2⟩ := ihD _ (b + C.wires) hinjD (fun k => by have := hlt (Fin.natAdd _ k); omega) g hg
      refine ⟨h1, fun a ha => ?_⟩
      rcases h2 a ha with ⟨k, hk⟩ | h
      · exact Or.inl ⟨_, hk⟩
      · right; simp only [wires]; omega

end U04W1
