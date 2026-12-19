import Mathlib
import U10T1_Circuit
import U10T1_AnyFn
import U10T1_Prog

/-!
# Side by side circuits for a vector of Boolean functions

A list of Boolean functions of `b` bits has a single circuit on `b` inputs that outputs all of
them, of size at most the number of functions times `5 * 2^b`.
-/

namespace U10R1
open U10T1

lemma map_getD_range (x : List Bool) :
    (List.range x.length).map (fun j => x.getD j false) = x := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

lemma multi_list (b : ℕ) : ∀ fs : List (List Bool → Bool), ∃ C : Circuit b, C.WF ∧
    C.outs.length = fs.length ∧ C.size ≤ fs.length * (5 * 2 ^ b) ∧
    ∀ x : List Bool, x.length = b → C.eval x = fs.map (fun f => f x) := by
  intro fs
  induction fs with
  | nil =>
    refine ⟨⟨[], []⟩, ⟨?_, ?_⟩, rfl, by simp [Circuit.size], ?_⟩
    · intro i hi; simp at hi
    · simp
    · intro x _; simp [Circuit.eval]
  | cons f fs ih =>
    obtain ⟨C1, hC1, hs1, ho1, hv1⟩ := any_fn b f
    obtain ⟨Cr, hCr, hor, hsr, hvr⟩ := ih
    obtain ⟨o1, ho1'⟩ := List.length_eq_one_iff.mp ho1
    set ins : List ℕ := List.range b with hins
    have hinsl : ins.length = b := by simp [hins]
    have hinsb : ∀ j ∈ ins, j < b + C1.gates.length := by
      intro j hj; simp [hins] at hj; omega
    have hinsb' : ∀ j ∈ ins, j < b := by intro j hj; simp [hins] at hj; omega
    have ho1b : o1 < b + C1.gates.length := hC1.2 o1 (by rw [ho1']; simp)
    refine ⟨⟨C1.gates ++ inst Cr.gates ins (b + C1.gates.length),
      o1 :: Cr.outs.map (instMap ins (b + C1.gates.length))⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact GWF_append hC1.1 (GWF_inst hinsl hCr.1 hinsb)
    · intro o ho
      simp only [List.mem_cons, List.mem_map] at ho
      simp only [List.length_append, inst_length]
      rcases ho with rfl | ⟨o', ho', rfl⟩
      · omega
      · have h := instMap_lt (off := b + C1.gates.length) (ins := ins) (k := b)
          (m := Cr.gates.length) hinsb hinsl (by have := hCr.2 o' ho'; omega)
        omega
    · simp [hor]
    · simp only [Circuit.size, List.length_append, inst_length, List.length_cons]
      have : C1.gates.length ≤ 5 * 2 ^ b := by unfold Circuit.size at hs1; omega
      have h2 : Cr.gates.length ≤ fs.length * (5 * 2 ^ b) := hsr
      nlinarith
    · intro x hx
      set w := wires x C1.gates with hw
      have hwl : w.length = b + C1.gates.length := by rw [hw, wires_length, hx]
      have hinsw : ∀ j ∈ ins, j < w.length := by rw [hwl]; exact hinsb
      have hmapx : ins.map (fun j => w.getD j false) = x := by
        have : ∀ j ∈ ins, w.getD j false = x.getD j false := by
          intro j hj
          rw [hw, wires_getD_lt x C1.gates (by rw [hx]; exact hinsb' j hj)]
        rw [List.map_congr_left this, hins, ← hx]
        exact map_getD_range x
      obtain ⟨h1, h2⟩ := call_spec Cr hCr w ins hinsl hinsw
      rw [hmapx, hvr x hx] at h2
      have e1 : w.getD o1 false = f x := by
        have := hv1 x hx
        simp [Circuit.eval, ho1', ← hw] at this
        exact this
      have e2 : (wires w (inst Cr.gates ins w.length)).getD o1 false = f x := by
        rw [wires_getD_lt w _ (by rw [hwl]; exact ho1b), e1]
      simp only [Circuit.eval, wires_append, ← hw, List.map_cons, List.map_map]
      rw [← hwl, e2]
      refine congrArg₂ _ rfl ?_
      rw [← h2]; rfl

/-- A function from `b` bits to `b'` bits has a circuit of size at most `b' * 5 * 2^b`. -/
theorem multi_fn (b b' : ℕ) (f : List Bool → List Bool)
    (hf : ∀ x : List Bool, x.length = b → (f x).length = b') :
    ∃ C : Circuit b, C.WF ∧ C.outs.length = b' ∧ C.size ≤ b' * 5 * 2 ^ b ∧
      ∀ x : List Bool, x.length = b → C.eval x = f x := by
  obtain ⟨C, hC, ho, hs, hv⟩ := multi_list b ((List.range b').map (fun k x => (f x).getD k false))
  simp only [List.length_map, List.length_range] at ho hs
  refine ⟨C, hC, ho, by nlinarith, ?_⟩
  intro x hx
  rw [hv x hx, List.map_map]
  have := hf x hx
  apply List.ext_getElem
  · simp [this]
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end U10R1
