import SsspFlow.SimDefs

/-!
# Local inputs at a host vertex

The rotation list of a vertex determines the rotation lists and roles of all the
expansion nodes it hosts. The position of a dart in this list also indexes its
capacity. The marks and the first path dart are shared by all nodes at the host.
-/

set_option autoImplicit false

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

private noncomputable def hostLocIn {m : ℕ} (v : Fin m) (x : NodeIn m)
    (a : Fin (idCard m)) : LocIn (idCard m) :=
  let i := ((idEquiv m).symm a).2.1
  let k := ((idEquiv m).symm a).2.2
  let j := x.nbrs.idxOf i
  { nbrs := vRot (idEquiv m) v x.nbrs i k
    role := if i ∈ x.nbrs then some (some k)
      else if i = v ∧ k = corner then some none else none
    marks := x.marks
    pos := j
    cap := if i ∈ x.nbrs then (if k = corner then x.caps[j]?.getD 0 else 0) else 0
    root := idEquiv m (x.root.1, x.root.2, corner) }

theorem locIn_of_nodeIn (m : ℕ) : ∃ f : Fin m → NodeIn m → Fin (idCard m) → LocIn (idCard m),
    ∀ (N : Net (Fin m)) (R : N.RPath), 1 ≤ R.L → ∀ (cap : N.G.Dart → ℤ) (a : Fin (idCard m)),
      f (simHost m a) (R.nodeIn cap (simHost m a)) a = R.locIn (idEquiv m) cap a := by
  refine ⟨hostLocIn, ?_⟩
  intro N R _ cap a
  obtain ⟨⟨v, i, k⟩, rfl⟩ := (idEquiv m).surjective a
  simp only [hostLocIn, simHost, Net.RPath.nodeIn, Net.RPath.locIn,
    Equiv.symm_apply_apply, dualNet_rotList]
  by_cases h : N.G.Adj v i
  · have hi := (N.mem_rotList v i).mpr h
    let d : N.G.Dart := ⟨(v, i), h⟩
    have hd : (N.dartsAt v)[(N.rotList v).idxOf i]? = some d := LocalFun.at_pos d
    simp only [if_pos hi, if_pos h, dif_pos h, List.getElem?_map, hd] <;> rfl
  · have hi : i ∉ N.rotList v := fun hi => h ((N.mem_rotList v i).mp hi)
    simp only [if_neg hi, if_neg h, dif_neg h] <;> rfl

/-- The corner and the first crown subdivision of the first triangle dart have
the same host and receive different local inputs. -/
theorem locIn_of_nodeIn_nonvacuous :
    let cap : triNet.G.Dart → ℤ := fun _ => 3
    let f := (locIn_of_nodeIn 3).choose
    let g := fun a => f (simHost 3 a) (triPath.nodeIn cap (simHost 3 a)) a
    ∃ a b, simHost 3 a = simHost 3 b ∧ a ≠ b ∧
      g a = triPath.locIn (idEquiv 3) cap a ∧
      g b = triPath.locIn (idEquiv 3) cap b ∧ g a ≠ g b := by
  intro cap f g
  have hg : ∀ a, g a = triPath.locIn (idEquiv 3) cap a :=
    (locIn_of_nodeIn 3).choose_spec triNet triPath triPath_zig.1 cap
  let d := triPath.a 0
  let a := idx triNet (idEquiv 3) corner d
  let b := idx triNet (idEquiv 3) m1 d
  have hne : g a ≠ g b := by
    rw [hg a, hg b]
    dsimp only [a, b]
    rw [LocalFun.input_node, LocalFun.input_node]
    intro h
    have hr := congrArg LocIn.role h
    change some (some corner) = some (some m1) at hr
    cases hr
  refine ⟨a, b, ?_, fun h => hne (congrArg g h), hg a, hg b, hne⟩
  simp only [a, b, simHost, idx, Equiv.symm_apply_apply]


end SsspFlow.Congest
