import Mathlib
import U10M1_Main

/-!
# Non-vacuity of the cut bound

On the path with two vertices and one pair there is a one-bit code and the cut bound is an
equality.  On the path with four vertices and two pairs whose sources lie on one side of the
middle edge and whose sinks lie on the other side, there is no one-bit code.
-/

namespace U10M1

open Finset

/-- The graph on two vertices with one edge. -/
abbrev G2 : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2

/-- The source of the single pair is `0` and its sink is `1`. -/
def s2 : Unit → Fin 2 := fun _ => 0
/-- The sink of the single pair. -/
def t2 : Unit → Fin 2 := fun _ => 1

open Classical in
/-- The one-bit code on the edge: send the source bit along `0 → 1`. -/
noncomputable def code2 : U10C4.BitCode G2 s2 t2 where
  arc u v := u = 0 ∧ v = 1
  arc_adj u v h := by
    obtain ⟨rfl, rfl⟩ := h
    simp [G2, SimpleGraph.pathGraph_adj]
  rank u := u.val
  arc_rank u v h := by
    obtain ⟨rfl, rfl⟩ := h
    simp
  f _ _ _ b := b
  f_local _ _ _ _ _ _ _ := rfl
  msg A u _ := U10C4.srcBit s2 A u
  msg_spec _ _ _ _ := rfl
  dec _ inm := inm 0
  dec_local _ _ _ h := h 0 ⟨rfl, rfl⟩
  dec_correct A j := by
    have hs : Function.Injective s2 := fun _ _ _ => Subsingleton.elim _ _
    have h := U10C4.srcBit_eq s2 hs A ()
    cases j
    simpa [t2, s2] using h

/-- The network with the code exists. -/
theorem nonvac_exists : Nonempty (U10C4.BitCode G2 s2 t2) := ⟨code2⟩

/-- The cut bound holds with equality for the code on the single edge. -/
theorem nonvac_cut_eq :
    sepPairs G2 s2 t2 {0} = 1 ∧ edgeCut G2 {0} = 1 := by decide

/-- The sources are distinct. -/
theorem s2_injective : Function.Injective s2 := fun _ _ _ => Subsingleton.elim _ _

/-- The cut bound for the code on the single edge, at the set `{0}`. -/
theorem nonvac_bound : sepPairs G2 s2 t2 {0} ≤ edgeCut G2 {0} :=
  bitCode_cut code2 s2_injective {0}

/-- The path with four vertices. -/
abbrev G4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

/-- Two pairs: sources `0` and `1`, sinks `2` and `3`. -/
def s4 : Fin 2 → Fin 4 := ![0, 1]
/-- The sinks. -/
def t4 : Fin 2 → Fin 4 := ![2, 3]

/-- Both pairs cross the middle edge, which is the only edge between `{0,1}` and `{2,3}`. -/
theorem fail_cut : sepPairs G4 s4 t4 {0, 1} = 2 ∧ edgeCut G4 {0, 1} = 1 := by decide

/-- There is no one-bit code for two pairs across a single edge. -/
theorem no_code_bridge : ¬ Nonempty (U10C4.BitCode G4 s4 t4) := by
  rintro ⟨c⟩
  have hs : Function.Injective s4 := by decide
  have h := bitCode_cut c hs {0, 1}
  rw [fail_cut.1, fail_cut.2] at h
  omega

end U10M1
