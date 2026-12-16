import U01C12_Reversal

/-!
# Non-vacuity for the start-vertex cancellation

On the complete graph with two vertices, `V1 = ∅`, one edge (`m = 1`), `k1 = 0`, `l2 = 1`
and all weights equal to one, there are exactly two path terms, one for each start vertex.
Each start sum equals one, so the hypotheses are satisfiable and a single start vertex does not
cancel.  Over the integers the total is two, so characteristic two is needed.
-/

namespace U01C12

abbrev G2 : SimpleGraph (Fin 2) := ⊤

instance : DecidableRel G2.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b))

/-- A fixed start vertex does not cancel: the sum for start vertex `0` is `1` in `ZMod 2`. -/
theorem startSum_example :
    startSum G2 (∅ : Finset (Fin 2)) 1 0 1 (fun _ => (1 : ZMod 2)) (fun _ _ => 1)
      (fun _ _ => 1) 0 = 1 := by
  decide +kernel

/-- Over the integers the total over both start vertices is `2`, so the hypothesis of
characteristic two cannot be dropped. -/
theorem total_example_int :
    ∑ s : Fin 2, startSum G2 (∅ : Finset (Fin 2)) 1 0 1 (fun _ => (1 : ℤ)) (fun _ _ => 1)
      (fun _ _ => 1) s = 2 := by
  decide +kernel

/-- Instance of the main theorem in `ZMod 2`. -/
theorem total_example_zmod :
    ∑ s : Fin 2, startSum G2 (∅ : Finset (Fin 2)) 1 0 1 (fun _ => (1 : ZMod 2)) (fun _ _ => 1)
      (fun _ _ => 1) s = 0 :=
  sum_startSum_eq_zero _ _ le_rfl _ _ _ _ _

end U01C12
