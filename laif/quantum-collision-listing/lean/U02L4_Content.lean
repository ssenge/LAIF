import U02L4_State

/-!
# Non-vacuity for Lemma 4 on quantum states

On `Fin 4` with `f = (0, 0, 1, 1)`, `D = Fin 4` and `r = 2`, the outcome `X = {0, 1}` has positive probability, so
the hypothesis of `lemma4_state` is satisfiable. For the extraction `X = {0}`, which is not admissible, the outcome
has probability zero and the conclusion fails.
-/

namespace CollList

open Finset

/-- The colouring of `Fin 4` with the classes `{0, 1}` and `{2, 3}`. -/
def exF : Fin 4 → Fin 2 := ![0, 0, 1, 1]

open Classical in
theorem lemma4_state_content :
    0 < measureProb exF (uniformState (markedFamily (Finset.univ : Finset (Fin 4)) exF 2)) {0, 1} := by
  rw [measureProb_uniform]
  have hmem : ({0, 1} : Finset (Fin 4)) ∈
      (markedFamily (Finset.univ : Finset (Fin 4)) exF 2).filter (fun S => xset exF S = {0, 1}) := by
    simp only [markedFamily, mem_filter, mem_powersetCard]
    refine ⟨⟨⟨subset_univ _, by decide⟩, ⟨0, by simp, 1, by simp, by decide, by decide⟩⟩, by decide⟩
  have hmem' : ({0, 1} : Finset (Fin 4)) ∈ markedFamily (Finset.univ : Finset (Fin 4)) exF 2 :=
    (mem_filter.1 hmem).1
  have h1 : 0 < ((markedFamily (Finset.univ : Finset (Fin 4)) exF 2).filter
      (fun S => xset exF S = {0, 1})).card := Finset.card_pos.2 ⟨_, hmem⟩
  have h2 : 0 < (markedFamily (Finset.univ : Finset (Fin 4)) exF 2).card := Finset.card_pos.2 ⟨_, hmem'⟩
  positivity

open Classical in
/-- The conclusion of `lemma4_state` fails for the non-admissible extraction `{0}`. -/
theorem lemma4_state_needs_outcome :
    dropEntries ({0} : Finset (Fin 4))
        (postState exF (uniformState (markedFamily (Finset.univ : Finset (Fin 4)) exF 2)) {0}) ≠
      uniformState (reducedFamily (Finset.univ : Finset (Fin 4)) exF 2 {0}) := by
  intro h
  have := congrFun h {2}
  have hx : xset exF ({2} ∪ {0} : Finset (Fin 4)) ≠ {0} := by decide
  have hmem : ({2} : Finset (Fin 4)) ∈ reducedFamily (Finset.univ : Finset (Fin 4)) exF 2 {0} := by
    simp only [reducedFamily, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, by decide⟩, ?_⟩
    · decide
    · rintro ⟨x, hx, y, hy, hxy, _⟩
      simp at hx hy
      exact hxy (hx.trans hy.symm)
  simp only [dropEntries, postState, uniformState] at this
  rw [if_pos (by decide), if_neg hx, if_pos hmem] at this
  have hc : 0 < ((reducedFamily (Finset.univ : Finset (Fin 4)) exF 2 {0}).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  have : ((Real.sqrt ((reducedFamily (Finset.univ : Finset (Fin 4)) exF 2 {0}).card : ℝ))⁻¹ : ℝ) = 0 := by
    exact_mod_cast this.symm
  have h2 := Real.sqrt_pos.2 hc
  exact (inv_pos.2 h2).ne' this

end CollList
