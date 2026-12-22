import Arborescence.Main
import Arborescence.Content

/-!
# Axioms of the main theorems

Run with `lake env lean Arborescence/AxiomsQuery.lean`. Every theorem may depend only on `propext`, `Classical.choice`
and `Quot.sound`. The results cited from the literature appear as hypotheses (`DHHMThm23`, `DHHMThm24`, `RandOR`,
`TopKSpec`, `TopKCostSpec`), not as axioms.
-/

-- Theorem 1
#print axioms Arborescence.upper_general
#print axioms Arborescence.theorem1_array
#print axioms Arborescence.theorem1_matrix
#print axioms Arborescence.thm1_array
#print axioms Arborescence.thm1_matrix
#print axioms Arborescence.solveM_replay
#print axioms Arborescence.solveM_accounting
#print axioms Arborescence.runM_replay
#print axioms Arborescence.stepM_replay
-- Theorem 2
#print axioms Arborescence.quantum_matrix_lb
#print axioms Arborescence.quantum_array_lb
#print axioms Arborescence.classical_lb
#print axioms Arborescence.thm2_matrix
#print axioms Arborescence.thm2_array
#print axioms Arborescence.thm2_classical_matrix
#print axioms Arborescence.thm2_classical_array
#print axioms Arborescence.array_family_arith
#print axioms Arborescence.card_OJ_matrix

-- Hidden parents
#print axioms Arborescence.quantum_hidden_lb
#print axioms Arborescence.classical_hidden_lb
#print axioms Arborescence.hidden_post
#print axioms Arborescence.hidden_arith
-- Non-vacuity
#print axioms Arborescence.Content.content_hidden_hyp
#print axioms Arborescence.Content.content_upper
#print axioms Arborescence.Content.star_not_min
#print axioms Arborescence.Content.none_wrong
#print axioms Arborescence.Content.wrong_program_fails
#print axioms Arborescence.Content.content_classical_hyp
#print axioms Arborescence.Content.content_classical_card
#print axioms Arborescence.Content.content_quantum_hyp
#print axioms Arborescence.Content.content_quantum_wrong
#print axioms Arborescence.Content.content_matrix
