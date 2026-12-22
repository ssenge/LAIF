import Dominators.Main
import Dominators.Content

/-! Prints the axioms of the main theorems of `Upper.lean`, `Lower.lean`, `Main.lean` and of `Content.lean`. -/

-- Upper.lean
#print axioms Dominators.lvTry_bad
#print axioms Dominators.lvTry_used
#print axioms Dominators.lvTry_charge
#print axioms Dominators.runM_outs
#print axioms Dominators.runM_bad
#print axioms Dominators.runM_used
#print axioms Dominators.domAug_correct
#print axioms Dominators.domAug_bad
#print axioms Dominators.domAug_cost
#print axioms Dominators.domProg_prob
#print axioms Dominators.domProg_main
#print axioms Dominators.dfsProg_main
#print axioms Dominators.lemma1_array_program
#print axioms Dominators.lemma1_matrix_program
#print axioms Dominators.theorem2_array
#print axioms Dominators.theorem2_matrix
#print axioms Dominators.bridgeM_outs
#print axioms Dominators.bridgeM_bad
#print axioms Dominators.bridgeM_used
#print axioms Dominators.bridge_correct
#print axioms Dominators.bridgeAug_correct
#print axioms Dominators.bridgeProg_prob
#print axioms Dominators.bridgeProg_main
#print axioms Dominators.theorem3_bridges_array
#print axioms Dominators.theorem3_bridges_matrix
-- Lower.lean
#print axioms Dominators.theorem2_lower_quantum
#print axioms Dominators.theorem2_lower_classical
#print axioms Dominators.theorem3_lower_bridges_quantum
#print axioms Dominators.theorem3_lower_strongBridges_quantum
#print axioms Dominators.theorem3_lower_saps_quantum
#print axioms Dominators.theorem3_lower_bridges_classical
#print axioms Dominators.theorem3_lower_strongBridges_classical
#print axioms Dominators.theorem3_lower_saps_classical
-- Main.lean
#print axioms Dominators.theorem3_upper_bridges_array
#print axioms Dominators.theorem3_upper_bridges_matrix
#print axioms Dominators.lemma1_program_array
#print axioms Dominators.lemma1_program_matrix
#print axioms Dominators.theorem2_upper_array
#print axioms Dominators.theorem2_upper_matrix
#print axioms Dominators.theorem2_matrix_both
-- Content.lean
#print axioms Dominators.perfect_searchSpec
#print axioms Dominators.perfect_minSpec
#print axioms Dominators.oneEdge_idom
#print axioms Dominators.content_theorem2_array
#print axioms Dominators.content_theorem2_matrix
#print axioms Dominators.content_wrong_program
#print axioms Dominators.perfect_isearchSpec
#print axioms Dominators.oneEdge_bridge
#print axioms Dominators.content_theorem3_array
#print axioms Dominators.content_theorem3_matrix
#print axioms Dominators.content_wrong_bridge_program
