import WeightedEdit.Basic
import WeightedEdit.EDLemmas
import WeightedEdit.PMCost
import WeightedEdit.Exchange
import WeightedEdit.Pad
import WeightedEdit.Paths
import WeightedEdit.Anchors
import WeightedEdit.Budget
import WeightedEdit.LZ
import WeightedEdit.Window
import WeightedEdit.AnchorWindow
import WeightedEdit.AnchorConverse

#print axioms WeightedEdit.ed_induction
#print axioms WeightedEdit.ed_nonneg
#print axioms WeightedEdit.ed_mono
#print axioms WeightedEdit.ed_scale
#print axioms WeightedEdit.unit_normalized
#print axioms WeightedEdit.cap_normalized
#print axioms WeightedEdit.unit_le_of_normalized
#print axioms WeightedEdit.le_mul_unit
#print axioms WeightedEdit.cost_mono
#print axioms WeightedEdit.cost_scale
#print axioms WeightedEdit.weighted_comparison
#print axioms WeightedEdit.ed_cap_le
#print axioms WeightedEdit.ed_le_of_ed_cap_le
#print axioms WeightedEdit.ed_eq_of_ed_cap_le
#print axioms WeightedEdit.ed_le_iff_ed_cap_le
#print axioms WeightedEdit.ed_map_le
#print axioms WeightedEdit.weighted_comparison_nonvacuous
#print axioms WeightedEdit.cap_strict
#print axioms WeightedEdit.PMCost.seg_read_le
#print axioms WeightedEdit.PMCost.decision_le
#print axioms WeightedEdit.PMCost.reporting_le
#print axioms WeightedEdit.PMCost.general_weights_le
#print axioms WeightedEdit.PMCost.improves_previous
#print axioms WeightedEdit.PMCost.core_ineq
#print axioms WeightedEdit.ed_unit_ge_sub
#print axioms WeightedEdit.ed_unit_ge_sub'
#print axioms WeightedEdit.ed_unit_ge_max
#print axioms WeightedEdit.left_count
#print axioms WeightedEdit.right_count
#print axioms WeightedEdit.fixed_end_count
#print axioms WeightedEdit.power_split
#print axioms WeightedEdit.geom_sqrt_le
#print axioms WeightedEdit.Exchange.endp_append
#print axioms WeightedEdit.Exchange.cost_append
#print axioms WeightedEdit.Exchange.exchange
#print axioms WeightedEdit.pad_cost_le
#print axioms WeightedEdit.pad_cost_ge
#print axioms WeightedEdit.pad_cost_eq
#print axioms WeightedEdit.pad_cost_ge_len
#print axioms WeightedEdit.padWeights_unit
#print axioms WeightedEdit.pad_cost_eq_example
#print axioms WeightedEdit.pad_cost_excess_example
#print axioms WeightedEdit.Exchange.offset_le
#print axioms WeightedEdit.Exchange.exists_split_col
#print axioms WeightedEdit.Exchange.left_common_point
#print axioms WeightedEdit.Exchange.right_common_point
#print axioms WeightedEdit.Exchange.weighted_anchor
#print axioms WeightedEdit.Exchange.lzCompression_zero
#print axioms WeightedEdit.Exchange.lzGrowth_zero
#print axioms WeightedEdit.Exchange.weighted_anchor_instance
#print axioms WeightedEdit.Budget.level_le
#print axioms WeightedEdit.Budget.total_le
#print axioms WeightedEdit.Budget.valid_example
#print axioms WeightedEdit.Budget.level_example
#print axioms WeightedEdit.Exchange.lzGrowth_lzSize
#print axioms WeightedEdit.Exchange.lzSize_le_length
#print axioms WeightedEdit.Exchange.lzSize_id
#print axioms WeightedEdit.Exchange.lzSize_const_le
#print axioms WeightedEdit.Exchange.offset_diff_le
#print axioms WeightedEdit.Exchange.restrict_through
#print axioms WeightedEdit.Exchange.exists_leastLocal
#print axioms WeightedEdit.Exchange.ustep_le_wstep
#print axioms WeightedEdit.Exchange.leastLocal_le
#print axioms WeightedEdit.Exchange.anchor_forward
#print axioms WeightedEdit.Exchange.converse_left
#print axioms WeightedEdit.Exchange.converse_right
#print axioms WeightedEdit.Exchange.anchor_converse
#print axioms WeightedEdit.Exchange.anchor_exists
