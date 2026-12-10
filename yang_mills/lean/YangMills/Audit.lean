/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

Axiom audit: every main theorem of the project, with the axioms it depends on.
An acceptable result lists only `propext`, `Classical.choice` and `Quot.sound`.
-/
import YangMills.Measure
import YangMills.Haar
import YangMills.Gauge
import YangMills.TwoD
import YangMills.U1
import YangMills.Commutant
import YangMills.Mean
import YangMills.Word
import YangMills.Joint
import YangMills.NonAbelian2D
import YangMills.AreaLawSU
import YangMills.SubLoop
import YangMills.StrongCoupling
import YangMills.RectPath
import YangMills.StrongCouplingTorus
import YangMills.Twist
import YangMills.Cluster

#print axioms YangMills.plaquette_gaugeTransform
#print axioms YangMills.wilsonAction_gaugeTransform
#print axioms YangMills.reTr_isClassFunction
#print axioms YangMills.abs_reTr_le_one
#print axioms YangMills.wilsonActionSU_gaugeTransform
#print axioms YangMills.wilsonActionSU_nonneg
#print axioms YangMills.wilsonActionSU_one
#print axioms YangMills.SU.isCompact
#print axioms YangMills.instCompactSpaceSubtypeMatrixFinComplexMemSubmonoidSU
#print axioms YangMills.continuous_wilsonActionSU
#print axioms YangMills.abs_wilsonActionSU_le
#print axioms YangMills.partitionFunction_pos
#print axioms YangMills.partitionFunction_ne_top
#print axioms YangMills.yangMillsMeasure_isProbability
#print axioms YangMills.isMulRightInvariant_of_compact
#print axioms YangMills.isInvInvariant_of_compact
#print axioms YangMills.linkMeasure_gaugeTransform
#print axioms YangMills.yangMillsMeasure_gaugeTransform
#print axioms YangMills.integral_link_entry_eq_zero
#print axioms YangMills.chainMap_measurePreserving
#print axioms YangMills.pi_withDensity_prod
#print axioms YangMills.plaq2_measurePreserving
#print axioms YangMills.ym2_map_plaq2
#print axioms YangMills.ym2SU_map_plaq2
#print axioms YangMills.prod_plaq2_eq_wilson2
#print axioms YangMills.integral_char_wilson2
#print axioms YangMills.norm_integral_char_lt_one
#print axioms YangMills.area_law_abelian
#print axioms YangMills.u1_area_law
#print axioms YangMills.commute_SU_eq_smul_one
#print axioms YangMills.meanMat_eq_smul_one
#print axioms YangMills.meanMat_plaqDist
#print axioms YangMills.measurePreserving_update
#print axioms YangMills.integral_trace_evalW
#print axioms YangMills.ym2_map_skew2
#print axioms YangMills.row_identity
#print axioms YangMills.telescope
#print axioms YangMills.measurePreserving_curry_pi
#print axioms YangMills.nodup_varsG_wordG
#print axioms YangMills.length_varsG_wordG
#print axioms YangMills.wilsonNA_eq_evalG
#print axioms YangMills.integral_trace_wilsonNA
#print axioms YangMills.norm_integral_lt_one
#print axioms YangMills.norm_trace_SU_le
#print axioms YangMills.norm_plaqMean_SU_lt_one
#print axioms YangMills.area_law_SU
#print axioms YangMills.measurePreserving_twist
#print axioms YangMills.ym2_map_skewAt
#print axioms YangMills.integral_trace_wilsonSub
#print axioms YangMills.area_law_SU_sub
#print axioms YangMills.meanMat_haarSU_eq_zero
#print axioms YangMills.integral_obs_mul_eq_zero
#print axioms YangMills.strong_coupling_bound
#print axioms YangMills.sum_choices_le
#print axioms YangMills.card_plaq_containing_le
#print axioms YangMills.exp_neg_action_eq
#print axioms YangMills.integral_yangMills_eq
#print axioms YangMills.wilson_loop_strong_coupling
#print axioms YangMills.wilson_loop_strong_coupling_4D
#print axioms YangMills.twist_measurePreserving
#print axioms YangMills.integral_eq_zero_of_twist
#print axioms YangMills.integral_mul_of_local
#print axioms YangMills.clusterLinks_closed
#print axioms YangMills.integral_term_factor
#print axioms YangMills.integral_term_eq_zero_of_twist
#print axioms YangMills.grows_step
#print axioms YangMills.growSum_le
#print axioms YangMills.growSum_tail_le
#print axioms YangMills.grows_polymer
#print axioms YangMills.area_law_bound
#print axioms YangMills.evalG_twist
#print axioms YangMills.plaquette_twist
#print axioms YangMills.twCount_rect
#print axioms YangMills.gW_cut_twist
#print axioms YangMills.card_ge_of_occ
#print axioms YangMills.rect_cut
#print axioms YangMills.wilson_rect_area_law
#print axioms YangMills.wilson_rect_area_law_4D
#print axioms YangMills.card_linksOf_erase_le
#print axioms YangMills.rect_isClosedPath
#print axioms YangMills.pt_step_zero
#print axioms YangMills.pt_step_one
