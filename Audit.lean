/-
Audit file: run `lake env lean Audit.lean`.
Prints the axioms used by every main result. Expected output for each:
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no custom axioms).
-/
import BilevelNTK

-- Convex-analysis toolkit (Appendix C.3)
#print axioms BilevelNTK.LSmoothOn.descent_upper
#print axioms BilevelNTK.FeasibleSet.proj_nonexpansive
#print axioms BilevelNTK.prox_decrease
#print axioms BilevelNTK.norm_gradMap_le
#print axioms BilevelNTK.gradMap_sq_le_moreauGrad_sq
-- Proposition 2.1, Lemma F.3, Proposition F.4
#print axioms BilevelNTK.BilevelLS.lemma_F3_h
#print axioms BilevelNTK.BilevelLS.lemma_F3_a
#print axioms BilevelNTK.BilevelLS.prop_F4
#print axioms BilevelNTK.BilevelLS.hasFDerivAt_Fval
#print axioms BilevelNTK.BilevelLS.prop_2_1
-- Lemmas C.1–C.4, Theorem C.5, Theorem 2.4, Corollary C.6
#print axioms BilevelNTK.BilevelLS.lemma_C1
#print axioms BilevelNTK.BilevelLS.lemma_C2
#print axioms BilevelNTK.BilevelLS.lemma_C3
#print axioms BilevelNTK.one_step_pathwise
#print axioms BilevelNTK.theorem_C5
#print axioms BilevelNTK.theorem_2_4
#print axioms BilevelNTK.corollary_C6
#print axioms BilevelNTK.condExp_indep_comp
#print axioms BilevelNTK.theorem_2_4_algorithm
-- Lemmas D.1–D.3, Proposition D.6
#print axioms BilevelNTK.lemma_D1
#print axioms BilevelNTK.lemma_D2
#print axioms BilevelNTK.lemma_D3
#print axioms BilevelNTK.prop_D6
-- Network and kernels: Lemmas E.1, E.2
#print axioms BilevelNTK.fNN_mirrored
#print axioms BilevelNTK.Km_eq
#print axioms BilevelNTK.lemma_E1
#print axioms BilevelNTK.lemma_E2
-- Lemma E.4
#print axioms BilevelNTK.lemma_E4
-- Lemmas E.7–E.9, Corollary E.10
#print axioms BilevelNTK.gram_quad_ge
#print axioms BilevelNTK.lemma_E7
#print axioms BilevelNTK.le_lamMin_of_coercive
#print axioms BilevelNTK.lemma_E8_antipodal
#print axioms BilevelNTK.lemma_E8_det
#print axioms BilevelNTK.lemma_E8_density
#print axioms BilevelNTK.lemma_E8_union
#print axioms BilevelNTK.lemma_E8_eps
#print axioms BilevelNTK.lemma_E8_pair
#print axioms BilevelNTK.lemma_E8_full
#print axioms BilevelNTK.lemma_E9
#print axioms BilevelNTK.corollary_E10
#print axioms BilevelNTK.corollary_E10_prob
-- Lemmas E.13, E.15, E.16, E.19
#print axioms BilevelNTK.lemma_E13_NTK
#print axioms BilevelNTK.lemma_E13_NN
#print axioms BilevelNTK.lemma_E15
#print axioms BilevelNTK.gaussian_tail
#print axioms BilevelNTK.lemma_E16
#print axioms BilevelNTK.lemma_E19_core
#print axioms BilevelNTK.lemma_E19_simplified
#print axioms BilevelNTK.lemma_E19_final
-- Lemma E.21
#print axioms BilevelNTK.effective_dim_bound
#print axioms BilevelNTK.capacity_const_eq
#print axioms BilevelNTK.moment_condition
#print axioms BilevelNTK.lemma_E21
-- Propositions E.22, E.25
#print axioms BilevelNTK.prop_E22_bound
#print axioms BilevelNTK.prop_E22_prob
#print axioms BilevelNTK.prop_E25_decomp
#print axioms BilevelNTK.prob_Etheta0
#print axioms BilevelNTK.prob_R
#print axioms BilevelNTK.prob_C
#print axioms BilevelNTK.prop_E25_rate
#print axioms BilevelNTK.prop_E25
-- Propositions D.4, D.5, 3.1 and Corollary 3.2
#print axioms BilevelNTK.prop_D4_sup_on_good
#print axioms BilevelNTK.log_LPsi_le
#print axioms BilevelNTK.log_N_le
#print axioms BilevelNTK.prop_D4_eq28
#print axioms BilevelNTK.D4_algebra
#print axioms BilevelNTK.prop_D4_rate
#print axioms BilevelNTK.prop_D4
#print axioms BilevelNTK.prop_D4_final
#print axioms BilevelNTK.prop_D5
#print axioms BilevelNTK.prop_3_1
#print axioms BilevelNTK.corollary_3_2
#print axioms BilevelNTK.corollary_3_2_rates
-- Corollary G.5, Lemmas G.6, G.7, Equation (69), Corollary G.8
#print axioms BilevelNTK.cor_G5
#print axioms BilevelNTK.lemma_G6_norm
#print axioms BilevelNTK.lemma_G6_bij
#print axioms BilevelNTK.lemma_G7_left_inv
#print axioms BilevelNTK.lemma_G7_right_inv
#print axioms BilevelNTK.analytic_xhat
#print axioms BilevelNTK.analytic_phiInv
#print axioms BilevelNTK.eq_69
#print axioms BilevelNTK.cor_G8
-- Corollary G.9, Lemmas G.10, G.11
#print axioms BilevelNTK.mu_two_sided
#print axioms BilevelNTK.cor_G9_sub
#print axioms BilevelNTK.cor_G9_sup
#print axioms BilevelNTK.cor_G9_proper
#print axioms BilevelNTK.eval_neg_of_isHomogeneous
#print axioms BilevelNTK.lemma_G10
#print axioms BilevelNTK.lemma_G11_sub
#print axioms BilevelNTK.lemma_G11_sup
-- Theorem G.12, Corollary G.13
#print axioms BilevelNTK.chart_independence
#print axioms BilevelNTK.theorem_G12_step1
#print axioms BilevelNTK.normEquiv_of_one_sided
#print axioms BilevelNTK.theorem_G12_step3
#print axioms BilevelNTK.L2_density_equiv
#print axioms BilevelNTK.cor_G13
-- Appendix H
#print axioms BilevelNTK.rkhs_L2_bound
#print axioms BilevelNTK.nonzero_eigen_transfer
#print axioms BilevelNTK.interp_embed
-- Appendix I
#print axioms BilevelNTK.lemma_I1_value
#print axioms BilevelNTK.lemma_I1_min
#print axioms BilevelNTK.deltaStar_lt_one
#print axioms BilevelNTK.lemma_I2
#print axioms BilevelNTK.lemma_I3
#print axioms BilevelNTK.lemma_I4
#print axioms BilevelNTK.lemma_I5
#print axioms BilevelNTK.lemma_I6_2
#print axioms BilevelNTK.lemma_I7
#print axioms BilevelNTK.lemma_I8
#print axioms BilevelNTK.lemma_I9
#print axioms BilevelNTK.lemma_I10_i
#print axioms BilevelNTK.lemma_I10_ii
#print axioms BilevelNTK.lemma_I10_iii
#print axioms BilevelNTK.remark_C7
-- Non-vacuity checks
#print axioms BilevelNTK.Sanity.lemma_E21_nonvacuous
#print axioms BilevelNTK.Sanity.cor_G9_nonvacuous
#print axioms BilevelNTK.Sanity.prop_E25_nonvacuous
#print axioms BilevelNTK.Sanity.prop_D4_nonvacuous
