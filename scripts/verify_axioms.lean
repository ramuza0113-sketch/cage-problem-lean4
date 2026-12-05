import CageProblem

/-!
# Automated Kernel Axiom Verification Script

Run via:
```bash
lake env lean scripts/verify_axioms.lean
```
Every declaration below must depend solely on Lean's standard foundational axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero custom `axiom`s.
-/

-- Module 1: `CageProblem.Basic` (3 declarations)
#print axioms CageProblem.cageLowerBound_le_of_upperBound
#print axioms CageProblem.ncard_neighborSet_eq_degree
#print axioms CageProblem.RegularBipartiteIncidence.card_points_eq_card_lines

-- Module 2: `CageProblem.BilateralGood` (10 declarations)
#print axioms CageProblem.isLeftGood_of_twoCharacter
#print axioms CageProblem.isRightGood_of_twoCharacter
#print axioms CageProblem.bilateral_superposition_isGood
#print axioms CageProblem.surviving_point_degree
#print axioms CageProblem.surviving_line_degree
#print axioms CageProblem.goodStructure_card_eq
#print axioms CageProblem.bilateral_surviving_order
#print axioms CageProblem.excisedLeviGraph_girth_ge
#print axioms CageProblem.theorem2_hyperbolic_order_identity
#print axioms CageProblem.theorem3_tits_duality_order_identity

-- Module 3: `CageProblem.BipartiteCascade` (4 declarations)
#print axioms CageProblem.egirth_le_three_of_triangle
#print axioms CageProblem.egirth_le_four_of_quad
#print axioms CageProblem.vertexSpliceGraph_regular
#print axioms CageProblem.bipartiteEdgeSpliceGraph_regular_and_bipartite

-- Module 4: `CageProblem.AffineObstruction` (5 declarations)
#print axioms CageProblem.Affine1D.mul_comm_of_scale_eq_one
#print axioms CageProblem.Affine1D.commutator_scale_eq_one
#print axioms CageProblem.Affine1D.commutators_comm
#print axioms CageProblem.metabelian_length7_collision
#print axioms CageProblem.affine1D_length7_collision

-- Module 5: `CageProblem.KernelVerifier` (1 declaration)
#print axioms CageProblem.KernelVerifier.checkRegularGirth_sound

-- Module 6: `CageProblem.Certificates` (14 declarations -> 37 total audited declarations!)
#print axioms CageProblem.Certificates.upper_petersen_3_5_10
#print axioms CageProblem.Certificates.upper_heawood_3_6_14
#print axioms CageProblem.Certificates.upper_mcgee_3_7_24
#print axioms CageProblem.Certificates.upper_tutte_coxeter_3_8_30
#print axioms CageProblem.Certificates.upper_robertson_4_5_19
#print axioms CageProblem.Certificates.upper_pg23_4_6_26
#print axioms CageProblem.Certificates.upper_wong_5_5_30
#print axioms CageProblem.Certificates.upper_pg24_5_6_42
#print axioms CageProblem.Certificates.upper_okeefe_wong_6_5_40
#print axioms CageProblem.Certificates.upper_pg25_6_6_62
#print axioms CageProblem.Certificates.upper_hoffman_singleton_7_5_50
#print axioms CageProblem.Certificates.upper_pg23_vertex_spliced_4_5_25
#print axioms CageProblem.Certificates.upper_tutte_odd_spliced_3_7_28
#print axioms CageProblem.Certificates.upper_tutte_edge_spliced_3_6_28
