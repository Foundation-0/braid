/-
  PrintAxioms.lean — Prints exact kernel axiom dependencies for all public
  theorems in BraidCore. Every output line must read `does not depend on any axioms`.
-/

import BraidCore

-- BraidCore.ExactArith (24 theorems)
#print axioms BraidCore.Z.eq_refl
#print axioms BraidCore.Z.eq_symm
#print axioms BraidCore.Z.eq_trans
#print axioms BraidCore.Z.eq_add
#print axioms BraidCore.Z.eq_neg
#print axioms BraidCore.Z.eq_sub
#print axioms BraidCore.Z.add_comm
#print axioms BraidCore.Z.add_assoc
#print axioms BraidCore.Z.add_zero
#print axioms BraidCore.Z.zero_add
#print axioms BraidCore.Z.add_neg_cancel
#print axioms BraidCore.Z.mul_comm
#print axioms BraidCore.Z.mul_add
#print axioms BraidCore.Z.add_mul
#print axioms BraidCore.Z.eq_mul_right
#print axioms BraidCore.Z.eq_mul_left
#print axioms BraidCore.Z.eq_mul
#print axioms BraidCore.Z.eq_sq
#print axioms BraidCore.Z.mul_assoc
#print axioms BraidCore.Z.add4_swap
#print axioms BraidCore.Z.add_self_eq_two_mul
#print axioms BraidCore.Z.sq_nonneg
#print axioms BraidCore.Z.sq_eq_zero_iff
#print axioms BraidCore.Z.le_add_nonneg
#print axioms BraidCore.Z.add_nonneg_eq_zero_left
#print axioms BraidCore.Z.add_nonneg_eq_zero_right
#print axioms BraidCore.Z.le_of_eq_left
#print axioms BraidCore.Z.le_of_eq_right
#print axioms BraidCore.Z.lt_of_eq_left
#print axioms BraidCore.Z.lt_of_eq_right
#print axioms BraidCore.Z.add_lt_left_iff
#print axioms BraidCore.Z.add_sq_identity
#print axioms BraidCore.Z.mul_pos_nat_lt_iff
#print axioms BraidCore.Z.mul_pos_nat_eq_iff
#print axioms BraidCore.Z.eq_mul_nat_pos_zero
#print axioms BraidCore.Q.den_mul_eq
#print axioms BraidCore.Q.eq_zero_iff
#print axioms BraidCore.Q.lt_zero_iff
#print axioms BraidCore.Q.add_lt_left_iff

-- BraidCore.DagBlindness (7 theorems)
#print axioms BraidCore.path_strict_rank_increase
#print axioms BraidCore.dag_no_nontrivial_cycle
#print axioms BraidCore.dag_no_self_loop
#print axioms BraidCore.dag_no_mutual_duality
#print axioms BraidCore.dag_no_three_cycle
#print axioms BraidCore.retro_cycle_witness
#print axioms BraidCore.cyclic_retrodiction_not_dag

-- BraidCore.LockKeyExact (8 theorems)
#print axioms BraidCore.Vec3.normSq_nonneg
#print axioms BraidCore.Vec3.normSq_eq_zero_iff
#print axioms BraidCore.Vec3.normSq_add_identity
#print axioms BraidCore.Vec3.lock_key_strict_reduction
#print axioms BraidCore.Vec3.lock_key_exact_annihilation
#print axioms BraidCore.QVec3.lock_key_strict_reduction_q
#print axioms BraidCore.QVec3.lock_key_exact_annihilation_q
#print axioms BraidCore.anti_smuggling_carrier_guard

-- BraidCore.BorromeanHypergraph (3 theorems)
#print axioms BraidCore.borromean_three_way_cancellation
#print axioms BraidCore.borromean_strict_pairwise_stall
#print axioms BraidCore.borromean_three_way_cancellation_q

-- BraidCore.HodgeSimplicial (13 theorems)
#print axioms BraidCore.Hodge.boundary_squared_zero_partial
#print axioms BraidCore.Hodge.boundary_squared_zero
#print axioms BraidCore.Hodge.B1_adjoint
#print axioms BraidCore.Hodge.B2Partial_adjoint
#print axioms BraidCore.Hodge.B2Filled_adjoint
#print axioms BraidCore.Hodge.hodge_laplacian_quadform_eq
#print axioms BraidCore.Hodge.normSq4_nonneg
#print axioms BraidCore.Hodge.normSq4_eq_zero_iff
#print axioms BraidCore.Hodge.hodge_laplacian_psd_quadform
#print axioms BraidCore.Hodge.harmonic_cycle_iff
#print axioms BraidCore.Hodge.hodge_filled_quadform_eq
#print axioms BraidCore.Hodge.hodge_hole_witness_and_fill
#print axioms BraidCore.Hodge.hodge_filled_kernel_trivial

-- BraidCore.CayleyMenger (5 theorems)
#print axioms BraidCore.CayleyMenger.gram3_collinear_zero
#print axioms BraidCore.CayleyMenger.gram3_orthogonal_eq_cube
#print axioms BraidCore.CayleyMenger.gram3_synergistic_witness
#print axioms BraidCore.CayleyMenger.gram3_det_sq_nonneg
#print axioms BraidCore.CayleyMenger.gram3_basis_vs_coplanar
