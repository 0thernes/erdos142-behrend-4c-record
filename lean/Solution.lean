module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
public import Challenge

/-!
# Verified Solution (`Solution.lean`) — Zero `sorry`, Zero `native_decide`
-/

@[expose] public section

namespace Solution

open Behrend4cV2.CarryExclusion
open Behrend4cV2.CertParams

theorem t1_sigma_surplus : Challenge.T1_SigmaSurplusStmt :=
  lemma1_sigma_surplus_identity

theorem t2_sigma_case1_and_case2 : Challenge.T2_SigmaCase1AndCase2Stmt :=
  ⟨lemma1_sigma_case1_sum_zero, lemma1_sigma_case2_nonneg⟩

theorem t3_no_high_branch_and_children : Challenge.T3_NoHighBranchAndChildrenStmt :=
  ⟨lemma1_no_high_branch, lemma1_low_children_invariants⟩

theorem t4_midpoint_carry_and_height_gap : Challenge.T4_MidpointCarryAndHeightGapStmt :=
  ⟨lemma2_midpoint_carry, lemma3_height_gap_pos⟩

theorem t5_world_record_conversion : Challenge.T5_WorldRecordConversionStmt :=
  ⟨beats_prior_records.1, beats_prior_records.2.1, beats_prior_records.2.2.1,
   beats_prior_records.2.2.2.1,
   behrend_4c_v2_record_conversion.1, behrend_4c_v2_record_conversion.2⟩

theorem t6_geometry_and_disjointness : Challenge.T6_GeometryAndDisjointnessStmt :=
  geometry_and_disjointness_verified

end Solution
