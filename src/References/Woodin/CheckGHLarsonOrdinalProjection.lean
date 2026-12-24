import UltimateL_WoodinGHLarsonDetermined
import UltimateL_WoodinGHLarsonStrongProjection
import UltimateL_WoodinGHVoteChartedBoundary

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem check_gh_larson_filter_bit_projection {w κ A X B V E I : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (bits : M.MemberSubset I w) (playbit : M.IsCartesianProduct J A κ I)
    (left : M.IsCartesianProduct J X w A)
    (meaning : ∀ x, Fn0_d w w x → (M.mem x E ↔
      ∃ z, Fn0_d w X z ∧ M.IsLeftFunctionProjection J x z w w ∧ GhLarsonAllChecks w X B V z)) :
    GhOrdinaryProjection Z w κ E :=
  gh_larson_ordinal_projection_of_filter_bit_table Z hw inf bits playbit left meaning

#print axioms check_gh_larson_filter_bit_projection
#print axioms gh_larson_checked_path_mem_of_iwin
end UltimateL.Intro.RankMarker
#print axioms UltimateL.Intro.RankMarker.gh_larson_projection_of_generic_code_and_iwin
#print axioms UltimateL.Intro.RankMarker.gh_larson_projection_of_strong_generic_code

#check UltimateL.Intro.RankMarker.gh_larson_9_4_of_strong_ordinal_code
#print axioms UltimateL.Intro.RankMarker.gh_larson_9_4_of_strong_ordinal_code
