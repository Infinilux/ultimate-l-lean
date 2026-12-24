import UltimateL_WoodinGHLarsonCHRoute
import UltimateL_WoodinGHLarsonSmallCollapseModel
import UltimateL_WoodinGHCountedQuery

/-! The actual arithmetic cone: first make CH on a true S-cone,
then use CH in all higher fibres to prove the second cardinal bound
on the same degrees. No pointwise arithmetic hypothesis is left. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_actual_arithmetic_cone
    {w R S ξ D U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : Maximal_d (ℳ:=M) D U) :
    ∃ G, M.mem G U ∧ ∀ d, M.mem d G → M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d :=
  gh_larson_good_arithmetic_large_of_routes Z real.1 degrees mu ultra
    (gh_larson_actual_ch_route Z real ad dc oξ sξ)
    (fun _ _ seed xr up => gh_larson_gch_of_upper_ch Z real ad dc oξ sξ seed xr up)

/-- The same actual S-degree space and its actual countably complete
ultrafilter also carry a measure-one arithmetic subset. -/
theorem gh_larson_actual_arithmetic_measure
    {w R S ξ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ) :
    ∃ D U G, GhSDegrees S R D ∧ GhSCone (M:=M) R D U ∧
      Maximal_d (ℳ:=M) D U ∧ FilterZF.Cc_d w D U ∧ M.mem G U ∧
      ∀ d, M.mem d G → M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d := by
  have rcc := gh_choice_of_dc Z real.1 (baire_nonempty_l J Z real) dc
  obtain ⟨D,U,degrees,mu,ultra,cc⟩ := gh_s_cone_ultrafilter Z real ad rcc S
  obtain ⟨G,gu,law⟩ := gh_larson_actual_arithmetic_cone Z real ad dc oξ sξ degrees mu ultra
  exact ⟨D,U,G,degrees,mu,ultra,cc,gu,law⟩

#print axioms gh_larson_actual_arithmetic_cone
#print axioms gh_larson_actual_arithmetic_measure
end UltimateL.Intro.RankMarker
