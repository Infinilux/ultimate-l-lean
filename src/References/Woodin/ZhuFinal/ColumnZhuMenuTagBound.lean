import ColumnZhuMenuTreeFamily
import ColumnVpGuardTreeSmall
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

include Z in
theorem vp_menu_tag_injection {w R θ η I X V P : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (ηθ : M.mem η θ) (is : M.MemberSubset I η)
    (xp : M.IsCartesianProduct J X w w) (vp : M.IsCartesianProduct J V η X)
    (pp : M.IsCartesianProduct J P I V) :
    ∃ ρ j,M.mem ρ θ ∧ M.IsSetInjectionFromTo J j P ρ := by
  obtain ⟨ν,_,_,wv,vt,_⟩ := gh_reflecting_ranks Z real th ηθ η
  have wt := th.1.transitive ν vt w wv
  obtain ⟨κ,κt,inf,ηκ,wκ⟩ := ZF.common_cardinal_l J Z th.1 wt ηθ wt
  obtain ⟨Ix,ix⟩ := ZF.exists_inclusionInjection Z J is
  obtain ⟨h,hf⟩ := ηκ
  obtain ⟨ih,ifi⟩ := ZF.exists_compositionInjection Z J ix hf
  have Xκ := ZF.infinite_product_l J Z real.1 inf wκ wκ xp
  have Vκ := ZF.infinite_product_l J Z real.1 inf ⟨h,hf⟩ Xκ vp
  obtain ⟨j,ji⟩ := ZF.infinite_product_l J Z real.1 inf ⟨ih,ifi⟩ Vκ pp
  exact ⟨κ,j,κt,ji⟩

#print axioms vp_menu_tag_injection
end UltimateL.RouteCol

