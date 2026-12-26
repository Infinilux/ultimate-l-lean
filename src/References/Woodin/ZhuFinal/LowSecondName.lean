import LowHCSecondPure
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1800000

theorem counted_real_name_exists {w R z f g y:M.Domain}
    (real:Baire_d J w R) (zw:M.mem z w) (idx:Kc_index_d J w f g) (yr:M.mem y R) :
    ∃ p,M.mem p R∧Kh_name_d w z f g p y := by
  obtain ⟨_,all⟩ := gh_counted_omega_reals Z real.1
  obtain ⟨T,h,cover⟩ := all y (fn0_of_function_l K ((real.2 y).mp yr))
  obtain ⟨p,D,F,binary,iso⟩ := kc_object_encode_l Z real.1 zw idx cover
  exact ⟨p,(real.2 p).mpr (fn0_function_l K binary.1),⟨D,T,F,iso⟩⟩

theorem named_valid {w R z f g b c:M.Domain} (real:Baire_d J w R)
    (ze:∀ t,¬M.mem t z) (zw:M.mem z w) (idx:Kc_index_d J w f g)
    (br:M.mem b R) (bn:Kh_name_d w z f g b c) :
    Rt_truth_d z R kc_valid_t (fun i=>[f,g,b].get i) := by
  obtain ⟨D,T,F,iso⟩ := bn
  exact iso.valid_l Z real.1 ze zw
    (fun u=>(real.2 u).trans ⟨fn0_of_function_l K,fn0_function_l K⟩)
    idx (fn0_of_function_l K ((real.2 b).mp br))


#print axioms counted_real_name_exists
#print axioms named_valid
end UltimateL.RouteUniform
