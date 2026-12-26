import LowHCGeneratedMemberCore

namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 400000
attribute [local irreducible] hcSeedFormula lowConstructibleHC lowConstructibleMatrix lowGeneratedMemberHC

noncomputable def lowGeneratedMemberReal : Rt_form_m 5 :=
  kc_hc_compile_m lowGeneratedMemberHC 0 1 (fun i=>[2,3,4].get i)

theorem lowGeneratedMemberReal_read {w R z f g pa pb px a b x : M.Domain}
    (hw:M.IsOmega w) (dc:Dc_d J w) (hz:∀ t,¬M.mem t z) (zw:M.mem z w)
    (real:∀ r,M.mem r R↔Fn0_d w w r) (idx:Kc_index_d J w f g)
    (an:Kh_name_d w z f g pa a) (bn:Kh_name_d w z f g pb b) (xn:Kh_name_d w z f g px x) :
    Rt_truth_d z R lowGeneratedMemberReal (fun i=>[f,g,pa,pb,px].get i) ↔
      ∃ S,Seed (M:=M) a b S ∧ La_d S x := by
  have hc {p t : M.Domain} (name:Kh_name_d w z f g p t) : Kh_counted_d w t := by
    obtain ⟨D,T,F,iso⟩ := name
    obtain ⟨h,hf⟩ := iso.cover_kp_l K
    exact ⟨T,h,hf⟩
  unfold lowGeneratedMemberReal
  refine (kc_hc_compile_truth_l Z hw dc hz zw real (fun t ht=>(hz t ht).elim)
    lowGeneratedMemberHC 0 1 (fun i=>[2,3,4].get i) (fun i=>[f,g,pa,pb,px].get i)
    (fun i=>[a,b,x].get i) idx ?_).trans
    (lowGeneratedMemberHC_read Z hw dc (hc an) (hc bn) (hc xn))
  exact Fin.cases an (Fin.cases bn (Fin.cases xn (fun i=>i.elim0)))

#print axioms lowGeneratedMemberHC_read
#print axioms lowGeneratedMemberReal_read
end UltimateL.RouteUniform
