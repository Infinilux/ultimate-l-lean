import LowHCConstructibleFormula

namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

noncomputable def lowConstructibleReal : Rt_form_m 4 :=
  kc_hc_compile_m lowConstructibleHC 0 1 (fun i => [2,3].get i)

theorem lowConstructibleReal_read {w R z f g s a S A : M.Domain}
    (hw:M.IsOmega w) (dc:Dc_d J w) (hz:∀ t,¬ M.mem t z) (zw:M.mem z w)
    (real:∀ r,M.mem r R ↔ Fn0_d w w r) (idx:Kc_index_d J w f g)
    (sn:Kh_name_d w z f g s S) (an:Kh_name_d w z f g a A) (tr:M.TransitiveSet S) :
    Rt_truth_d z R lowConstructibleReal (fun i=>[f,g,s,a].get i) ↔ La_d S A := by
  have shc : Kh_counted_d w S := by
    obtain ⟨D,T,F,iso⟩ := sn
    obtain ⟨h,hf⟩ := iso.cover_kp_l K
    exact ⟨T,h,hf⟩
  have ahc : Kh_counted_d w A := by
    obtain ⟨D,T,F,iso⟩ := an
    obtain ⟨h,hf⟩ := iso.cover_kp_l K
    exact ⟨T,h,hf⟩
  unfold lowConstructibleReal
  refine (kc_hc_compile_truth_l Z hw dc hz zw real (fun t ht=>(hz t ht).elim)
    lowConstructibleHC 0 1 (fun i => [2,3].get i) (fun i=>[f,g,s,a].get i)
    (fun i=>[S,A].get i) idx ?_).trans (lowConstructibleHC_read Z hw dc tr shc ahc)
  exact Fin.cases sn (Fin.cases an (fun i=>i.elim0))

#print axioms lowConstructibleReal_read
end UltimateL.RouteUniform
