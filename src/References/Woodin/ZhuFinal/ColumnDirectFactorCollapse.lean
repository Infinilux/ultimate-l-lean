import ColumnDirectBoundedWitness
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

set_predicate VpDirectValue / vpDirectValue_m (Q h f b) in M using Z.1 :=
  ⟪∃q∈Q,f∈q∧rd_entry0_sat_l(q,b,h)⟫

structure VpDirectRead (U X Q h B:M.Domain):Prop where
  trans:M.TransitiveSet B
  bounds:∀f b,VpDirectValue Q h f b→M.mem f X∧M.mem b B
  total:∀f,M.mem f X→∃b,M.mem b B∧VpDirectValue Q h f b
  onto:∀b,M.mem b B→∃f,M.mem f X∧VpDirectValue Q h f b
  eq_read:∀f g b c,VpDirectValue Q h f b→VpDirectValue Q h g c→(RelEq U f g↔b=c)
  mem_read:∀f g b c,VpDirectValue Q h f b→VpDirectValue Q h g c→(RelLt U f g↔M.mem b c)

include Z in
theorem vp_direct_factor_read {D F V U X Q L h B:M.Domain}
    (ultra:Maximal_d (ℳ:=M) D U) (secs:RelSectionSet D F V X)
    (quo:RelQuotient U X Q)
    (law:∀q r,Rd_entry_d q r L↔M.mem q Q∧M.mem r Q∧RelClassLt U q r)
    (iso:Wc_iso_d Q L B h):
    VpDirectRead U X Q h B := by
  refine ⟨iso.transitive,?_,?_,?_,?_,?_⟩
  · rintro f b ⟨q,qq,fq,qb⟩
    exact ⟨(class_rebase Z ultra.1 secs quo qq fq).1,(iso.function.bound_l qb).2⟩
  · intro f fx
    obtain ⟨q,fc⟩:=relative_class_exists Z U X f
    have qq: M.mem q Q:=(quo q).mpr ⟨f,fx,fc⟩
    obtain ⟨b,bB,qb⟩:=iso.function.2.1 q qq
    exact ⟨b,bB,q,qq,class_contains Z ultra.1 secs fx fc,qb⟩
  · intro b bB
    obtain ⟨q,qq,qb⟩:=iso.onto b bB
    obtain ⟨f,fx,fc⟩:=(quo q).mp qq
    exact ⟨f,fx,q,qq,class_contains Z ultra.1 secs fx fc,qb⟩
  · rintro f g b c ⟨q,qq,fq,qb⟩ ⟨r,rq,gr,rc⟩
    refine ((vp_factor_class_eq Z ultra.1 secs quo qq rq fq gr).symm).trans ⟨?_,?_⟩
    · intro eq
      exact (fn0_function_l K iso.function).1.2 q b c qb (eq.symm ▸ rc)
    · intro eq
      exact iso.injective q qq r rq b (iso.function.bound_l qb).2 qb (eq.symm ▸ rc)
  · rintro f g b c ⟨q,qq,fq,qb⟩ ⟨r,rq,gr,rc⟩
    exact ((classLt_read Z ultra.1 secs quo qq rq fq gr).symm.trans
      ((law q r).trans (and_iff_right qq |>.trans (and_iff_right rq))).symm).trans
      (iso.member q qq r rq b (iso.function.bound_l qb).2 c (iso.function.bound_l rc).2 qb rc)

theorem vp_direct_factor_collapse {w D F B V X a U:M.Domain}
    (hw:M.IsOmega w) (dc:Dc_d J w) (ultra:Maximal_d (ℳ:=M) D U) (cc:FilterZF.Cc_d w D U)
    (ff:M.IsSetFunctionFromTo J F D B) (secs:RelSectionSet D F V X)
    (cover:∀d C,Rd_entry_d d C F→M.MemberSubset C V)
    (tr:∀d C,Rd_entry_d d C F→M.TransitiveSet C)
    (localOD:∀d C v,Rd_entry_d d C F→M.mem v C→∃p,KPair_d M p a d∧Ob_d p v):
    ∃Q L C h,RelQuotient U X Q∧Wc_iso_d Q L C h∧VpDirectRead U X Q h C := by
  obtain ⟨Q,quo⟩:=relative_quotient_exists Z U X
  obtain ⟨L,wf,law⟩:=vp_factor_membership_quotient Z hw dc ultra cc secs quo
  obtain ⟨C,h,iso⟩:=wc_iso_exists_l K (ZF.separates_l Z) wf
    (fun q qq r rq eq=>vp_factor_extensional Z ultra ff secs quo law cover tr localOD q r qq rq eq)
  exact ⟨Q,L,C,h,quo,iso,vp_direct_factor_read Z ultra secs quo law iso⟩

#print axioms vp_direct_factor_read
#print axioms vp_direct_factor_collapse
end UltimateL.RouteCol

