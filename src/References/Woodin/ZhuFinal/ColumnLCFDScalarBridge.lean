import ColumnLCFDTupleCompareLarge
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4000000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

theorem scalar_tuple {c f code α:(hb_model_l Z q).Domain}
    (fr:(hb_model_l Z q).mem f src.B)
    (tag:LCEtaTag W src.v src.B src.z f code)
    (rank:LCProxyCodeRank C src.D c f α):
    ∃F,LCTupleRank C src.D c code F∧∀i,(hb_model_l Z q).mem i src.v→Rd_entry_d i α F:=by
  obtain ⟨cr,k,kr,kc,sp⟩:=tag
  obtain ⟨D0,ext,w',B',θ,A,P,a,b,t,u,extra,Top,T,Qf,Jf,N,G,pad,pkt,md,ct,ac,cn,sc,rd⟩:=rank
  obtain ⟨rfl,rfl⟩:=(I0).injective src.pad pad
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C src.packet pkt
  obtain ⟨rfl,rfl,rfl,rfl⟩:=selector_meta_unique C src.md md
  obtain ⟨F,ff,read⟩:=ZF.exists_constantFunction W I0 (source:=src.v) ac
  refine ⟨F,(tuple_rank_read C src.real.1 src.af src.pad src.packet src.arith src.md ct cr kr fr sp cn sc).mpr
    ⟨ff,.inl ⟨kc src.z src.zw,?_⟩⟩,fun i iw=>(read i α).mpr ⟨iw,rfl⟩⟩
  intro i iw β ib y yt v yv
  have eq:=((read i β).mp ib).2
  exact eq.symm ▸ rd y yt v yv

end

section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem scalar_anchor_large {c f α:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B)
    (ak:(hb_model_l Z q).mem α E.base.T.κ) (rank:LCProxyCodeRank C E.base.D c f α):
    ∃B,StrongStageLarge Z E.base c B∧∀j,(hb_model_l Z q).mem j B→
      ∀s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ j,
        LCProxyCodeRank C E.base.D s.c f α:=by
  obtain ⟨r,rr,cr⟩:=coherent_read_onto C E.base.ctx E.base.real ak
  obtain ⟨v,vr,sp⟩:=gh_split_pair W E.base.real fr rr
  have rd H c':Formula.satisfies (⟨fun i=>[v,H,c',E.Dhat].get i,fun _=>E.Dhat⟩:Env L 4) proxy_anchor_formula↔
      ∃β,LCCoherentRead C E.base.v E.base.B E.base.A H r β∧LCProxyCodeRank C E.base.D c' f β:=
    proxy_anchor_read C E.base.real E.pad E.base.pad E.base.packet fr rr sp
  obtain ⟨B,bl,read⟩:=gx_installed_query C E.base.T E.base.real E.base.prod E.base.inj ct vr E.base.finite proxy_anchor_formula
    (E.extraNormals proxy_anchor_formula proxy_anchor_closed (by simp [lcfd_extender_tests])) ((rd E.base.T.H c).mpr ⟨α,cr,rank⟩)
  refine ⟨B,bl,?_⟩
  intro j jb s
  obtain ⟨β,cr',rβ⟩:=(rd s.pre s.c).mp (read j jb s)
  have crFull:=((coherent_read_restrict C E.base.ctx (bl.1 j jb) s.aθ s.prev s.clock).mp cr').1
  obtain rfl:=coherent_read_unique C E.base.ctx E.base.real cr crFull
  exact rβ

theorem scalar_sign_large {c f α:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B)
    (rank:LCProxyCodeRank C E.base.D c f α):
    ∃B,StrongStageLarge Z E.base c B∧∀j,(hb_model_l Z q).mem j B→
      ∀s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ j,
        ∃β,LCProxyCodeRank C E.base.D s.c f β∧((hb_model_l Z q).mem α E.target↔(hb_model_l Z q).mem β E.target):=by
  by_cases hit:(hb_model_l Z q).mem α E.target
  · obtain ⟨tag,tf,tr⟩:=ZF.exists_constantFunction W I0 (source:=E.base.v) E.base.zw
    have tagR:=(E.base.real.2 tag).mpr tf
    obtain ⟨v,vr,sp⟩:=gh_split_pair W E.base.real fr tagR
    have zz:Rd_entry_d E.base.z E.base.z tag:=(tr ..).mpr ⟨E.base.zw,rfl⟩
    have rd H c':Formula.satisfies (⟨fun i=>[v,H,c',E.Dhat].get i,fun _=>E.Dhat⟩:Env L 4) proxy_sign_formula↔
        ∃β,LCProxyCodeRank C E.base.D c' f β∧((Rd_entry_d E.base.z E.base.z tag∧(hb_model_l Z q).mem β E.target)∨
          (Rd_entry_d E.base.z E.base.o tag∧¬(hb_model_l Z q).mem β E.target)):=
      proxy_sign_read C E.base.real E.pad E.base.pad E.base.packet E.base.arith fr tagR sp
    obtain ⟨B,bl,read⟩:=gx_installed_query C E.base.T E.base.real E.base.prod E.base.inj ct vr E.base.finite proxy_sign_formula
      (E.extraNormals proxy_sign_formula proxy_sign_closed (by simp [lcfd_extender_tests])) ((rd E.base.T.H c).mpr ⟨α,rank,.inl ⟨zz,hit⟩⟩)
    refine ⟨B,bl,?_⟩
    intro j jb s
    obtain ⟨β,rb,⟨_,bt⟩|⟨zo,_⟩⟩:=(rd s.pre s.c).mp (read j jb s)
    · exact ⟨β,rb,⟨fun _=>bt,fun _=>hit⟩⟩
    · exact (E.base.ne (tf.1.2 E.base.z E.base.z E.base.o zz zo)).elim
  · obtain ⟨tag,tf,tr⟩:=ZF.exists_constantFunction W I0 (source:=E.base.v) E.base.ow
    have tagR:=(E.base.real.2 tag).mpr tf
    obtain ⟨v,vr,sp⟩:=gh_split_pair W E.base.real fr tagR
    have zo:Rd_entry_d E.base.z E.base.o tag:=(tr ..).mpr ⟨E.base.zw,rfl⟩
    have rd H c':Formula.satisfies (⟨fun i=>[v,H,c',E.Dhat].get i,fun _=>E.Dhat⟩:Env L 4) proxy_sign_formula↔
        ∃β,LCProxyCodeRank C E.base.D c' f β∧((Rd_entry_d E.base.z E.base.z tag∧(hb_model_l Z q).mem β E.target)∨
          (Rd_entry_d E.base.z E.base.o tag∧¬(hb_model_l Z q).mem β E.target)):=
      proxy_sign_read C E.base.real E.pad E.base.pad E.base.packet E.base.arith fr tagR sp
    obtain ⟨B,bl,read⟩:=gx_installed_query C E.base.T E.base.real E.base.prod E.base.inj ct vr E.base.finite proxy_sign_formula
      (E.extraNormals proxy_sign_formula proxy_sign_closed (by simp [lcfd_extender_tests])) ((rd E.base.T.H c).mpr ⟨α,rank,.inr ⟨zo,hit⟩⟩)
    refine ⟨B,bl,?_⟩
    intro j jb s
    obtain ⟨β,rb,⟨zz,_⟩|⟨_,bt⟩⟩:=(rd s.pre s.c).mp (read j jb s)
    · exact (E.base.ne (tf.1.2 E.base.z E.base.z E.base.o zz zo)).elim
    · exact ⟨β,rb,⟨fun h=>(hit h).elim,fun h=>(bt h).elim⟩⟩
end
#print axioms scalar_tuple
#print axioms scalar_anchor_large
#print axioms scalar_sign_large
end UltimateL.RouteCol.LCFD
