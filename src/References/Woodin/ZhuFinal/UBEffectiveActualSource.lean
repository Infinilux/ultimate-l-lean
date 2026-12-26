import UBEffectiveGenericCoverage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

structure EffCommonAnalyticSource (w R z H h F idx L A N D b C U P O Q V k:M.Domain):Prop where
  real:Baire_d J w R
  ze:∀a,¬M.mem a z
  zw:M.mem z w
  base:EffGameBase Z w H F idx L A
  nh:M.mem N H
  np:Npair_d J w N
  hc:M.CardinalLessOrEqual J H w
  hf:M.IsSetFunctionFromTo J h w H
  ho:M.IsSetSurjectiveOnto J h w H
  low:∀u S,M.mem u R→Seed (M:=M) z u S→
    La_d S H∧La_d S h∧La_d S F∧La_d S idx∧La_d S L∧La_d S A∧La_d S N
  B:ZhuDegreeData Z R D b C
  ul:Maximal_d (ℳ:=M) D U
  cc:Cc_d w D U
  cone:ZhuConeMeasure (M:=M) D C U
  br:∀x d,Rd_entry_d x d b↔M.mem x R∧VpRudDegree w R H x d
  cr:∀d f,Rd_entry_d d f C↔M.mem d D∧M.mem f D∧M.MemberSubset d f
  pos:∀p,ZhuPositive (M:=M) b D C p↔EffPositive w R H p
  pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p
  order:∀p q,Rd_entry_d p q O↔M.mem p P∧M.mem q P∧M.MemberSubset p q
  qr:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F N T
  qorder:∀T T',Rd_entry_d T T' V↔M.mem T Q∧M.mem T' Q∧EffAnalyticIncl Z R F N T T'
  rel:M.IsSetRelation J V
  qcond:Cond_order_d M Q V Q
  qnonempty:∃T,M.mem T Q
  kf:M.IsSetFunctionFromTo J k Q P
  body:∀T p,Rd_entry_d T p k→EffAnalyticBody Z R F N T p
  refl:∀T T' p q,Rd_entry_d T p k→Rd_entry_d T' q k→(Rd_entry_d T T' V↔M.MemberSubset p q)
  dense:∀p,M.mem p P→∃T q,M.mem T Q∧Rd_entry_d T q k∧M.MemberSubset q p

include Z in
theorem eff_actual_common_source {w R z:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)
    (ze:∀a,¬M.mem a z)(zw:M.mem z w):
    ∃H h F idx L A N D b C U P O Q V k,EffCommonAnalyticSource Z w R z H h F idx L A N D b C U P O Q V k:=by
  obtain ⟨H,h,F,idx,L,A,N,base,nh,np,hc,hf,ho,low⟩:=eff_fixed_frame_low Z real ze zw
  obtain ⟨D,b,C,U,space,B,ul,cc,cone,br,cr,pos0⟩:=eff_zhu_degrees Z real ad dc base nh np
  have pos p:ZhuPositive (M:=M) b D C p↔EffPositive w R H p:=(pos0 p).trans
    ⟨fun a c cr=>by obtain ⟨y,yp,yr,cy⟩:=a c cr; exact ⟨y,yr,yp,cy⟩,
      fun a c cr=>by obtain ⟨y,yr,yp,cy⟩:=a c cr; exact ⟨y,yp,yr,cy⟩⟩
  obtainₛ P,pr:=⟪p∈𝒫(R) | ZhuPositive(b,D,C,p)⟫ using J
  obtainₛ O,_rel,orr:=⟪p,q∈P | p⊆q⟫ using J
  obtain ⟨Q,V,k,qr,vrr,kf,body,refl,rel,dense⟩:=eff_analytic_poset Z real ad base np pos pr
  have qc:Cond_order_d M Q V Q:=by
    refine ⟨fun p pp=>(vrr p p).mpr ⟨pp,pp,fun _ _ h=>h⟩,?_,?_⟩
    · intro p q r pp qq rr pq qr'
      exact (vrr p r).mpr ⟨pp,rr,fun y yr yp=>((vrr q r).mp qr').2.2 y yr (((vrr p q).mp pq).2.2 y yr yp)⟩
    · intro p pp pq
      exact (KP.mem_irrefl_d K Q ((vrr p Q).mp pq).2.1).elim
  have rp:M.mem R P:=(pr R).mpr ⟨fun _ h=>h,(pos R).mpr (fun c cr=>⟨c,cr,cr,vp_rud_le_refl Z real.1⟩)⟩
  obtain ⟨T,q,tq,_,_⟩:=dense R rp
  exact ⟨H,h,F,idx,L,A,N,D,b,C,U,P,O,Q,V,k,real,ze,zw,base,nh,np,hc,hf,ho,low,B,ul,cc,cone,
    br,cr,pos,pr,orr,qr,vrr,rel,qc,⟨T,tq⟩,kf,body,refl,dense⟩

#print axioms eff_actual_common_source
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
