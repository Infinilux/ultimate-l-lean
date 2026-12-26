import UBDerivedLevyStageRead
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include CW in
theorem vp_levy_sub_condition {ω lam δ X P R Y C S q:W.Domain}
    (sub:W.MemberSubset δ lam)
    (full:Levy Z ω lam X P R) (stage:Levy Z ω δ Y C S)
    (qC:W.mem q C) : W.mem q P := by
  obtain ⟨fn,vals⟩ := (stage.conditions q).mp qC
  refine (full.conditions q).mpr ⟨⟨⟨fn.1.1,fun u y uy=>?_⟩,fn.2⟩,fun u y uy=>?_⟩
  · obtain ⟨ξ,ξδ,n,nw,pair,yξ⟩ := vals u y uy
    exact ⟨(full.positions u).mpr ⟨ξ,sub ξ ξδ,n,nw,pair⟩,sub y (fn.1.2 u y uy).2⟩
  · obtain ⟨ξ,ξδ,n,nw,pair,yξ⟩ := vals u y uy
    exact ⟨ξ,sub ξ ξδ,n,nw,pair,yξ⟩

include CW in
theorem vp_levy_stage_condition {ω lam δ X P R Y C S q:W.Domain}
    (od:W.IsOrdinal δ) (full:Levy Z ω lam X P R) (stage:Levy Z ω δ Y C S)
    (qP:W.mem q P) (labels:∀ a ξ,W.mem a q→VpNativeLabel a ξ→W.mem ξ δ) :
    W.mem q C := by
  obtain ⟨fn,vals⟩ := (full.conditions q).mp qP
  have local_read u y (uy:Entry_d W u y q) : ∃ ξ,W.mem ξ δ∧∃ n,W.mem n ω∧KPair_d W u ξ n∧W.mem y ξ := by
    obtain ⟨ξ,ξl,n,nw,pair,yξ⟩ := vals u y uy
    obtain ⟨a,pa,aq⟩ := uy
    exact ⟨ξ,labels a ξ aq ⟨u,n,y,pa,pair⟩,n,nw,pair,yξ⟩
  exact (stage.conditions q).mpr ⟨⟨⟨fn.1.1,fun u y uy=>by
    obtain ⟨ξ,ξδ,n,nw,pair,yξ⟩ := local_read u y uy
    exact ⟨(stage.positions u).mpr ⟨ξ,ξδ,n,nw,pair⟩,od.transitive ξ ξδ y yξ⟩⟩,fn.2⟩,local_read⟩

include CW in
theorem vp_standard_stage_image {ω A P R lam T U Q S B L X P' R' G F E H n δ p q Y C V:W.Domain}
    (hw:W.IsOmega ω) (prod:Fp_product_d Z ω A P R)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X P' R' G F E H)
    (idx:∀ ξ i,VpLevyIndex T i ξ→(W.mem ξ δ↔W.mem i n))
    (od:W.IsOrdinal δ) (native:Levy Z ω δ Y C V)
    (pd:W.IsDomainOf J n p) (pq:Entry_d W p q H) :
    W.mem q C := by
  refine vp_levy_stage_condition CW od comp.native native (comp.fullMap.domain p q pq).2.1 (fun a ξ aq h=>?_)
  obtain ⟨u,j,y,pa,pu⟩ := h
  obtain ⟨i,c,d,D,B',L',b,F',R'',Γ,ζ,s,k,v,z,ic,dec,ζD,cd,sd,sy,pv,az⟩ :=
    (vp_standard_edge_read CW hw prod comp pq a).mp aq
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W pa az
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W pu pv
  exact (idx ξ i ⟨D,B',L',b,F',R'',Γ,dec,ζD⟩).mpr ((pd i).mpr ⟨c,ic⟩)

include CW in
theorem vp_standard_stage_restrict {ω A P R lam T U Q S B L X P' R' G F E H n δ p r q s:W.Domain}
    (hw:W.IsOmega ω) (prod:Fp_product_d Z ω A P R)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X P' R' G F E H)
    (idx:∀ ξ i,VpLevyIndex T i ξ→(W.mem ξ δ↔W.mem i n))
    (cut:W.IsRestrictionOf J r p n)
    (pq:Entry_d W p q H) (rs:Entry_d W r s H) :
    W.MemberSubset s q∧∀ a ξ,W.mem a q→VpNativeLabel a ξ→W.mem ξ δ→W.mem a s := by
  have read := vp_standard_edge_read CW hw prod comp pq
  have read' := vp_standard_edge_read CW hw prod comp rs
  refine ⟨fun a hs=>?_,fun a ξ aq h ξδ=>?_⟩
  · obtain ⟨i,c,d,D,B',L',b,F',R'',Γ,ζ,t,k,v,z,ic,dec,ζD,cd,td,ty,pv,az⟩ := (read' a).mp hs
    exact (read a).mpr ⟨i,c,d,D,B',L',b,F',R'',Γ,ζ,t,k,v,z,((cut.2 i c).mp ic).2,dec,ζD,cd,td,ty,pv,az⟩
  · obtain ⟨u,j,y,pa,pu⟩ := h
    obtain ⟨i,c,d,D,B',L',b,F',R'',Γ,ζ,t,k,v,z,ic,dec,ζD,cd,td,ty,pv,az⟩ := (read a).mp aq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W pa az
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W pu pv
    have iN := (idx ξ i ⟨D,B',L',b,F',R'',Γ,dec,ζD⟩).mp ξδ
    exact (read' a).mpr ⟨i,c,d,D,B',L',b,F',R'',Γ,ξ,t,j,u,y,((cut.2 i c).mpr ⟨iN,ic⟩),dec,ζD,cd,td,ty,pu,pa⟩

#print axioms vp_standard_stage_image
#print axioms vp_standard_stage_restrict
end UltimateL.HODSeat.RelativeDegree.Vopenka
