import ColumnZhuStableInnerQuery
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
theorem zhu_stable_poset_unique {w R H F NP idx o Q V τ Q' V' τ':M.Domain}
    (a:ZhuStablePosetRead Z w R H F NP idx o Q V τ)
    (b:ZhuStablePosetRead Z w R H F NP idx o Q' V' τ'):
    Q=Q'∧V=V'∧τ=τ':=by
  obtain ⟨qr,vr,orr,nt,rows⟩:=a
  obtain ⟨qr',vr',orr',nt',rows'⟩:=b
  obtain rfl:Q=Q':=Z.1.eq_of_same_members _ _ fun T=>(qr T).trans (qr' T).symm
  obtain rfl:V=V':=vr.eq_of_pairMember_iff Z.1 vr' fun T U=>(orr T U).trans (orr' T U).symm
  have eq:τ=τ':=(eff_name_relation Z nt).eq_of_pairMember_iff Z.1 (eff_name_relation Z nt') fun s T=>
    (rows s T).trans (rows' s T).symm
  exact ⟨rfl,rfl,eq⟩

include Z in
theorem zhu_stable_inner_pinned {a:Fin 18→M.Domain}{R deck u Q V τ p:M.Domain}
    (pack:Rt_tuple_d a deck)
    (law:ZhuStablePosetRead Z (a 0) R (a 1) (a 3) (a 4) (a 5) (a 6) Q V τ)
    (trace:Rt_tuple_d (zhuStableTraceSlots a R) p)(free:M.Domain):
    Formula.satisfies (⟨fun i=>[R,deck,u].get i,fun _=>free⟩:Env M 3) zhuStableInnerFormula↔
      Formula.satisfies (⟨fun i=>[Q,V,a 3,a 14,τ,p,R,a 15,a 16,a 17,u].get i,fun _=>Q⟩:Env M 11)
        (zhuStableQueryFormula zhuCertTraceFormula):=by
  rw [zhuStableInnerFormula_read Z]
  constructor
  · rintro ⟨v,vp,q,l,t,p',h,pk,yes⟩
    obtain rfl:=rt_tuple_inj_l vp pack
    obtain ⟨rfl,rfl,rfl⟩:=zhu_stable_poset_unique Z h law
    obtain rfl:=rt_tuple_unique_l Z.1 pk trace
    exact yes
  · intro yes
    exact ⟨a,pack,Q,V,τ,p,law,trace,yes⟩

#print axioms zhu_stable_poset_unique
#print axioms zhu_stable_inner_pinned
end UltimateL.RouteCol
