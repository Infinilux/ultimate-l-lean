import UBEffectiveCodedCommon
import UBVopenkaWeightedName
import YesMetaZFC.Model.Forcing.Ground.CheckPool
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

include Z in
theorem eff_analytic_top {w R H F N Q V:M.Domain}
    (real:Baire_d J w R)(np:Npair_d J w N)
    (qr:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F N T)
    (order:∀T U,Rd_entry_d T U V↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z R F N T U):
    M.mem F Q∧∀T,M.mem T Q→Rd_entry_d T F V:=by
  have fq:M.mem F Q:=by
    apply (qr F).mpr
    refine ⟨⟨fun _ h=>h,fun _ _ _ h _=>h⟩,?_⟩
    intro c cr
    obtain ⟨t,tf,rp⟩:=rp_exists_l J Z np ((real.2 c).mp cr) ((real.2 c).mp cr)
    exact ⟨c,cr,⟨c,cr,t,(real.2 t).mpr tf,rp,fun _ h _=>h⟩,vp_rud_le_refl Z real.1⟩
  exact ⟨fq,fun T tq=>(order T F).mpr ⟨tq,fq,fun y yr ⟨x,xr,t,tr,rp,br⟩=>⟨x,xr,t,tr,rp,fun _ h _=>h⟩⟩⟩

set_predicate EffDigitVote / effDigitVote_m (w R F N T n v) in M using J :=
  ⟪n∈w∧v∈w∧∀y∈R,(∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t))→rd_entry0_sat_l(n,v,y)⟫

structure EffDigitName (w R F N Q b τ:M.Domain):Prop where
  name:Name_d M Q τ
  rows:∀s T,Entry_d M s T τ↔M.mem T Q∧∃n v k,KPair_d M k n v∧Check_d M b k s∧EffDigitVote Z w R F N T n v

include Z in
theorem eff_digit_name_exists {w R F N Q b:M.Domain}
    (bp:M.mem b Q):
    ∃τ,EffDigitName Z w R F N Q b τ:=by
  obtain ⟨L,prod⟩:=ZF.exists_cartesianProduct Z J w w
  obtainₛ V,uv:=⟪Q ∪ L⟫
  obtainₛ D,dr,rd:=⟪T,k∈V | T∈Q∧k∈L∧∃n∈w,∃v∈w,kpair0_sat_l(k,n,v)∧EffDigitVote(w,R,F,N,T,n,v)⟫ using J
  have typed p (pd:M.mem p D):∃T k,M.mem T Q∧M.mem k L∧KPair_d M p T k:=by
    obtain ⟨T,k,pair⟩:=dr.1 p pd
    obtain ⟨_,_,tq,kl,_⟩:=(rd T k).mp ⟨p,pair,pd⟩
    exact ⟨T,k,tq,kl,pair⟩
  obtain ⟨τ,name,rows⟩:=weighted_relation_name Z bp typed
  refine ⟨τ,name,fun s T=>(rows s T).trans ⟨?_,?_⟩⟩
  · rintro ⟨k,Tk,check⟩
    obtain ⟨_,_,tq,kl,n,nw,v,vw,kp,vote⟩:=(rd T k).mp Tk
    exact ⟨tq,n,v,k,kp,check,vote⟩
  · rintro ⟨tq,n,v,k,kp,check,vote⟩
    have kl:M.mem k L:=(prod k).mpr ⟨n,vote.1,v,vote.2.1,kp⟩
    exact ⟨k,(rd T k).mpr ⟨(uv T).mpr (.inl tq),(uv k).mpr (.inr kl),tq,kl,n,vote.1,v,vote.2.1,kp,vote⟩,check⟩

#print axioms eff_analytic_top
#print axioms eff_digit_name_exists
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
