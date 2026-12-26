import UBEffectiveQDenseImage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem eff_Q_hit_cone {w R H F NP Q V c:M.Domain}{G:M.Domain→Prop}
    (tests:EffQDenseTests Z w R H F NP Q V)
    (gen:Generic_d M Q V Q G)(cr:M.mem c R):
    ∃T,G T∧∀y,M.mem y R→EffAnalyticAt Z R F NP T y→VpRudLe w H c y:=by
  obtainₛ D,dr:=⟪T∈Q | ∀y∈R,(∃x∈R,∃t∈R,Rp_d(NP,y,x,t)∧branch_sat_l(F,T,t))→VpRudLe(w,H,c,y)⟫ using J
  obtain ⟨p,pg⟩:=gen.inhabited
  have dense:Dense_d M Q V Q (fun q=>M.mem q D) p:=by
    intro U hU
    obtain ⟨T,tq,tu,good⟩:=tests.1 c cr U hU.1
    exact ⟨T,⟨tq,fun h=>KP.mem_irrefl_d K Q (h ▸ tq),tu⟩,(dr T).mpr ⟨tq,good⟩⟩
  obtain ⟨T,tg,td⟩:=gen.meets p pg D dense
  exact ⟨T,tg,((dr T).mp td).2⟩

include Z in
theorem eff_Q_hit_digit {w R H F NP Q V i:M.Domain}{G:M.Domain→Prop}
    (tests:EffQDenseTests Z w R H F NP Q V)
    (gen:Generic_d M Q V Q G)(iw:M.mem i w):
    ∃T v,G T∧EffDigitVote Z w R F NP T i v:=by
  obtainₛ D,dr:=⟪T∈Q | ∃v∈w,∀y∈R,(∃x∈R,∃t∈R,Rp_d(NP,y,x,t)∧branch_sat_l(F,T,t))→rd_entry0_sat_l(i,v,y)⟫ using J
  obtain ⟨p,pg⟩:=gen.inhabited
  have dense:Dense_d M Q V Q (fun q=>M.mem q D) p:=by
    intro U hU
    obtain ⟨T,tq,tu,v,vw,good⟩:=tests.2.2 i iw U hU.1
    exact ⟨T,⟨tq,fun h=>KP.mem_irrefl_d K Q (h ▸ tq),tu⟩,(dr T).mpr ⟨tq,v,vw,good⟩⟩
  obtain ⟨T,tg,td⟩:=gen.meets p pg D dense
  obtain ⟨_,v,vw,good⟩:=(dr T).mp td
  exact ⟨T,v,tg,iw,vw,good⟩

include Z in
theorem eff_Q_hit_next {w R H F NP Q V T s U:M.Domain}{G:M.Domain→Prop}
    (tests:EffQDenseTests Z w R H F NP Q V)
    (order:∀a b,Rd_entry_d a b V↔M.mem a Q∧M.mem b Q∧EffAnalyticIncl Z R F NP a b)
    (gen:Generic_d M Q V Q G)(tq:M.mem T Q)(sf:M.mem s F)
    (ug:G U)(good:EffQPrefixGood Z R F NP T s U):
    ∃B t,G B∧M.mem t F∧Step_d J w s t∧EffQPrefixGood Z R F NP T t B:=by
  obtainₛ D,dr:=⟪B∈Q | ∃t∈F,Step_d(w,s,t)∧
      ∀y∈R,(∃x∈R,∃u∈R,Rp_d(NP,y,x,u)∧branch_sat_l(F,B,u))→
          ∃x∈R,∃u∈R,Rp_d(NP,y,x,u)∧branch_sat_l(F,T,u)∧t⊆u⟫ using J
  have dense:Dense_d M Q V Q (fun q=>M.mem q D) U:=by
    intro A hA
    have agood:EffQPrefixGood Z R F NP T s A:=fun y yr hit=>good y yr (((order A U).mp hA.2.2).2.2 y yr hit)
    obtain ⟨B,bq,ba,t,tf,step,yes⟩:=tests.2.1 T tq s sf A hA.1 agood
    exact ⟨B,⟨bq,fun h=>KP.mem_irrefl_d K Q (h ▸ bq),ba⟩,(dr B).mpr ⟨bq,t,tf,step,yes⟩⟩
  obtain ⟨B,bg,bd⟩:=gen.meets U ug D dense
  obtain ⟨_,t,tf,step,yes⟩:=(dr B).mp bd
  exact ⟨B,t,bg,tf,step,yes⟩

#print axioms eff_Q_hit_cone
#print axioms eff_Q_hit_digit
#print axioms eff_Q_hit_next
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
