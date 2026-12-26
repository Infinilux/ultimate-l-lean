import UBDerivedFiniteDense
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate VpIterFiber / vp_iter_fiber_m (X E V t A B) in M using Z.1 :=
  ⟪∀ q,q∈B↔q∈X∧∃ s,ChoiceNext(E,t,q,s)∧rd_entry0_sat_l(s,A,V)⟫
set_predicate VpIterLarge / vp_iter_large_m (X U E V t A) in M using Z.1 :=
  ⟪∃ B∈U,VpIterFiber(X,E,V,t,A,B)⟫
set_predicate VpIterBody / vp_iter_body_m (F P X U E G n t A) in M using Z.1 :=
  ⟪t∈F∧A∈P∧((∀ i,i∉n)∧t∈A∨∃ m V,(∀ i,i∈n↔i∈m ∨ i=m)∧
    rd_entry0_sat_l(m,V,G)∧VpIterLarge(X,U,E,V,t,A))⟫
set_predicate VpIterTable / vp_iter_table_m (F P X U E G n V) in M using Z.1 :=
  ⟪∀ p,p∈V↔∃ t A,kpair0_sat_l(p,t,A)∧VpIterBody(F,P,X,U,E,G,n,t,A)⟫

include Z in
theorem vp_iter_table_read {F P X U E G n V:M.Domain}
    (tab:VpIterTable (M:=M) F P X U E G n V):∀t A,Rd_entry_d t A V↔VpIterBody (M:=M) F P X U E G n t A := by
  intro t A
  constructor
  · rintro ⟨p,pair,pv⟩
    obtain ⟨t',A',pa,h⟩:=(tab p).mp pv
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair pa
    exact h
  · intro h
    obtain ⟨p,pair⟩:=J.total t A
    exact ⟨p,pair,(tab p).mpr ⟨t,A,pair,h⟩⟩


#print axioms vp_iter_table_read
end UltimateL.HODSeat.RelativeDegree.Vopenka
