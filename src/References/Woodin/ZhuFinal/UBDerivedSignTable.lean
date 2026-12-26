import UBDerivedIterSign
import AvgTreeProductRecode
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteCol.AvgTree UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 4500000

set_predicate VpSignRow / vp_sign_row_m (z o HT HS s T) in M using Z.1 :=
  ⟪∃tag t,kpair0_sat_l(s,tag,t)∧((tag=z∧rd_entry0_sat_l(t,T,HT))∨(tag=o∧rd_entry0_sat_l(t,T,HS)))⟫
include Z in
theorem vp_combined_sign_table {z o A F I D HT HS:M.Domain}(ne:z≠o)(pair:Pair_d M A z o)
    (prod:M.IsCartesianProduct J I A F)
    (tf:M.IsSetFunctionFromTo J HT F D)(sf:M.IsSetFunctionFromTo J HS F D):
    ∃H,M.IsSetFunctionFromTo J H I D∧∀s T,Rd_entry_d s T H↔M.mem s I∧VpSignRow (M:=M) z o HT HS s T:=by
  obtainₛ (point) H,hf,hr:=⟪s∈I ↦ T∈D | VpSignRow(z,o,HT,HS,s,T)⟫ using J
  case value =>
    intro s si
    obtain ⟨tag,ta,t,tf',pair'⟩:=(prod s).mp si
    rcases (pair tag).mp ta with eq|eq
    · subst tag
      obtain ⟨T,td,tT⟩:=tf.2.2 t tf'
      refine ⟨T,td,⟨z,t,pair',.inl ⟨fun _=>Iff.rfl,tT⟩⟩,?_⟩
      rintro T' ⟨tag,t',pair'',kind⟩
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair' pair''
      exact kind.elim (fun h=>tf.1.2 _ _ _ tT h.2) (fun h=>(ne (Z.1.eq_of_same_members z o h.1)).elim)
    · subst tag
      obtain ⟨T,td,tT⟩:=sf.2.2 t tf'
      refine ⟨T,td,⟨o,t,pair',.inr ⟨fun _=>Iff.rfl,tT⟩⟩,?_⟩
      rintro T' ⟨tag,t',pair'',kind⟩
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair' pair''
      exact kind.elim (fun h=>(ne (Z.1.eq_of_same_members o z h.1).symm).elim) (fun h=>sf.1.2 _ _ _ tT h.2)
  exact ⟨H,hf,hr⟩

set_predicate VpSignSlice / vp_sign_slice_m (z H t T) in M using Z.1 :=
  ⟪∃s,kpair0_sat_l(s,z,t)∧rd_entry0_sat_l(s,T,H)⟫
include Z in
theorem vp_sign_slice {tag A F I D H:M.Domain}(ta:M.mem tag A)
    (prod:M.IsCartesianProduct J I A F)(hf:M.IsSetFunctionFromTo J H I D):
    ∃G,M.IsSetFunctionFromTo J G F D∧∀t T,Rd_entry_d t T G↔M.mem t F∧VpSignSlice (M:=M) tag H t T:=by
  obtainₛ (point) G,gf,gr:=⟪t∈F ↦ T∈D | VpSignSlice(tag,H,t,T)⟫ using J
  case value =>
    intro t tf
    obtain ⟨s,pair⟩:=J.total tag t
    obtain ⟨T,td,st⟩:=hf.2.2 s ((prod s).mpr ⟨tag,ta,t,tf,pair⟩)
    refine ⟨T,td,⟨s,pair,st⟩,?_⟩
    rintro V ⟨s',pair',sv⟩
    obtain rfl:=kpair_unique_l M Z.1 pair pair'
    exact hf.1.2 _ _ _ st sv
  exact ⟨G,gf,gr⟩

#print axioms vp_combined_sign_table
#print axioms vp_sign_slice
end UltimateL.HODSeat.RelativeDegree.Vopenka
