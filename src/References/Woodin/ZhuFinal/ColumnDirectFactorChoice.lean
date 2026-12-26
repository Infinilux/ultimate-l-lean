import ColumnDirectFactorWF
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

/-- The factor parameter is an actual set, not a chosen generating
real. Pointwise OD supplies a genuine native choice of witnesses. -/
theorem vp_factor_section_choice {D F V X P a B:M.Domain}
    (ff:M.IsSetFunctionFromTo J F D B) (secs:RelSectionSet D F V X)
    (cover:∀d C,Rd_entry_d d C F→M.MemberSubset C V)
    (localOD:∀d C v,Rd_entry_d d C F→M.mem v C→∃p,KPair_d M p a d∧Ob_d p v)
    (exists':∀d C,Rd_entry_d d C F→∃v,M.mem v C∧Rd_entry_d d v P) :
    ∃g,M.mem g X∧∀d v,Rd_entry_d d v g→Rd_entry_d d v P := by
  obtainₛ W,wr:=⟪D ∪ V⟫
  obtainₛ P',_rel,read:=⟪d,v ∈ W | d∈D∧v∈V∧rd_entry0_sat_l(d,v,P)∧
    ∃C,rd_entry0_sat_l(d,C,F)∧v∈C⟫ using J
  obtain ⟨g,gf,gr⟩:=degree_od_uniformize Z (S:=a) (D:=D) (P:=P') (Y:=V) (fun d dd=>by
    obtain ⟨C,_,dC⟩:=ff.2.2 d dd
    obtain ⟨v,vC,dv⟩:=exists' d C dC
    have vv:=cover d C dC v vC
    refine ⟨v,vv,(read d v).mpr ⟨?_,?_,dd,vv,dv,C,dC,vC⟩,localOD d C v dC vC⟩
    · exact (wr d).mpr (.inl dd)
    · exact (wr v).mpr (.inr vv))
  refine ⟨g,(secs g).mpr ⟨fn0_of_function_l K gf,?_⟩,?_⟩
  · intro d C v dC dv
    obtain ⟨_,_,_,_,_,C',dC',vC'⟩:=(read d v).mp (gr d v dv)
    exact (ff.1.2 d C' C dC' dC) ▸ vC'
  · intro d v dv
    exact ((read d v).mp (gr d v dv)).2.2.2.2.1

#print axioms vp_factor_section_choice
end UltimateL.RouteCol

