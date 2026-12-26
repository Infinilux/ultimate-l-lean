import ActualCommonTheta
import UltimateL_WoodinGHSteelTrangParameterCarrier
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- The already-Suslin/co-Suslin branch needs no inverse model:
native Martin homogenization and denormalization give explicitly
both original tree alphabets STRICTLY below the original Θ. -/
theorem zhu_fixed_already_scs {w R θ x f g E:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)(th:Theta J R θ)
    (goal:GhFixedGoal (M:=M) x f g E R)(scs:GhTwoSuslin Z w R E):
    ∃B C α β,GhFixedGoal (M:=M) x f g B R∧M.MemberSubset B R∧GhTwoSuslin Z w R B∧Cm_d R B C∧
      M.mem α θ∧M.mem β θ∧GhOrdinaryProjection Z w α B∧GhOrdinaryProjection Z w β C:=by
  have p: GhPresented Z w R θ E:=(gh_martin_two_suslin Z real ad dc th scs).1
  obtain ⟨sub,C,_,_,neg,_,_,_,_⟩:=scs
  have raw {Y:M.Domain}(h:GhRawHom Z w θ Y):∃α,M.mem α θ∧GhOrdinaryProjection Z w α Y:=by
    obtain ⟨α,Q,_,H,T,_,_,small,_,pair,space,tree,_,_,_,read⟩:=h
    exact ⟨α,small,Q,H,T,pair,space,tree,read⟩
  obtain ⟨α,al,pa⟩:=raw (gh_denormalize Z real ad dc th p)
  obtain ⟨β,bl,pb⟩:=raw (gh_plain_complement Z real ad dc th p neg).2
  exact ⟨E,C,α,β,goal,sub,⟨sub,C,α,β,neg,th.1.mem al,pa,th.1.mem bl,pb⟩,neg,al,bl,pa,pb⟩

#print axioms zhu_fixed_already_scs
end UltimateL.RouteCol
