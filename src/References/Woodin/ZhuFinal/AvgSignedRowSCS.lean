import UBDerivedPureSignStabilization
import UltimateL_WoodinGHSuslinNarrow
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M X:Structure.{0}} (Z:M.Models ZF) (ZX:X.Models ZF) (e:FullMap M X)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

include ZX in
/-- Reconstruct the old signed projection subset literally from its
    projection/read law, and reduce both ordinal alphabets below old Theta. -/
theorem avg_signed_row_recover {w R θ Ω Q F T S:M.Domain}{AB:X.Domain}
    (real:Baire_d J w R)(th:Theta J R θ)(ord:M.IsOrdinal Ω)
    (pr:M.IsCartesianProduct J Q w Ω)(fs:Fseq_space_d J w Q F)
    (tt:Tree_d F T)(ts:Tree_d F S)
    (comp:∀x,M.mem x R→(Tp_projection_d J w w Q F S x↔¬Tp_projection_d J w w Q F T x))
    (sub:X.MemberSubset AB (e.map R))
    (read:∀x,M.mem x R→(Tp_projection_d J w w Q F T x↔X.mem (e.map x) AB)):
    ∃B C α β,e.map B=AB∧GhTwoSuslin Z w R B∧Cm_d R B C∧
      M.mem α θ∧M.mem β θ∧GhOrdinaryProjection Z w α B∧GhOrdinaryProjection Z w β C:=by
  obtainₛ B,br:=⟪x∈R | Tp_projection_d(w,w,Q,F,T,x)⟫ using J
  have bsub:M.MemberSubset B R:=fun x h=>((br x).mp h).1
  obtain ⟨C,cm⟩:=cm_exists_l K R B
  have pos:GhOrdinaryProjection Z w Ω B:=by
    refine ⟨Q,F,T,pr,fs,tt,?_⟩
    intro x xf
    have xr: M.mem x R := (real.2 x).mpr (fn0_function_l K xf)
    exact ⟨fun h=>(br x).mpr ⟨xr,h⟩,fun h=>((br x).mp h).2⟩
  have neg:GhOrdinaryProjection Z w Ω C:=by
    refine ⟨Q,F,S,pr,fs,ts,?_⟩
    intro x xf
    have xr: M.mem x R := (real.2 x).mpr (fn0_function_l K xf)
    exact (comp x xr).trans ⟨fun h=>(cm x).mpr ⟨xr,fun xb=>h ((br x).mp xb).2⟩,
      fun h p=>((cm x).mp h).2 ((br x).mpr ⟨xr,p⟩)⟩
  have be:e.map B=AB:=by
    apply ZX.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain ⟨x,xb,eq⟩:=(e.full B y).mp hy
      exact eq ▸ (read x (bsub x xb)).mp ((br x).mp xb).2
    · intro hy
      obtain ⟨x,xr,eq⟩:=(e.full R y).mp (sub y hy)
      exact eq ▸ e.mem.mpr ((br x).mpr ⟨xr,(read x xr).mpr (eq.symm ▸ hy)⟩)
  obtain ⟨a,aθ,pa⟩:=gh_small_suslin_projection Z real th ord pos
  obtain ⟨b,bθ,pb⟩:=gh_small_suslin_projection Z real th ord neg
  exact ⟨B,C,a,b,be,⟨bsub,C,Ω,Ω,cm,ord,pos,ord,neg⟩,cm,aθ,bθ,pa,pb⟩

#print axioms avg_signed_row_recover
end UltimateL.RouteCol.AvgTree
