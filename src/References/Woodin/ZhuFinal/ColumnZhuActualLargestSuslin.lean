import ColumnZhuAntichainPositiveExit
import ColumnZhuUniversalSuslin
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 2000000

include Z W in
/-- From the actual high branch of the original N obtain an actual
largest attained Suslin cardinal and a complete one-sided tree in
that SAME principal N. No uniform SCS-basis or derived-model
reflection is used. -/
theorem vp_actual_largest_suslin (e:FullMap N M) (inner:Im_d e.map)
    {w R θ z f g B A₀ T₀:N.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (sub0:N.MemberSubset A₀ R) (seed:Seed (M:=N) A₀ R T₀) (all:∀x,La_d T₀ x)
    (card:N.IsCardinal I θ) (wθ:N.mem w θ)
    (det:∀η,N.mem η θ→OrdinalPullbackDetAt W w η R)
    (ze:∀u,¬N.mem u z) (zw:N.mem z w) (idx:Kc_index_d I w f g)
    (upper:Baire_d J (e.map w) (e.map R)) (ad':AD_d J)
    (br:N.MemberSubset B R) (bad:¬GhTwoSuslin W w R B)
    {Λ Y F T:M.Domain} (oΛ:M.IsOrdinal Λ) (pair:M.IsCartesianProduct J Y (e.map w) Λ)
    (fs:Fseq_space_d J (e.map w) Y F) (tree:Tree_d F T)
    (read:∀x,M.mem x (e.map R)→(Tp_projection_d J (e.map w) (e.map w) Y F T x↔M.mem x (e.map B))):
    ∃δ A κ,N.mem δ θ∧N.IsLimitCardinal I δ∧N.mem w δ∧
      (∀η,N.IsOrdinal η→(∃u,N.mem u η)→(GhPresentedNorm W w R θ η↔N.mem η δ))∧
      N.MemberSubset A R∧¬GhTwoSuslin W w R A∧N.mem κ θ∧N.IsInfiniteCardinal I w κ∧
      GhOrdinaryProjection W w κ A∧
      (∀γ,N.mem γ κ→N.IsInfiniteCardinal I w γ→¬GhOrdinaryProjection W w γ A)∧
      ∀ C,N.MemberSubset C R→(∃γ,N.IsOrdinal γ∧GhOrdinaryProjection W w γ C)→
        Reduces (M:=N) w R C A∧GhOrdinaryProjection W w κ C:=by
  obtain ⟨δ,dt,lim,wd,spec,nonmax,φ,cl,G,Q,fam⟩:=
    pruned_actual_low_antichain Z W e inner real ad dc th card wθ det ze zw idx upper ad' br bad oΛ pair fs tree read
  have no:¬GhPresentedNorm W w R θ δ:=fun h=>KP.mem_irrefl_d k δ ((spec δ lim.1.1 ⟨w,wd⟩).mp h)
  obtain ⟨A,α,aθ,ar,pos,exit⟩:=vp_antichain_positive_exit W real ad dc th sub0 seed all dt lim wd ze det no nonmax φ cl fam
  obtain ⟨κ,kt,kc,p,min,cover⟩:=vp_largest_suslin_of_positive_exit W real ad th aθ ar pos exit
  exact ⟨δ,A,κ,dt,lim,wd,spec,ar,exit,kt,kc,p,min,cover⟩

#print axioms vp_actual_largest_suslin
end UltimateL.RouteCol
