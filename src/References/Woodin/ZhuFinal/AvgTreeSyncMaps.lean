import AvgTreeLexBranch

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

set_predicate AvgSyncL / avgSyncL_m (v p) in M :=
  ⟪∃a b c d,kpair0_sat_l(v,a,d)∧kpair0_sat_l(d,b,c)∧kpair0_sat_l(p,a,b)⟫
set_predicate AvgSyncR / avgSyncR_m (v p) in M :=
  ⟪∃a b c d,kpair0_sat_l(v,a,d)∧kpair0_sat_l(d,b,c)∧kpair0_sat_l(p,a,c)⟫

theorem avg_sync_mapL {w Ω P Y Q:M.Domain}
    (pp:M.IsCartesianProduct J P Ω Ω)(yp:M.IsCartesianProduct J Y w P)
    (qp:M.IsCartesianProduct J Q w Ω):
    ∃g,M.IsSetFunctionFromTo J g Y Q∧∀v p,Rd_entry_d v p g↔M.mem v Y∧AvgSyncL v p:=by
  obtainₛ (point) g,gf,gr:=⟪v∈Y ↦ p∈Q | AvgSyncL(v,p)⟫ using J
  case value=>
    intro v vy
    obtain ⟨a,aw,d,dp,av⟩:=(yp v).mp vy
    obtain ⟨b,bΩ,c,cΩ,bc⟩:=(pp d).mp dp
    obtain ⟨p,ab⟩:=J.total a b
    refine ⟨p,(qp p).mpr ⟨a,aw,b,bΩ,ab⟩,⟨a,b,c,d,av,bc,ab⟩,?_⟩
    rintro q ⟨a',b',c',d',av',bc',ab'⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M av av'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M bc bc'
    exact kpair_unique_l M Z.1 ab ab'
  exact ⟨g,gf,gr⟩

theorem avg_sync_mapR {w Ω P Y Q:M.Domain}
    (pp:M.IsCartesianProduct J P Ω Ω)(yp:M.IsCartesianProduct J Y w P)
    (qp:M.IsCartesianProduct J Q w Ω):
    ∃g,M.IsSetFunctionFromTo J g Y Q∧∀v p,Rd_entry_d v p g↔M.mem v Y∧AvgSyncR v p:=by
  obtainₛ (point) g,gf,gr:=⟪v∈Y ↦ p∈Q | AvgSyncR(v,p)⟫ using J
  case value=>
    intro v vy
    obtain ⟨a,aw,d,dp,av⟩:=(yp v).mp vy
    obtain ⟨b,bΩ,c,cΩ,bc⟩:=(pp d).mp dp
    obtain ⟨p,ac⟩:=J.total a c
    refine ⟨p,(qp p).mpr ⟨a,aw,c,cΩ,ac⟩,⟨a,b,c,d,av,bc,ac⟩,?_⟩
    rintro q ⟨a',b',c',d',av',bc',ac'⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M av av'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M bc bc'
    exact kpair_unique_l M Z.1 ac ac'
  exact ⟨g,gf,gr⟩

theorem avg_sync_maps_onto {w Ω P Y Q l r p q:M.Domain}
    (pp:M.IsCartesianProduct J P Ω Ω)(yp:M.IsCartesianProduct J Y w P)
    (qp:M.IsCartesianProduct J Q w Ω)
    (lr:∀v p,Rd_entry_d v p l↔M.mem v Y∧AvgSyncL v p)
    (rr:∀v p,Rd_entry_d v p r↔M.mem v Y∧AvgSyncR v p)
    (pq:M.mem p Q)(qq:M.mem q Q)
    (same:∃a b c,KPair_d M p a b∧KPair_d M q a c):
    ∃v,M.mem v Y∧Rd_entry_d v p l∧Rd_entry_d v q r:=by
  obtain ⟨a,b,c,ab,ac⟩:=same
  obtain ⟨a',aw,b',bΩ,ab'⟩:=(qp p).mp pq
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M ab ab'
  obtain ⟨a',_,c',cΩ,ac'⟩:=(qp q).mp qq
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M ac ac'
  obtain ⟨d,bc⟩:=J.total b c
  obtain ⟨v,av⟩:=J.total a d
  have vy:=(yp v).mpr ⟨a,aw,d,(pp d).mpr ⟨b,bΩ,c,cΩ,bc⟩,av⟩
  exact ⟨v,vy,(lr v p).mpr ⟨vy,a,b,c,d,av,bc,ab⟩,(rr v q).mpr ⟨vy,a,b,c,d,av,bc,ac⟩⟩

include Z in
theorem avg_sync_maps_inj {Y l r p q v u:M.Domain}
    (lr:∀v p,Rd_entry_d v p l↔M.mem v Y∧AvgSyncL v p)
    (rr:∀v p,Rd_entry_d v p r↔M.mem v Y∧AvgSyncR v p)
    (vl:Rd_entry_d v p l)(vr:Rd_entry_d v q r)
    (ul:Rd_entry_d u p l)(ur:Rd_entry_d u q r):v=u:=by
  obtain ⟨_,a,b,c,d,av,bc,ab⟩:=(lr v p).mp vl
  obtain ⟨_,a',b',c',d',au,bc',ab'⟩:=(lr u p).mp ul
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M ab ab'
  obtain ⟨_,a₁,b₁,c₁,d₁,av₁,bc₁,ac⟩:=(rr v q).mp vr
  obtain ⟨_,a₂,b₂,c₂,d₂,au₂,bc₂,ac'⟩:=(rr u q).mp ur
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M av av₁
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M au au₂
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M bc bc₁
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M bc' bc₂
  obtain ⟨_,rfl⟩:=kpair_injective_l M ac ac'
  obtain rfl:=kpair_unique_l M Z.1 bc bc'
  exact kpair_unique_l M Z.1 av au

#print axioms avg_sync_mapL
#print axioms avg_sync_mapR
#print axioms avg_sync_maps_onto
#print axioms avg_sync_maps_inj
end UltimateL.RouteCol.AvgTree
