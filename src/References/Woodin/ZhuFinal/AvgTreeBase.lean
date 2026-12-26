import UBRelativeBoundedRankTable
import UltimateL_WoodinHCChartLeastStep
import YesMetaZFC.SetTheory.CountableChoice
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

-- A section list names exactly the ranks on the average-node's
-- second track. The local node keeps the literal first track.
set_predicate AvgRankAt / avgRankAt_m (p H k) in M using Z.1 :=
  ⟪∀ i m,rd_entry0_sat_l(i,m,p)→∃ f a r,
    rd_entry0_sat_l(i,f,H)∧kpair0_sat_l(m,a,r)∧rd_entry0_sat_l(f,r,k)⟫

set_predicate AvgLocalAt / avgLocalAt_m (p H d q) in M using Z.1 :=
  ⟪∀ i m,rd_entry0_sat_l(i,m,p)→∃ f a r v b,
    rd_entry0_sat_l(i,f,H)∧kpair0_sat_l(m,a,r)∧
    rd_entry0_sat_l(d,v,f)∧kpair0_sat_l(b,a,v)∧rd_entry0_sat_l(i,b,q)⟫

set_predicate AvgGoodAt / avgGoodAt_m (n Y F Kt p H d) in M using J,Z.1 :=
  ⟪∃ T,rd_entry0_sat_l(d,T,Kt)∧∃ q∈F,q∈T∧fn0_sat_l(n,Y,q)∧AvgLocalAt(p,H,d,q)⟫

set_predicate AvgNode / avgNode_m (w B Y F X U Kt k p) in M using J,Z.1 :=
  ⟪∃ n∈w, fn0_sat_l(n,B,p)∧∃ H,fn0_sat_l(n,X,H)∧AvgRankAt(p,H,k)∧
      ∃ A∈U,∀ d∈A,AvgGoodAt(n,Y,F,Kt,p,H,d)⟫

include Z in
theorem avg_node_exists {w B Y F X U Kt k FB:M.Domain}:
    ∃ T,∀p,M.mem p T↔M.mem p FB∧AvgNode w B Y F X U Kt k p:=by
  obtainₛ T,tr:=⟪p∈FB | AvgNode(w,B,Y,F,X,U,Kt,k,p)⟫
  exact ⟨T,tr⟩

theorem avg_rank_restrict {m p p' H H' k:M.Domain}
    
    (pr:M.IsRestrictionOf J p' p m)(hr:M.IsRestrictionOf J H' H m)
    (rank:AvgRankAt p H k):
    AvgRankAt p' H' k:=by
  intro i v iv
  obtain ⟨im,ipv⟩ := (pr.2 i v).mp iv
  obtain ⟨f,a,r,ih,vr,fr⟩:=rank i v ipv
  exact ⟨f,a,r,(hr.2 i f).mpr ⟨im,ih⟩,vr,fr⟩

theorem avg_local_restrict {m p p' H H' q q' d:M.Domain}
    
    
    (pr:M.IsRestrictionOf J p' p m)(hr:M.IsRestrictionOf J H' H m)
    (qr:M.IsRestrictionOf J q' q m)(law:AvgLocalAt p H d q):
    AvgLocalAt p' H' d q':=by
  intro i v iv
  obtain ⟨im,ipv⟩ := (pr.2 i v).mp iv
  obtain ⟨f,a,r,u,b,ih,vr,du,bu,ib⟩:=law i v ipv
  exact ⟨f,a,r,u,b,(hr.2 i f).mpr ⟨im,ih⟩,vr,du,bu,(qr.2 i b).mpr ⟨im,ib⟩⟩

end UltimateL.RouteCol.AvgTree
