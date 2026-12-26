import ColumnLCFDGXProxyDisjoint
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The two-set program interpreter used in the actual tail-computation
    game. The final instruction feeds its *own* code back as the guarded
    argument of the response. Least reachability supplies the actual
    recursive program semantics; no recursion-theorem axiom is needed. -/
set_predicate LCTailEmit / lcTailEmit_m (w R Q a p y) in M using C,Z,I,Z.1 :=
  ⟪y∈Q∧GhEmit(w,R,a,p,y)⟫
set_predicate LCTailGo / lcTailGo_m (w R P Q Resp a b t u p q) in M using C,Z,I,Z.1 :=
  ⟪(∃x∈R,GhTagPair(w,R,a,p,x,q))∨
    (∃c∈R,GhSplit(w,p,b,c)∧∃x∈R,GhRun(Resp,c,x,q))∨
    (∃x∈R,GhTagPair(w,R,t,p,x,q)∧x∉P∧x∉Q)∨
    (∃c∈R,GhSplit(w,p,u,c)∧∃x∈Q,∃r∈R,GhTagPair(w,R,t,r,x,p)∧GhRun(Resp,c,r,q))⟫
set_predicate LCTailEdge / lcTailEdge_m (w R P Q Resp a b t u D E) in M using C,Z,I,Z.1 :=
  ⟪(∀s∈D,∃p y,kpair0_sat_l(s,p,y))∧(∀s∈E,∃p y,kpair0_sat_l(s,p,y))∧
    (∀p y,rd_entry0_sat_l(p,y,D)↔p∈R∧y∈R∧LCTailEmit(w,R,Q,a,p,y))∧
    ∀p y,rd_entry0_sat_l(p,y,E)↔p∈R∧y∈R∧LCTailGo(w,R,P,Q,Resp,a,b,t,u,p,y)⟫
set_predicate LCTailChart / lcTailChart_m (w R P Q Resp a b t u U) in M using C,Z,I,Z.1 :=
  ⟪∃D E,LCTailEdge(w,R,P,Q,Resp,a,b,t,u,D,E)∧VpReachChart(R,D,E,U)⟫
set_predicate LCTailEval / lcTailEval_m (w R P Q Resp a b t u p y) in M using C,Z,I,Z.1 :=
  ⟪∃U,LCTailChart(w,R,P,Q,Resp,a,b,t,u,U)∧rd_entry0_sat_l(p,y,U)⟫
set_predicate LCTailHit / lcTailHit_m (w R P Q Resp a b t u p) in M using C,Z,I,Z.1 :=
  ⟪∃y∈Q,LCTailEval(w,R,P,Q,Resp,a,b,t,u,p,y)⟫

def TailRows (w R P Q Resp a b t u U:M.Domain):Prop :=
  ∀p y,M.mem p R→M.mem y R→(Rd_entry_d p y U↔LCTailEmit C w R Q a p y∨
    ∃q,M.mem q R∧LCTailGo C w R P Q Resp a b t u p q∧Rd_entry_d q y U)

theorem tail_chart_exists (w R P Q Resp a b t u:M.Domain):
    ∃U,LCTailChart C w R P Q Resp a b t u U∧TailRows C w R P Q Resp a b t u U:=by
  obtainₛ D,dr,d:=⟪p,y∈R | LCTailEmit(w,R,Q,a,p,y)⟫ using I
  obtainₛ E,er,e:=⟪p,q∈R | LCTailGo(w,R,P,Q,Resp,a,b,t,u,p,q)⟫ using I
  obtain ⟨U,ur,h⟩:=vp_reach_chart_exists Z R D E
  refine ⟨U,⟨D,E,⟨dr.1,er.1,d,e⟩,ur⟩,fun p y pr yr=>(h p y pr yr).trans (or_congr
    ⟨fun m=>((d p y).mp m).2.2,fun m=>(d p y).mpr ⟨pr,yr,m⟩⟩ ?_)⟩
  exact ⟨fun ⟨q,qr,g,r⟩=>⟨q,qr,((e p q).mp g).2.2,r⟩,
    fun ⟨q,qr,g,r⟩=>⟨q,qr,(e p q).mpr ⟨pr,qr,g⟩,r⟩⟩

include C in
theorem tail_chart_unique {w R P Q Resp a b t u U U':M.Domain}
    (l:LCTailChart C w R P Q Resp a b t u U) (r:LCTailChart C w R P Q Resp a b t u U'):U=U':=by
  obtain ⟨D,E,edges,rows⟩:=l
  obtain ⟨D',E',edges',rows'⟩:=r
  obtain rfl:=vp_graph_eq_of_read Z edges.1 edges'.1 (fun p y=>(edges.2.2.1 p y).trans (edges'.2.2.1 p y).symm)
  obtain rfl:=vp_graph_eq_of_read Z edges.2.1 edges'.2.1 (fun p y=>(edges.2.2.2 p y).trans (edges'.2.2.2 p y).symm)
  exact vp_graph_eq_of_read Z rows.1 rows'.1 (fun p y=>(rows.2 p y).trans (rows'.2 p y).symm)

include C in
theorem tail_eval_read {w R P Q Resp a b t u U p y:M.Domain}
    (chart:LCTailChart C w R P Q Resp a b t u U):
    LCTailEval C w R P Q Resp a b t u p y↔Rd_entry_d p y U:=by
  refine ⟨?_,fun h=>⟨U,chart,h⟩⟩
  rintro ⟨U',chart',hit⟩
  exact tail_chart_unique C chart' chart ▸ hit

#print axioms tail_chart_exists
#print axioms tail_chart_unique
#print axioms tail_eval_read
end UltimateL.RouteCol.LCFD
