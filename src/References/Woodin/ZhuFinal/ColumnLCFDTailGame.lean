import ColumnLCFDTailHitOperations
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- All boundary and strict-tail rows in their actual ordinal order.
    The past table is the union of earlier-stage tails, not a guessed
    ordering on the reals. Only these literal disjointness laws are
    needed by the tail computation. -/
structure TailData (R κ Bad Past Rows:M.Domain):Prop where
  ord : M.IsOrdinal κ
  bad : M.MemberSubset Bad κ
  pf : M.IsSetFunction I Past
  pd : M.IsDomainOf I κ Past
  qf : M.IsSetFunction I Rows
  qd : M.IsDomainOf I κ Rows
  qr : ∀i Q,Rd_entry_d i Q Rows→M.MemberSubset Q R
  nonempty : ∀i Q,Rd_entry_d i Q Rows→∃x,M.mem x Q
  apart : ∀i j,M.mem i j→M.mem j κ→∀P Q Q',Rd_entry_d i P Past→Rd_entry_d i Q Rows→Rd_entry_d j Q' Rows→
    ∀x,M.mem x Q'→¬M.mem x P∧¬M.mem x Q
  behind : ∀i j,M.mem i j→M.mem j Bad→∀P Q,Rd_entry_d j P Past→Rd_entry_d i Q Rows→M.MemberSubset Q P

set_predicate LCTailHas / lcTailHas_m (w R Past Rows Resp a b t u i p) in M using C,Z,I,Z.1 :=
  ⟪∃P Q,rd_entry0_sat_l(i,P,Past)∧rd_entry0_sat_l(i,Q,Rows)∧LCTailHit(w,R,P,Q,Resp,a,b,t,u,p)⟫
set_predicate LCTailSafe / lcTailSafe_m (w R Past Rows Bad Resp a b t u p) in M using C,Z,I,Z.1 :=
  ⟪∀i∈Bad,¬LCTailHas(w,R,Past,Rows,Resp,a,b,t,u,i,p)⟫
set_predicate LCTailImproves / lcTailImproves_m (w R κ Past Rows Bad Resp a b t u p q) in M using C,Z,I,Z.1 :=
  ⟪LCTailSafe(w,R,Past,Rows,Bad,Resp,a,b,t,u,p)→LCTailSafe(w,R,Past,Rows,Bad,Resp,a,b,t,u,q)∧
    ∀i∈κ,i∉Bad→(∀j∈i,j∉Bad→LCTailHas(w,R,Past,Rows,Resp,a,b,t,u,j,p))→LCTailHas(w,R,Past,Rows,Resp,a,b,t,u,i,q)⟫
set_predicate LCTailPayoff / lcTailPayoff_m (w R κ Past Rows Bad Resp a b t u V) in M using C,Z,I,Z.1 :=
  ⟪∀r,r∈V↔r∈R∧∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧¬LCTailImproves(w,R,κ,Past,Rows,Bad,Resp,a,b,t,u,x,y)⟫

include C in
theorem tail_payoff_exists (w R κ Past Rows Bad Resp a b t u:M.Domain):
    ∃V,LCTailPayoff C w R κ Past Rows Bad Resp a b t u V:=by
  obtainₛ V,vr:=⟪r∈R | ∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧¬LCTailImproves(w,R,κ,Past,Rows,Bad,Resp,a,b,t,u,x,y)⟫
  exact ⟨V,vr⟩

include C in
theorem tail_has_read {w R κ Bad Past Rows Resp a b t u i p P Q:M.Domain}
    (data:TailData C R κ Bad Past Rows) (ip:Rd_entry_d i P Past) (iq:Rd_entry_d i Q Rows):
    LCTailHas C w R Past Rows Resp a b t u i p↔LCTailHit C w R P Q Resp a b t u p:=by
  refine ⟨?_,fun h=>⟨P,Q,ip,iq,h⟩⟩
  rintro ⟨P',Q',ip',iq',h⟩
  obtain rfl:=data.pf.2 i P P' ip ip'
  obtain rfl:=data.qf.2 i Q Q' iq iq'
  exact h

include C in
theorem tail_game_responses {w R κ Past Rows Bad Resp a b t u V Tfin:M.Domain}
    (real:Baire_d I w R) (space:Fseq_space_d I w w Tfin)
    (pay:LCTailPayoff C w R κ Past Rows Bad Resp a b t u V)
    (det:Det_d I w R Tfin V):
    (∃f,Map (M:=M) w R f∧∀p,M.mem p R→∀q,M.mem q R→Rd_entry_d q p f→
      ¬LCTailImproves C w R κ Past Rows Bad Resp a b t u p q)∨
    (∃f,Map (M:=M) w R f∧∀p,M.mem p R→∀q,M.mem q R→Rd_entry_d p q f→
      LCTailImproves C w R κ Past Rows Bad Resp a b t u p q):=by
  obtain ⟨L,H,clock⟩:=gh_clock_exists Z real.1
  let t':=clock.turns
  rcases det with ⟨σ,sf,win⟩|⟨σ,sf,win⟩
  · obtain ⟨f,map,_,read⟩:=gh_first_response_one_delay Z real space clock sf
    refine .inl ⟨f,map,fun x _xr y _yr yx=>?_⟩
    obtain ⟨r,rr,ry,rx,follow⟩:=read y x yx
    obtain ⟨_,x',_,y',_,spl,law⟩:=(pay r).mp (win r rr follow)
    have sp:GhSplit Z w r x y:=⟨L,H,⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩,rx,ry⟩
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl sp
    exact law
  · have cover (j:M.Domain) (jw:M.mem j w) (turn:Gm_turn_d I true w j):∃i,Rd_entry_d i j L:=by
      obtain ⟨i,_,ij|ij⟩:=t'.cover j jw
      · exact ⟨i,ij⟩
      · exact (t'.odd i j ij turn).elim
    have start (x:M.Domain) (xr:M.mem x R):∃r,M.IsSetFunctionFromTo I r w w∧Re_d I L r x:=by
      obtain ⟨r,fr,rx,_⟩:=t'.join ((real.2 x).mp xr) ((real.2 x).mp xr)
      exact ⟨r,fr,rx⟩
    obtain ⟨f,map,read⟩:=winning_response_map Z false real space t'.left.1 t'.right.1 t'.lowL t'.even cover sf start
    refine .inr ⟨f,map,fun x xr y yr xy=>?_⟩
    obtain ⟨r,rr,rx,ry,follow⟩:=((read x y).mp xy).2.2
    exact Classical.byContradiction fun h=>win r rr follow ((pay r).mpr ⟨rr,x,xr,y,yr,
      ⟨L,H,⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩,rx,ry⟩,h⟩)

#print axioms tail_payoff_exists
#print axioms tail_has_read
#print axioms tail_game_responses
end UltimateL.RouteCol.LCFD
