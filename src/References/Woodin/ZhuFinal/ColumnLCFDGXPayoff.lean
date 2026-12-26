import ColumnLCFDGXClock
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCGXColumnGood / lcGXColumnGood_m (w R Ar J Q H c x i) in M :=
  ⟪∀r∈R,VpSequenceRead(w,Ar,J,x,i,r)→LCQuery(Q,H,c,r)⟫
set_predicate LCGXBad / lcGXBad_m (w R Ar J Q H c x y i) in M :=
  ⟪¬LCGXColumnGood(w,R,Ar,J,Q,H,c,x,i)∨¬LCGXColumnGood(w,R,Ar,J,Q,H,c,y,i)⟫
set_predicate LCGXFirstBad / lcGXFirstBad_m (w R Ar J Q H c x y i) in M :=
  ⟪i∈w∧LCGXBad(w,R,Ar,J,Q,H,c,x,y,i)∧∀j∈i,¬LCGXBad(w,R,Ar,J,Q,H,c,x,y,j)⟫
set_predicate LCGXWin / lcGXWin_m (w R Ar J Q H c len A x y) in M :=
  ⟪(∃i,LCGXFirstBad(w,R,Ar,J,Q,H,c,x,y,i)∧LCGXColumnGood(w,R,Ar,J,Q,H,c,x,i))∨
    (LCGXTrack(w,R,Ar,J,Q,H,c,x)∧LCGXTrack(w,R,Ar,J,Q,H,c,y)∧
      ∃i∈A,LCGXOutput(w,R,Ar,J,H,len,x,y,i))⟫
set_predicate LCGXPayoff / lcGXPayoff_m (w R Ar J Q H c len A V) in M using Z,I,Z.1 :=
  ⟪∀r,r∈V↔r∈R∧∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧LCGXWin(w,R,Ar,J,Q,H,c,len,A,x,y)⟫

theorem gx_payoff_exists (w R Ar J Q H c len A:M.Domain):
    ∃V,LCGXPayoff Z w R Ar J Q H c len A V:=by
  obtainₛ V,vr:=⟪r∈R | ∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧LCGXWin(w,R,Ar,J,Q,H,c,len,A,x,y)⟫
  exact ⟨V,vr⟩

include Z in
theorem gx_payoff_read {w R Ar J Q H c len A V r x y:M.Domain}
    (real:Baire_d I w R) (pay:LCGXPayoff Z w R Ar J Q H c len A V)
    (rr:M.mem r R) (xr:M.mem x R) (yr:M.mem y R)
    (split:GhSplit Z w r x y):
    M.mem r V↔LCGXWin (M:=M) w R Ar J Q H c len A x y:=by
  refine (pay r).trans ⟨?_,fun h=>⟨rr,x,xr,y,yr,split,h⟩⟩
  rintro ⟨_,x',_,y',_,xy,h⟩
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split xy
  exact h

include Z in
theorem gx_first_bad_exists {w R Ar J Q H c x y j:M.Domain}
    (hw:M.IsOmega w) (jw:M.mem j w)
    (bad:LCGXBad (M:=M) w R Ar J Q H c x y j):
    ∃i,LCGXFirstBad (M:=M) w R Ar J Q H c x y i∧(i=j∨M.mem i j):=by
  obtainₛ B,br:=⟪i∈w | LCGXBad(w,R,Ar,J,Q,H,c,x,y,i)⟫
  obtain ⟨i,ib,min⟩:=(hw.isOrdinal K).wellOrder.least B (fun i ib=>((br i).mp ib).1)
    ⟨j,(br j).mpr ⟨jw,bad⟩⟩
  have iw:=((br i).mp ib).1
  refine ⟨i,⟨iw,((br i).mp ib).2,?_⟩,?_⟩
  · intro k ki kb
    have kw:=(hw.isOrdinal K).transitive i iw k ki
    rcases min k ((br k).mpr ⟨kw,kb⟩) with eq|ik
    · exact KP.mem_irrefl_d K i ((Z.1.eq_of_same_members _ _ eq) ▸ ki)
    · exact KP.mem_irrefl_d K i (((hw.isOrdinal K).mem iw).transitive k ki i ik)
  · exact (min j ((br j).mpr ⟨jw,bad⟩)).imp (Z.1.eq_of_same_members _ _) id

include Z in
theorem gx_first_bad_unique {w R Ar J Q H c x y i j:M.Domain}
    (hw:M.IsOmega w)
    (a:LCGXFirstBad (M:=M) w R Ar J Q H c x y i)
    (b:LCGXFirstBad (M:=M) w R Ar J Q H c x y j):i=j:=by
  rcases (hw.isOrdinal K).wellOrder.linear.compare i a.1 j b.1 with eq|ij|ji
  · exact Z.1.eq_of_same_members _ _ eq
  · exact (b.2.2 i ij a.2.1).elim
  · exact (a.2.2 j ji b.2.1).elim

include Z in
theorem gx_i_output_legal {w R Ar J Q H c len A x y j:M.Domain}
    (hw:M.IsOmega w) (jw:M.mem j w)
    (win:LCGXWin (M:=M) w R Ar J Q H c len A x y)
    (earlier:∀i,M.mem i j→LCGXColumnGood (M:=M) w R Ar J Q H c y i):
    LCGXColumnGood (M:=M) w R Ar J Q H c x j:=by
  apply Classical.byContradiction
  intro bad
  rcases win with ⟨k,first,good⟩|⟨all,_,_⟩
  · obtain ⟨i,first',le⟩:=gx_first_bad_exists Z hw jw (.inl bad)
    obtain rfl:=gx_first_bad_unique Z hw first' first
    rcases le with rfl|ij
    · exact bad good
    · exact first.2.1.elim (fun h=>h good) (fun h=>h (earlier _ ij))
  · exact bad (all.2 j jw)

include Z in
theorem gx_ii_output_legal {w R Ar J Q H c len A x y j:M.Domain}
    (hw:M.IsOmega w) (jw:M.mem j w)
    (win:¬LCGXWin (M:=M) w R Ar J Q H c len A x y)
    (earlier:∀i,i=j∨M.mem i j→LCGXColumnGood (M:=M) w R Ar J Q H c x i):
    LCGXColumnGood (M:=M) w R Ar J Q H c y j:=by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,first,le⟩:=gx_first_bad_exists Z hw jw (.inr bad)
  exact win (.inl ⟨i,first,earlier _ le⟩)

theorem gx_win_on_legal {w R Ar J Q H c len A x y:M.Domain}
    (xq:LCGXTrack (M:=M) w R Ar J Q H c x)
    (yq:LCGXTrack (M:=M) w R Ar J Q H c y):
    LCGXWin (M:=M) w R Ar J Q H c len A x y↔
      ∃i,M.mem i A∧LCGXOutput (M:=M) w R Ar J H len x y i:=by
  refine ⟨?_,fun h=>.inr ⟨xq,yq,h⟩⟩
  rintro (⟨i,first,_⟩|⟨_,_,h⟩)
  · exact (first.2.1.elim (fun h=>h (xq.2 i first.1)) (fun h=>h (yq.2 i first.1))).elim
  · exact h

#print axioms gx_payoff_exists
#print axioms gx_i_output_legal
#print axioms gx_ii_output_legal
#print axioms gx_win_on_legal
end UltimateL.RouteCol.LCFD
