import ColumnLCFDGXClockTail
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem gx_winner_monotone {w R Ar J Q H c len A B x y:M.Domain} (sub:M.MemberSubset A B)
    (win:LCGXWin (M:=M) w R Ar J Q H c len A x y):
    LCGXWin (M:=M) w R Ar J Q H c len B x y:=
  win.elim .inl (fun ⟨xq,yq,i,ia,out⟩=>.inr ⟨xq,yq,i,sub i ia,out⟩)

include C in
theorem gx_determined_large {w R Ar J Q H c len T z o A B V:M.Domain}
    (sub:M.MemberSubset A len)
    (comp:∀i,M.mem i B↔M.mem i len∧¬M.mem i A)
    (pay:LCGXPayoff Z w R Ar J Q H c len A V)
    (det:Det_d I w R T V):
    LCGXLarge C w R Ar J Q H c len T z o A∨LCGXLarge C w R Ar J Q H c len T z o B:=by
  rcases det with ⟨σ,win⟩|⟨σ,win⟩
  · exact .inl ⟨sub,z,σ,.inl ⟨fun _=>Iff.rfl,V,pay,win⟩⟩
  · refine .inr ⟨fun i ib=>((comp i).mp ib).1,o,σ,.inr ⟨fun _=>Iff.rfl,A,V,?_,pay,win⟩⟩
    intro i
    exact ⟨fun ia=>⟨sub i ia,fun ib=>((comp i).mp ib).2 ia⟩,fun ⟨il,nb⟩=>
      Classical.byContradiction (fun na=>nb ((comp i).mpr ⟨il,na⟩))⟩

include C in
theorem gx_reflection_large {φ:UnarySchema 3} {D θ R w Ar J c A r Tfin z o:M.Domain}
    (T:FixedReflection C φ D θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (ct:M.mem c θ)
    (space:Fseq_space_d I w w Tfin) (rr:M.mem r R)
    (rq:LCQuery (M:=M) T.Q T.H c r)
    (sub:M.MemberSubset A T.len)
    (witness:∀i,M.mem i T.len→∀e b U,LCAt (M:=M) T.H i e b U→M.mem r U→M.mem i A):
    LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o A:=by
  obtain ⟨F,ff,fr⟩:=ZF.exists_constantFunction Z I (source:=w) rr
  obtain ⟨v,vr,read⟩:=vp_real_sequence_code Z real prod inj ff
  obtain ⟨L,H,clock⟩:=gh_clock_exists Z real.1
  obtain ⟨σ,sf,fixed⟩:=fixed_even_strategy Z real space clock vr
  obtain ⟨V,pay⟩:=gx_payoff_exists Z w R Ar J T.Q T.H c T.len A
  have legal:LCGXTrack (M:=M) w R Ar J T.Q T.H c v:=by
    refine ⟨vr,fun i iw s sr rd=>?_⟩
    have eq: s=r:=((fr i s).mp ((read i s iw sr).mpr rd)).2
    exact eq.symm ▸ rq
  refine ⟨sub,z,σ,.inl ⟨fun _=>Iff.rfl,V,pay,sf,?_⟩⟩
  intro b br follow
  obtain ⟨y,yf,yread⟩:=re_exists_l I Z clock.turns.right.1 ((real.2 b).mp br)
  have yr:M.mem y R:=(real.2 y).mpr yf
  have spl:GhSplit Z w b v y:=⟨L,H,⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩,
    fixed b br follow,yread⟩
  apply (gx_payoff_read Z real pay br vr yr spl).mpr
  by_cases yl:LCGXTrack (M:=M) w R Ar J T.Q T.H c y
  · obtain ⟨i,out⟩:=gx_output_exists C T real prod inj ct legal yl
    obtain ⟨ii,e,b,U,at',vin,_⟩:=out.1
    obtain ⟨n,_,nw⟩:=real.1.1.1
    have ru:=vin.2 n nw r rr ((read n r nw rr).mp ((fr n r).mpr ⟨nw,rfl⟩))
    exact .inr ⟨legal,yl,i,witness i ii e b U at' ru,out⟩
  · have bad:∃i,M.mem i w∧¬LCGXColumnGood (M:=M) w R Ar J T.Q T.H c y i:=by
      apply Classical.byContradiction
      intro no
      exact yl ⟨yr,fun i iw=>Classical.byContradiction (fun h=>no ⟨i,iw,h⟩)⟩
    obtain ⟨i,iw,ib⟩:=bad
    obtain ⟨j,first,_⟩:=gx_first_bad_exists Z real.1 iw (.inr ib)
    exact .inl ⟨j,first,legal.2 j first.1⟩

#print axioms gx_determined_large
#print axioms gx_reflection_large
end UltimateL.RouteCol.LCFD
