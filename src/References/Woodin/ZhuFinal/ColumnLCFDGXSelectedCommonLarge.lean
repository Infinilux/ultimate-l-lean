import ColumnLCFDGXSelectedMessages
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- A single legal common challenge to the counterstrategy and all
    overlapping proxy-program strategy rows. Unlike the coherent-clock
    coding lemma, nothing requires the local program to be contained in
    the global one. Only the *overlapping row* is a top certified witness. -/
theorem gx_selected_common_large {w R θ A P a b t u extra Ar J idx z o F D D0 ext Pack c d0 Tfin:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (pad:KPair_d M D D0 ext)
    (pack:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (zw:M.mem z w) (ne:z≠o) (ct:M.mem c θ) (fr:M.mem F R)
    (dr:M.mem d0 R) (dq:LCQuery (M:=M) T.Q T.H c d0)
    (space:Fseq_space_d I w w Tfin)
    (deck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        ∀s,M.mem s R→∀v,M.mem v R→GhSplit Z w v q s→
          Formula.satisfies (⟨fun i=>[v,H,k,D].get i,fun _=>D⟩:Env M 4) selected_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s))
    (winSrc:∀role σ,LCSelectedStrategy C D c F role σ→
      ∃A,LCGXWinner C w R Ar J T.Q T.H c T.len Tfin z o A role σ):
    ∃i,M.mem i T.len∧∃s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,M.mem d0 s.U∧
      ∀role σ A,LCSelectedStrategy C D c F role σ→LCSelectedStrategy C D s.c F role σ→
      LCGXWinner C w R Ar J T.Q T.H c T.len Tfin z o A role σ→M.mem i A:=by
  have rows role σ (row:LCSelectedStrategy C D c F role σ):M.IsSetFunctionFromTo I σ Tfin w:=by
    obtain ⟨A,win⟩:=winSrc role σ row
    exact (gx_winner_shape C win).2
  have splitTypes r x y (rr:M.mem r R) (spl:GhSplit Z w r x y):M.mem x R∧M.mem y R:=by
    obtain ⟨L,H,clock,xx,yy⟩:=spl
    obtain ⟨x',xf,readx⟩:=re_exists_l I Z clock.1 ((real.2 r).mp rr)
    obtain ⟨y',yf,ready⟩:=re_exists_l I Z clock.2.1 ((real.2 r).mp rr)
    obtain rfl:=re_unique_l I Z.1 xx readx
    obtain rfl:=re_unique_l I Z.1 yy ready
    exact ⟨(real.2 x).mpr xf,(real.2 y).mpr yf⟩
  have left σ (row:LCSelectedStrategy C D c F z σ) r x y (rr:M.mem r R)
      (spl:GhSplit Z w r x y) (fol:Gm_follows_d I true w σ r):
      ∃A,LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y:=by
    obtain ⟨A,win⟩:=winSrc z σ row
    rcases win with ⟨_,V,pay,win⟩|⟨eq,_,_,_,_,_⟩
    · obtain ⟨xr,yr⟩:=splitTypes r x y rr spl
      exact ⟨A,(gx_payoff_read Z real pay rr xr yr spl).mp (win.2 r rr fol)⟩
    · exact (ne (Z.1.eq_of_same_members _ _ eq)).elim
  have right σ (row:LCSelectedStrategy C D c F o σ) r x y (rr:M.mem r R)
      (spl:GhSplit Z w r x y) (fol:Gm_follows_d I false w σ r):
      ∃A,¬LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y:=by
    obtain ⟨A,win⟩:=winSrc o σ row
    rcases win with ⟨eq,_,_,_⟩|⟨_,B,V,_,pay,win⟩
    · exact (ne (Z.1.eq_of_same_members _ _ eq).symm).elim
    · obtain ⟨xr,yr⟩:=splitTypes r x y rr spl
      exact ⟨B,fun h=>win.2 r rr fol ((gx_payoff_read Z real pay rr xr yr spl).mpr h)⟩
  have supply n L (nw:M.mem n w) (lf:M.IsSetFunctionFromTo I L n R):
      ∃r,LCGXSelectedChoice C D w R Ar J z o F T.Q T.H c T.len d0 L r:=
    gx_selected_choice_exists C T real prod inj pad pack arith zw fr nw ct dr dq lf deck left right
  obtain ⟨i,ii,s,du,ig,jg⟩:=gx_selected_common_role_value C T real prod inj ct space rows left right supply
  refine ⟨i,ii,s,du,fun role σ A grow lrow win=>?_⟩
  rcases win with ⟨eq,V,pay,win⟩|⟨eq,B,V,comp,pay,win⟩
  · obtain rfl:=Z.1.eq_of_same_members _ _ eq
    exact ig σ grow lrow A V pay win
  · obtain rfl:=Z.1.eq_of_same_members _ _ eq
    exact Classical.byContradiction (fun ni=>jg σ grow lrow B V pay win ((comp i).mpr ⟨ii,ni⟩))

#print axioms gx_selected_common_large
end UltimateL.RouteCol.LCFD
