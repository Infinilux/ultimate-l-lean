import ColumnLCFDGXRankedCommon
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem gx_ranked_intersects {w R θ A P a b t u extra Ar J idx z o Y Pack D c e F G U γ Atest Tfin:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o) (zw:M.mem z w) (_ow:M.mem o w) (ne:z≠o)
    (ct:M.mem c θ) (er:M.mem e R) (γκ:M.mem γ T.κ)
    (space:Fseq_space_d I w w Tfin)
    (deck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        ∀s,M.mem s R→∀v,M.mem v R→GhSplit Z w v q s→
          Formula.satisfies (⟨fun i=>[v,H,k,D].get i,fun _=>D⟩:Env M 4) ranked_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s))
    (coverDeck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        Formula.satisfies (⟨fun i=>[q,H,k,D].get i,fun _=>D⟩:Env M 4) gx_cover_formula))
    (tailDeck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        Formula.satisfies (⟨fun i=>[q,H,k,D].get i,fun _=>D⟩:Env M 4) clock_named_formula))
    (sc:LCScopedCoding C w R A T.H T.κ P a b t u F G U)
    (ff:M.IsSetFunction I F) (target:LCGXRankedTarget C w R Ar J T.Q T.H c T.len Tfin idx z o T.κ G γ Y Atest)
    (safe:GhSafe (M:=M) R U Atest e) (hits:∀i,M.mem i T.κ→GhMeets (M:=M) R G U e i)
    (yf:M.IsSetFunction I Y):
    ∃i,M.mem i T.len∧∀n B,M.mem n γ→Rd_entry_d n B Y→M.mem i B:=by
  obtain ⟨d0,dr,dq,coverage⟩:=gx_ranked_coverage_query C T real prod inj ctx pack ct γκ er sc hits coverDeck tailDeck
  have source i role σ (row:LCGXScopedWinner C D T.H e i role σ):M.mem i T.κ∧
      ((M.mem i γ∧∃B,Rd_entry_d i B Y∧LCGXWinner C w R Ar J T.Q T.H c T.len Tfin z o B role σ)∨
        (¬M.mem i γ∧LCGXWinner C w R Ar J T.Q T.H c T.len Tfin z o T.len role σ)):=
    gx_program_winner_target C real ff sc.2.2.1 target safe
      ((gx_scoped_winner_read C pack arith T.oθ T.kθ sc).mp row)
  have winSrc i role σ (row:LCGXScopedWinner C D T.H e i role σ):
      ∃A,LCGXWinner C w R Ar J T.Q T.H c T.len Tfin z o A role σ:=
    (source i role σ row).2.elim (fun ⟨_,B,_,win⟩=>⟨B,win⟩) (fun ⟨_,win⟩=>⟨T.len,win⟩)
  have rows i role σ (row:LCGXScopedWinner C D T.H e i role σ):M.IsSetFunctionFromTo I σ Tfin w:=by
    obtain ⟨A,win⟩:=winSrc i role σ row
    exact (gx_winner_shape C win).2
  have splitTypes r x y (rr:M.mem r R) (spl:GhSplit Z w r x y):M.mem x R∧M.mem y R:=by
    obtain ⟨L,H,clock,xx,yy⟩:=spl
    obtain ⟨x',xf,readx⟩:=re_exists_l I Z clock.1 ((real.2 r).mp rr)
    obtain ⟨y',yf,ready⟩:=re_exists_l I Z clock.2.1 ((real.2 r).mp rr)
    obtain rfl:=re_unique_l I Z.1 xx readx
    obtain rfl:=re_unique_l I Z.1 yy ready
    exact ⟨(real.2 x).mpr xf,(real.2 y).mpr yf⟩
  have left i σ (row:LCGXScopedWinner C D T.H e i z σ) r x y (rr:M.mem r R)
      (spl:GhSplit Z w r x y) (fol:Gm_follows_d I true w σ r):
      ∃A,LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y:=by
    obtain ⟨A,win⟩:=winSrc i z σ row
    rcases win with ⟨_,V,pay,win⟩|⟨eq,_,_,_,_,_⟩
    · obtain ⟨xr,yr⟩:=splitTypes r x y rr spl
      exact ⟨A,(gx_payoff_read Z real pay rr xr yr spl).mp (win.2 r rr fol)⟩
    · exact (ne (Z.1.eq_of_same_members _ _ eq)).elim
  have right i σ (row:LCGXScopedWinner C D T.H e i o σ) r x y (rr:M.mem r R)
      (spl:GhSplit Z w r x y) (fol:Gm_follows_d I false w σ r):
      ∃A,¬LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y:=by
    obtain ⟨A,win⟩:=winSrc i o σ row
    rcases win with ⟨eq,_,_,_⟩|⟨_,B,V,_,pay,win⟩
    · exact (ne (Z.1.eq_of_same_members _ _ eq).symm).elim
    · obtain ⟨xr,yr⟩:=splitTypes r x y rr spl
      exact ⟨B,fun h=>win.2 r rr fol ((gx_payoff_read Z real pay rr xr yr spl).mpr h)⟩
  have local_global i (ii:M.mem i T.len) (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (du:M.mem d0 s.U) j role σ (row:LCGXScopedWinner C D s.pre e j role σ):
      LCGXScopedWinner C D T.H e j role σ:=by
    obtain ⟨_,F',G',U',small,_⟩:=coverage i ii s du
    obtain ⟨_,gs,us⟩:=scoped_coding_restrict C ctx ii s.aθ s.prev small sc
    exact (gx_scoped_winner_read C pack arith T.oθ T.kθ sc).mpr (gx_program_winner_mono C
      (fun r j h=>((gs r j).mp h).1) us ((gx_scoped_winner_read C pack arith T.oθ s.aθ small).mp row))
  have supply n L (nw:M.mem n w) (lf:M.IsSetFunctionFromTo I L n R):
      ∃r,LCGXRankedChoice C D w R Ar J z o e T.Q T.H c T.len d0 L r:=
    gx_ranked_choice_exists C T real prod inj pack arith zw er nw ct dr dq lf deck left right
  obtain ⟨i,ii,s,du,ig,jg⟩:=gx_ranked_common_role_value C T real prod inj ct space rows left right local_global supply
  obtain ⟨gam,F',G',U',small,local_hits⟩:=coverage i ii s du
  obtain ⟨_,gs,us⟩:=scoped_coding_restrict C ctx ii s.aθ s.prev small sc
  refine ⟨i,ii,fun n B ng nb=>?_⟩
  have na:M.mem n s.a:=(T.oθ.mem s.aθ).transitive γ gam n ng
  obtain ⟨role,σ,row⟩:=gx_program_winner_hit C real ff sc.2.2.1 target safe (fun r j h=>((gs r j).mp h).1) us (local_hits n na)
  have srow:LCGXScopedWinner C D s.pre e n role σ:=(gx_scoped_winner_read C pack arith T.oθ s.aθ small).mpr row
  rcases (source n role σ (local_global i ii s du n role σ srow)).2 with ⟨_,B',nb',win⟩|⟨no,_⟩
  · obtain rfl:=yf.2 n B B' nb nb'
    rcases win with ⟨eq,V,pay,win⟩|⟨eq,A,V,comp,pay,win⟩
    · obtain rfl:=Z.1.eq_of_same_members _ _ eq
      exact ig n σ srow B V pay win
    · obtain rfl:=Z.1.eq_of_same_members _ _ eq
      exact Classical.byContradiction (fun ni=>jg n σ srow A V pay win ((comp i).mpr ⟨ii,ni⟩))
  · exact (no ng).elim

#print axioms gx_ranked_intersects
end UltimateL.RouteCol.LCFD
