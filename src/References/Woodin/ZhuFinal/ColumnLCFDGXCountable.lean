import ColumnLCFDGXWinner
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem gx_countably_intersects {w R θ A P a b t u extra Ar J idx z o S Pack D c d Tfin:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o) (zw:M.mem z w) (ow:M.mem o w) (ne:z≠o)
    (ct:M.mem c θ) (dr:M.mem d R) (dq:LCQuery (M:=M) T.Q T.H c d)
    (space:Fseq_space_d I w w Tfin) (number:Gs_number_d I w Tfin idx)
    (deck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        ∀s,M.mem s R→∀v,M.mem v R→GhSplit Z w v q s→
          Formula.satisfies (⟨fun i=>[v,H,k,D].get i,fun _=>D⟩:Env M 4) counted_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s))
    (sf:M.IsSetFunction I S)
    (total:∀i,M.mem i w→∃A,Rd_entry_d i A S)
    (large:∀i A,M.mem i w→Rd_entry_d i A S→LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o A):
    ∃i,M.mem i T.len∧∀n B,M.mem n w→Rd_entry_d n B S→M.mem i B:=by
  obtain ⟨F,fr,src,cover⟩:=gx_code_counted_family C real prod inj number zw ow sf total large
  have rows role σ (row:LCGXFamilyRow C w R Ar J idx z o F role σ):M.IsSetFunctionFromTo I σ Tfin w:=by
    obtain ⟨i,B,iw,ib,win⟩:=src role σ row
    exact (gx_winner_shape C win).2
  have left σ (row:LCGXFamilyRow C w R Ar J idx z o F z σ) r x y (rr:M.mem r R)
    (spl:GhSplit Z w r x y) (fol:Gm_follows_d I true w σ r):
    ∃A,LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y:=by
    obtain ⟨i,A,iw,ia,win⟩:=src z σ row
    rcases win with ⟨_,V,pay,win⟩|⟨eq,_,_,_,_,_⟩
    · have both:M.mem x R∧M.mem y R:=by
        -- the witnesses are the actual decoded tracks of the real
        obtain ⟨L,H,clock,xx,yy⟩:=spl
        obtain ⟨x',xf,readx⟩:=re_exists_l I Z clock.1 ((real.2 r).mp rr)
        obtain ⟨y',yf,ready⟩:=re_exists_l I Z clock.2.1 ((real.2 r).mp rr)
        obtain rfl:=re_unique_l I Z.1 xx readx
        obtain rfl:=re_unique_l I Z.1 yy ready
        exact And.intro ((real.2 x).mpr xf) ((real.2 y).mpr yf)
      obtain ⟨xr,yr⟩:=both
      exact ⟨A,(gx_payoff_read Z real pay rr xr yr spl).mp (win.2 r rr fol)⟩
    · exact (ne (Z.1.eq_of_same_members _ _ eq)).elim
  have right σ (row:LCGXFamilyRow C w R Ar J idx z o F o σ) r x y (rr:M.mem r R)
    (spl:GhSplit Z w r x y) (fol:Gm_follows_d I false w σ r):
    ∃A,¬LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y:=by
    obtain ⟨i,A,iw,ia,win⟩:=src o σ row
    rcases win with ⟨eq,_,_,_⟩|⟨_,B,V,_,pay,win⟩
    · exact (ne (Z.1.eq_of_same_members _ _ eq).symm).elim
    · have both:M.mem x R∧M.mem y R:=by
        obtain ⟨L,H,clock,xx,yy⟩:=spl
        obtain ⟨x',xf,readx⟩:=re_exists_l I Z clock.1 ((real.2 r).mp rr)
        obtain ⟨y',yf,ready⟩:=re_exists_l I Z clock.2.1 ((real.2 r).mp rr)
        obtain rfl:=re_unique_l I Z.1 xx readx
        obtain rfl:=re_unique_l I Z.1 yy ready
        exact And.intro ((real.2 x).mpr xf) ((real.2 y).mpr yf)
      obtain ⟨xr,yr⟩:=both
      exact ⟨B,fun h=>win.2 r rr fol ((gx_payoff_read Z real pay rr xr yr spl).mpr h)⟩
  have supply n L (nw:M.mem n w) (lf:M.IsSetFunctionFromTo I L n R):∃r,
      LCGXCertChoice C w R Ar J idx z o F T.Q T.H c T.len L r:=
    gx_cert_choice_exists C T real prod inj pack arith zw fr nw ct dr dq lf deck left right
  obtain ⟨i,ii,ig,jg⟩:=gx_common_role_value C T real prod inj ct space rows left right supply
  refine ⟨i,ii,fun n B nw nb=>?_⟩
  obtain ⟨role,σ,row,win⟩:=cover n B nw nb
  rcases win with ⟨eq,V,pay,win⟩|⟨eq,A,V,comp,pay,win⟩
  · obtain rfl:=Z.1.eq_of_same_members _ _ eq
    exact ig σ row B V pay win
  · obtain rfl:=Z.1.eq_of_same_members _ _ eq
    exact Classical.byContradiction (fun ni=>jg σ row A V pay win ((comp i).mpr ⟨ii,ni⟩))

#print axioms gx_countably_intersects
end UltimateL.RouteCol.LCFD
