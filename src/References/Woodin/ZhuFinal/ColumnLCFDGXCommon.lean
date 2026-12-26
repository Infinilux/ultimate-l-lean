import ColumnLCFDGXOdd
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem gx_common_play {w R T L H v σ:M.Domain}
    (real:Baire_d I w R) (space:Fseq_space_d I w w T)
    (clock:GhExactClock Z w L H) (vr:M.mem v R)
    (sf:M.IsSetFunctionFromTo I σ T w):
    (∃r,M.mem r R∧∃x,M.mem x R∧GhSplit Z w r x v∧Gm_follows_d I true w σ r)∧
    (∃r,M.mem r R∧∃y,M.mem y R∧GhSplit Z w r v y∧Gm_follows_d I false w σ r):=by
  obtain ⟨τ,tf,odd⟩:=fixed_odd_strategy Z real space clock vr
  obtain ⟨r,rr,fo,go⟩:=game_battle Z real space sf tf
  obtain ⟨x,xf,xr⟩:=re_exists_l I Z clock.turns.left.1 ((real.2 r).mp rr)
  obtain ⟨τ',tf',even⟩:=fixed_even_strategy Z real space clock vr
  obtain ⟨s,sr,fo',go'⟩:=game_battle Z real space tf' sf
  obtain ⟨y,yf,yr⟩:=re_exists_l I Z clock.turns.right.1 ((real.2 s).mp sr)
  exact ⟨⟨r,rr,x,(real.2 x).mpr xf,⟨L,H,⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩,xr,odd r rr go⟩,fo⟩,
    ⟨s,sr,y,(real.2 y).mpr yf,⟨L,H,⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩,even s sr fo',yr⟩,go'⟩⟩

theorem gx_common_role_value {w R θ Ar J idx z o F Pack c Tfin:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (ct:M.mem c θ)
    (space:Fseq_space_d I w w Tfin)
    (rows:∀role σ,LCGXFamilyRow C w R Ar J idx z o F role σ→M.IsSetFunctionFromTo I σ Tfin w)
    (left:∀σ,LCGXFamilyRow C w R Ar J idx z o F z σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I true w σ r→∃A,LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y)
    (right:∀σ,LCGXFamilyRow C w R Ar J idx z o F o σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I false w σ r→∃A,¬LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y)
    (supply:∀n L,M.mem n w→M.IsSetFunctionFromTo I L n R→
      ∃r,LCGXCertChoice C w R Ar J idx z o F T.Q T.H c T.len L r):
    ∃i,M.mem i T.len∧
      (∀σ,LCGXFamilyRow C w R Ar J idx z o F z σ→∀A V,
        LCGXPayoff Z w R Ar J T.Q T.H c T.len A V→Gm_win_d I true w R Tfin V σ→M.mem i A)∧
      (∀σ,LCGXFamilyRow C w R Ar J idx z o F o σ→∀A V,
        LCGXPayoff Z w R Ar J T.Q T.H c T.len A V→Gm_win_d I false w R Tfin V σ→¬M.mem i A):=by
  obtain ⟨v,legal,common⟩:=gx_common_challenge C T real prod inj supply
  obtain ⟨i,out⟩:=gx_output_exists C T real prod inj ct legal legal
  obtain ⟨L,H,clock⟩:=gh_clock_exists Z real.1
  obtain ⟨ii,e,b,U,at',vin,_⟩:=out.1
  refine ⟨i,ii,?_,?_⟩
  · intro σ row A V pay win
    obtain ⟨⟨r,rr,x,xr,spl,fol⟩,_⟩:=gx_common_play C real space clock legal.1 (rows z σ row)
    have xlegal:LCGXTrack (M:=M) w R Ar J T.Q T.H c x:=by
      refine ⟨xr,fun n nw=>?_⟩
      obtain ⟨A',w'⟩:=left σ row r x v rr spl fol
      exact gx_i_output_legal Z real.1 nw w' (fun j jn=>legal.2 j ((real.1.isOrdinal K).transitive n nw j jn))
    have xin:LCGXTrackIn (M:=M) w R Ar J U x:=by
      refine ⟨xr,fun n nw s sr rd=>?_⟩
      exact common i ii e b U at' vin n nw s ⟨sr,r,rr,x,xr,v,legal.1,spl,
        .inl ⟨σ,row,fol,fun _ _ _ _ h=>h,rd⟩⟩
    have output:LCGXOutput (M:=M) w R Ar J T.H T.len x v i:=by
      refine ⟨⟨ii,e,b,U,at',xin,vin⟩,?_⟩
      rintro j ji ⟨jj,e',b',U',at'',_,vin'⟩
      exact out.2 j ji ⟨jj,e',b',U',at'',vin',vin'⟩
    have law:LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x v:=(gx_payoff_read Z real pay rr xr legal.1 spl).mp (win.2 r rr fol)
    obtain ⟨j,ja,jout⟩:=(gx_win_on_legal xlegal legal).mp law
    exact (gx_output_unique C T jout output) ▸ ja
  · intro σ row A V pay win
    obtain ⟨_,r,rr,y,yr,spl,fol⟩:=gx_common_play C real space clock legal.1 (rows o σ row)
    have ylegal:LCGXTrack (M:=M) w R Ar J T.Q T.H c y:=by
      refine ⟨yr,fun n nw=>?_⟩
      obtain ⟨A',w'⟩:=right σ row r v y rr spl fol
      exact gx_ii_output_legal Z real.1 nw w' (fun j le=>legal.2 j (le.elim (fun eq=>eq.symm ▸ nw)
        (fun jn=>(real.1.isOrdinal K).transitive n nw j jn)))
    have yin:LCGXTrackIn (M:=M) w R Ar J U y:=by
      refine ⟨yr,fun n nw s sr rd=>?_⟩
      obtain ⟨n',suc,nw'⟩:=real.1.1.2 n nw
      exact common i ii e b U at' vin n' nw' s ⟨sr,r,rr,v,legal.1,y,yr,spl,
        .inr ⟨σ,row,fol,fun _ _ _ _ h=>h,n,suc.predecessor_mem,suc,rd⟩⟩
    have output:LCGXOutput (M:=M) w R Ar J T.H T.len v y i:=by
      refine ⟨⟨ii,e,b,U,at',vin,yin⟩,?_⟩
      rintro j ji ⟨jj,e',b',U',at'',vin',_⟩
      exact out.2 j ji ⟨jj,e',b',U',at'',vin',vin'⟩
    intro ia
    exact win.2 r rr fol ((gx_payoff_read Z real pay rr legal.1 yr spl).mpr
      ((gx_win_on_legal legal ylegal).mpr ⟨i,ia,output⟩))

#print axioms gx_common_play
#print axioms gx_common_role_value
end UltimateL.RouteCol.LCFD
