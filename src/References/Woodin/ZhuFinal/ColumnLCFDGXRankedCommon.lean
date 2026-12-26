import ColumnLCFDGXRankedSequence
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem gx_ranked_common_role_value {D w R θ Ar J z o F Pack c d0 Tfin:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (ct:M.mem c θ)
    (space:Fseq_space_d I w w Tfin)
    (rows:∀j role σ,LCGXScopedWinner C D T.H F j role σ→M.IsSetFunctionFromTo I σ Tfin w)
    (left:∀j σ,LCGXScopedWinner C D T.H F j z σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I true w σ r→∃A,LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y)
    (right:∀j σ,LCGXScopedWinner C D T.H F j o σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I false w σ r→∃A,¬LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y)
    (local_global:∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,M.mem d0 s.U→
      ∀j role σ,LCGXScopedWinner C D s.pre F j role σ→LCGXScopedWinner C D T.H F j role σ)
    (supply:∀n L,M.mem n w→M.IsSetFunctionFromTo I L n R→
      ∃r,LCGXRankedChoice C D w R Ar J z o F T.Q T.H c T.len d0 L r):
    ∃i,M.mem i T.len∧∃s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,M.mem d0 s.U∧
      (∀k σ,LCGXScopedWinner C D s.pre F k z σ→∀A V,
        LCGXPayoff Z w R Ar J T.Q T.H c T.len A V→Gm_win_d I true w R Tfin V σ→M.mem i A)∧
      (∀k σ,LCGXScopedWinner C D s.pre F k o σ→∀A V,
        LCGXPayoff Z w R Ar J T.Q T.H c T.len A V→Gm_win_d I false w R Tfin V σ→¬M.mem i A):=by
  obtain ⟨v,legal,common⟩:=gx_ranked_common_challenge C T real prod inj supply
  obtain ⟨i,out⟩:=gx_output_exists C T real prod inj ct legal legal
  obtain ⟨L,H,clock⟩:=gh_clock_exists Z real.1
  obtain ⟨ii,e,b,U,at',vin,_⟩:=out.1
  obtain ⟨s⟩:=T.stage i ii
  obtain ⟨_,_,eq⟩:=stamped_at_unique C T.hf.1 at' s.at'
  subst U
  have ⟨du,all⟩:=common i ii s.e s.c s.U s.at' s.pre s.prev vin
  refine ⟨i,ii,s,du,?_,?_⟩
  · intro k σ row A V pay win
    have grow:=local_global i ii s du k _ σ row
    obtain ⟨⟨r,rr,x,xr,spl,fol⟩,_⟩:=gx_common_play C real space clock legal.1 (rows k z σ grow)
    have xlegal:LCGXTrack (M:=M) w R Ar J T.Q T.H c x:=by
      refine ⟨xr,fun n nw=>?_⟩
      obtain ⟨A',w'⟩:=left k σ grow r x v rr spl fol
      exact gx_i_output_legal Z real.1 nw w' (fun j jn=>legal.2 j ((real.1.isOrdinal K).transitive n nw j jn))
    have xin:LCGXTrackIn (M:=M) w R Ar J s.U x:=by
      refine ⟨xr,fun n nw s sr rd=>?_⟩
      exact all n nw s ⟨sr,r,rr,x,xr,v,legal.1,spl,
        .inl ⟨k,σ,row,fol,fun _ _ _ _ h=>h,rd⟩⟩
    have output:LCGXOutput (M:=M) w R Ar J T.H T.len x v i:=by
      refine ⟨⟨ii,s.e,s.c,s.U,s.at',xin,vin⟩,?_⟩
      rintro j ji ⟨jj,e',b',U',at'',_,vin'⟩
      exact out.2 j ji ⟨jj,e',b',U',at'',vin',vin'⟩
    have law:LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x v:=(gx_payoff_read Z real pay rr xr legal.1 spl).mp (win.2 r rr fol)
    obtain ⟨j,ja,jout⟩:=(gx_win_on_legal xlegal legal).mp law
    exact (gx_output_unique C T jout output) ▸ ja
  · intro k σ row A V pay win
    have grow:=local_global i ii s du k _ σ row
    obtain ⟨_,r,rr,y,yr,spl,fol⟩:=gx_common_play C real space clock legal.1 (rows k o σ grow)
    have ylegal:LCGXTrack (M:=M) w R Ar J T.Q T.H c y:=by
      refine ⟨yr,fun n nw=>?_⟩
      obtain ⟨A',w'⟩:=right k σ grow r v y rr spl fol
      exact gx_ii_output_legal Z real.1 nw w' (fun j le=>legal.2 j (le.elim (fun eq=>eq.symm ▸ nw)
        (fun jn=>(real.1.isOrdinal K).transitive n nw j jn)))
    have yin:LCGXTrackIn (M:=M) w R Ar J s.U y:=by
      refine ⟨yr,fun n nw s sr rd=>?_⟩
      obtain ⟨n',suc,nw'⟩:=real.1.1.2 n nw
      exact all n' nw' s ⟨sr,r,rr,v,legal.1,y,yr,spl,
        .inr ⟨k,σ,row,fol,fun _ _ _ _ h=>h,n,suc.predecessor_mem,suc,rd⟩⟩
    have output:LCGXOutput (M:=M) w R Ar J T.H T.len v y i:=by
      refine ⟨⟨ii,s.e,s.c,s.U,s.at',vin,yin⟩,?_⟩
      rintro j ji ⟨jj,e',b',U',at'',vin',_⟩
      exact out.2 j ji ⟨jj,e',b',U',at'',vin',vin'⟩
    intro ia
    exact win.2 r rr fol ((gx_payoff_read Z real pay rr legal.1 yr spl).mpr
      ((gx_win_on_legal legal ylegal).mpr ⟨i,ia,output⟩))

#print axioms gx_ranked_common_role_value
end UltimateL.RouteCol.LCFD
