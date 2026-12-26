import ColumnLCFDTailComputed
import ColumnLCFDGXLargeLogic
import ColumnLCFDStrongCompareSets
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Only the already paid joint reflection laws for the two fixed Claim C
    queries are consumed. Both use exactly the same moving clock and run. -/
def ClaimCReflect {Pack θ R w Ar J:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (D extra c h Good E2 Tfin z o:M.Domain) (ψ:UnarySchema 8):Prop:=
  ∀v,M.mem v R→ψ.denote (⟨fun i=>[T.κ,c,v,extra,T.H,D,Good,E2].get i,fun _=>D⟩:Env M 8) h→
    ∃B,LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B∧
      ∀i,M.mem i B→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        ∃h' Good' E2',M.IsRestrictionOf I h' h s.a∧
          (∀α,M.mem α Good'↔M.mem α s.a∧M.mem α Good)∧
          ψ.denote (⟨fun j=>[s.a,s.c,v,extra,s.pre,D,Good',E2'].get j,fun _=>D⟩:Env M 8) h'

/-- The concrete local last proof from the tail computation. -/
def ClaimCLocal {Pack θ R w Ar J:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J) (D h Good eη e e1:M.Domain):Prop:=
  ∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
    M.mem s.a Good→∃g η,Rd_entry_d s.a g h∧LCProxyEtaRank C D s.c eη η∧M.mem g η∧
      LCProxyTailLast C D s.pre s.c h Good eη e e1 g

include C in
theorem gx_claimC_top_last {Pack θ R w Ar J D D0 ext A Resp a b t u extra c h Good E2 eη e e1
     Tfin z o S2:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A Resp a b t u extra)
    (sub:M.MemberSubset Good T.κ)
    (etar:M.mem eη R) (er:M.mem e R) (e1r:M.mem e1 R)
    (three:GXThreeLaw C w R Ar J T.Q T.H c T.len Tfin z o)
    (large:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o S2)
    (clock:∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,M.mem i S2→M.mem s.a Good)
    (local':ClaimCLocal C T D h Good eη e e1)
    (reflect:ClaimCReflect C T D extra c h Good E2 Tfin z o claimC_missing_schema):
    ∃α,LCProxyTailLast C D T.H c h Good eη e e1 α:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨r,rr,spl'⟩:=gh_split_pair Z real er e1r
  obtain ⟨v,vr,spl⟩:=gh_split_pair Z real etar rr
  have truth:claimC_missing_schema.denote (⟨fun i=>[T.κ,c,v,extra,T.H,D,Good,E2].get i,fun _=>D⟩:Env M 8) h:=
    (claimC_missing_read C real pad pkt er etar e1r rr spl spl').mpr no
  obtain ⟨B,bl,br⟩:=reflect v vr truth
  obtain ⟨i,ii,ib,is,_⟩:=three B S2 S2 bl large large
  obtain ⟨s⟩:=T.stage i ii
  obtain ⟨h',Good',E2',hr,gr,bit⟩:=br i ib s
  obtain ⟨g,η,ga,eta,ge,last⟩:=local' i ii s (clock i ii s is)
  exact (claimC_missing_read C real pad pkt er etar e1r rr spl spl').mp bit
    ⟨g,(tail_last_restrict_params C T ii s sub hr gr).mp last⟩

include C in
theorem gx_claimC_rank_large {Pack θ R w Ar J D D0 ext A Resp a b t u extra c h Good E2 eη e e1
    Tfin z o S2 α fc Clock E V:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A Resp a b t u extra)
    (sub:M.MemberSubset Good T.κ)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ) (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (etaUnique:∀c,M.mem c θ→∀η η',LCProxyEtaRank C D c eη η→LCProxyEtaRank C D c eη η'→η=η')
    (etar:M.mem eη R) (er:M.mem e R) (e1r:M.mem e1 R) (fcr:M.mem fc R)
    (three:GXThreeLaw C w R Ar J T.Q T.H c T.len Tfin z o)
    (large:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o S2)
    (clock:∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,M.mem i S2→M.mem s.a Good)
    (local':ClaimCLocal C T D h Good eη e e1)
    (last:LCProxyTailLast C D T.H c h Good eη e e1 α)
    (rank:LCProxyCodeRank C D c fc α)
    (reflect:ClaimCReflect C T D extra c h Good E2 Tfin z o claimC_read_schema)
    (eq:LCEqualSet C D T.H T.len Clock fc h E)
    (pay:LCGXPayoff Z w R Ar J T.Q T.H c T.len E V) (det:Det_d I w R Tfin V):
    LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o E:=by
  obtain ⟨r,rr,spl2⟩:=gh_split_pair Z real e1r fcr
  obtain ⟨q,qr,spl1⟩:=gh_split_pair Z real er rr
  obtain ⟨v,vr,spl⟩:=gh_split_pair Z real etar qr
  have truth:claimC_read_schema.denote (⟨fun i=>[T.κ,c,v,extra,T.H,D,Good,E2].get i,fun _=>D⟩:Env M 8) h:=
    (claimC_read_read C real pad pkt er etar e1r fcr qr rr spl spl1 spl2).mpr ⟨α,last,rank⟩
  obtain ⟨B,bl,br⟩:=reflect v vr truth
  obtainₛ E',eRead:=⟪i∈T.len | i∉E⟫
  rcases gx_determined_large C (fun i ie=>((eq i).mp ie).1) eRead pay det with l|l
  · exact l
  · obtain ⟨i,ii,ib,is,ic⟩:=three B S2 E' bl large l
    obtain ⟨s⟩:=T.stage i ii
    obtain ⟨h',Good',E2',hr,gr,bit⟩:=br i ib s
    obtain ⟨g,η,ga,eta,ge,last'⟩:=local' i ii s (clock i ii s is)
    obtain ⟨β,last'',rank'⟩:=(claimC_read_read C real pad pkt er etar e1r fcr qr rr spl spl1 spl2).mp bit
    have sameLast:LCProxyTailLast C D s.pre s.c h Good eη e e1 β:=(tail_last_restrict_params C T ii s sub hr gr).mpr last''
    have oη:M.IsOrdinal η:=(proxy_eta_bound C eta).elim (fun eq=>eq.symm ▸ T.oθ.mem s.cθ) (fun ec=>(T.oθ.mem s.cθ).mem ec)
    obtain rfl:=tail_last_unique C pad pkt oη eta (fun η' h=>etaUnique s.c s.cθ η' η h eta) last' sameLast
    exact (((eRead i).mp ic).2 ((equal_set_stage_read C T cf cs ii s eq).mpr ⟨g,g,rank',ga,rfl⟩)).elim

#print axioms gx_claimC_top_last
#print axioms gx_claimC_rank_large
end UltimateL.RouteCol.LCFD
