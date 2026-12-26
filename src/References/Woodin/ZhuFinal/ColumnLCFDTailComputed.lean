import ColumnLCFDTailGridData
import ColumnLCFDTailLastReads
import ColumnLCFDTailDiagonalProof
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem grid_computed_row {D H h Good eη e w R Resp a b t u e1 p Past Q0 τ X B P Q F B' P' Q':M.Domain}
    (tab:GridTables C D H h Good eη e X B P Q)
    (norm:GridNormalized C (R:=R) (τ:=τ) (X:=X) (B:=B) (P:=P) (Q:=Q) (F:=F) (B':=B') (P':=P') (Q':=Q'))
    (safe:LCTailSafe C w R P' Q' B' Resp a b t u e1)
    (hit:∀i,M.mem i τ→¬M.mem i B'→LCTailHas C w R P' Q' Resp a b t u i e1)
    (row:LCGridRow C D H h Good eη e p Past Q0):
    LCTailHit C w R Past Q0 Resp a b t u e1↔¬LCGridBoundary (M:=M) h p:=by
  have px:=(tab.xr p).mpr ⟨Past,Q0,row⟩
  obtain ⟨i,it,pi⟩:=norm.inj.1.2.2 p px
  obtain ⟨pp,pq⟩:=(tab.read p Past Q0).mp row
  have hr:=tail_has_read C (w:=w) (Resp:=Resp) (a:=a) (b:=b) (t:=t) (u:=u) norm.data ((norm.pr p i Past pi).mpr pp) ((norm.qr p i Q0 pi).mpr pq) (p:=e1)
  have br:M.mem i B'↔LCGridBoundary (M:=M) h p:=(norm.br p i pi).trans ((tab.br p).trans ⟨And.right,fun b=>⟨px,b⟩⟩)
  exact ⟨fun hh bb=>safe i (br.mpr bb) (hr.mpr hh),fun nb=>hr.mp (hit i it (fun ib=>nb (br.mp ib)))⟩

include C in
theorem grid_last_at_stage {φ:UnarySchema 3} {Pack θ R w Ar J D D0 ext A Resp a b t u extra h Good eη e e1
     τ X B P Q F B' P' Q' i:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A Resp a b t u extra)
    (sub:M.MemberSubset Good T.κ) (gf:M.IsSetFunction I h)
    (coverage:GridCover C T D h Good eη e)
    (etaUnique:∀c,M.mem c θ→∀η η',LCProxyEtaRank C D c eη η→LCProxyEtaRank C D c eη η'→η=η')
    (tab:GridTables C D T.H h Good eη e X B P Q)
    (norm:GridNormalized C (R:=R) (τ:=τ) (X:=X) (B:=B) (P:=P) (Q:=Q) (F:=F) (B':=B') (P':=P') (Q':=Q'))
    (safe:LCTailSafe C w R P' Q' B' Resp a b t u e1)
    (hit:∀j,M.mem j τ→¬M.mem j B'→LCTailHas C w R P' Q' Resp a b t u j e1)
    (ii:M.mem i T.len) (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (sg:M.mem s.a Good):
    ∃g η,Rd_entry_d s.a g h∧LCProxyEtaRank C D s.c eη η∧M.mem g η∧LCProxyTailLast C D s.pre s.c h Good eη e e1 g:=by
  obtain ⟨_,g,η,ga,er,ge,cover⟩:=coverage i ii s sg
  obtain ⟨Past,past,_⟩:=proxy_past_set_exists C (H:=s.pre) (h:=h) (Good:=Good) (eη:=eη) (e:=e) pad pkt
  obtain ⟨Qg,fg,_⟩:=proxy_fibre_set_exists C (c:=s.c) (e:=e) (α:=g) pad pkt
  have exactRow α Q0 (ae:M.mem α η) (gg:M.SameMembers g α∨M.mem g α) (fib:LCProxyFibreSet C D s.c e α Q0):
      LCTailHit C w R Past Q0 Resp a b t u e1↔g≠α:=by
    obtain ⟨p,pa⟩:=I.total s.a α
    have row:LCGridRow C D T.H h Good eη e p Past Q0:=(grid_row_read C T sub pa).mpr
      ⟨sg,i,ii,s,rfl,g,η,ga,er,ae,gg,past,fib⟩
    refine (grid_computed_row C tab norm safe hit row).trans ?_
    refine ⟨?_,?_⟩
    · intro nb eq
      exact nb ⟨s.a,α,pa,eq ▸ ga⟩
    · rintro ne ⟨clk,β,pair,hb⟩
      obtain ⟨rfl,rfl⟩:=I.injective pa pair
      exact ne (gf.2 s.a g α ga hb)
  refine ⟨g,η,ga,er,ge,(tail_last_exact C pad pkt er (fun η' h=>etaUnique s.c s.cθ η' η h er) past fg).mpr
    ⟨ge,fun hh=>(exactRow g Qg ge (.inl fun k=>Iff.rfl) fg).mp hh rfl,?_⟩⟩
  intro β be gb
  obtain ⟨Qβ,fb,_⟩:=proxy_fibre_set_exists C (c:=s.c) (e:=e) (α:=β) pad pkt
  exact ⟨Qβ,fb,(exactRow β Qβ be (.inr gb) fb).mpr (fun eq=>KP.mem_irrefl_d K β (eq ▸ gb))⟩

include C in
theorem tail_last_restrict_params {φ:UnarySchema 3} {Pack θ R w Ar J D h h' Good Good' eη e e1 α i:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (ii:M.mem i T.len) (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (sub:M.MemberSubset Good T.κ) (hr:M.IsRestrictionOf I h' h s.a)
    (gr:∀v,M.mem v Good'↔M.mem v s.a∧M.mem v Good):
    LCProxyTailLast C D s.pre s.c h Good eη e e1 α↔LCProxyTailLast C D s.pre s.c h' Good' eη e e1 α:=by
  have same r:LCProxyEarlierTail C D s.pre h Good eη e r↔LCProxyEarlierTail C D s.pre h' Good' eη e r:=
    (earlier_tail_full_prefix_read C T s sub).trans (earlier_tail_prefix_read C T ii s sub hr gr).symm
  constructor
  · rintro ⟨D0,ext,w,R,θ,A,Resp,a,b,t,u,extra,Past,Q,η,pad,pkt,et,ae,past,fib,miss,all⟩
    exact ⟨D0,ext,w,R,θ,A,Resp,a,b,t,u,extra,Past,Q,η,pad,pkt,et,ae,fun r=>(past r).trans (same r),fib,miss,all⟩
  · rintro ⟨D0,ext,w,R,θ,A,Resp,a,b,t,u,extra,Past,Q,η,pad,pkt,et,ae,past,fib,miss,all⟩
    exact ⟨D0,ext,w,R,θ,A,Resp,a,b,t,u,extra,Past,Q,η,pad,pkt,et,ae,fun r=>(past r).trans (same r).symm,fib,miss,all⟩

#print axioms grid_computed_row
#print axioms grid_last_at_stage
#print axioms tail_last_restrict_params
end UltimateL.RouteCol.LCFD
