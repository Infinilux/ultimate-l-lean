import ColumnLCFDTailGridDisjoint
import ColumnLCFDStrongFirst
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Coverage is the exact previously established semantic S1 condition,
    restricted to the selected S2 clocks. -/
def GridCover {φ:UnarySchema 3} {Pack θ R w Ar J:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J) (D h Good eη e:M.Domain):Prop:=
  ∀j, M.mem j T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j,
    M.mem s.a Good→M.mem s.a s.c∧∃g η, Rd_entry_d s.a g h∧LCProxyEtaRank C D s.c eη η∧
      M.mem g η∧∀α,M.mem α η→∃r,LCSelectedFibreMember C D s.c e α r

structure GridNormalized {R τ X B P Q F B' P' Q':M.Domain}:Prop where
  inj : M.IsSetInjectionFromTo I F X τ
  onto : M.IsSetSurjectiveOnto I F X τ
  data : TailData C R τ B' P' Q'
  rank : ∀p q i j,Rd_entry_d p i F→Rd_entry_d q j F→(LCTailLex (M:=M) p q↔M.mem i j)
  br : ∀p i,Rd_entry_d p i F→(M.mem i B'↔M.mem p B)
  pr : ∀p i V,Rd_entry_d p i F→(Rd_entry_d i V P'↔Rd_entry_d p V P)
  qr : ∀p i V,Rd_entry_d p i F→(Rd_entry_d i V Q'↔Rd_entry_d p V Q)

include C in
theorem grid_cover_cross {φ:UnarySchema 3} {Pack θ R w Ar J D h Good Good2 eη e S1 Bad Gstage S2:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (first:LCStrongFirstSet C D T.H T.len T.κ h eη e S1)
    (gs:∀i,M.mem i Gstage↔M.mem i S1∧¬M.mem i Bad)
    (second:LCStrongS2Set C D T.H T.κ h Good eη e Gstage S2)
    (old:∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
      M.mem s.a Good↔M.mem i Gstage)
    (new:∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
      M.mem s.a Good2↔M.mem i S2):
    GridCover C T D h Good2 eη e∧GridCross C T D h Good2 eη e:=by
  refine ⟨?_,?_⟩
  · intro i ii s sg
    have si:=((gs i).mp ((second i).mp ((new i ii s).mp sg)).1).1
    exact (strong_first_point_read C T ii s).mp ((first i).mp si).2
  · intro i j ii jj ij s t sg tg g η η' α β r ga er ae ge er' be mem
    have oldsg:=(old i ii s).mpr ((second i).mp ((new i ii s).mp sg)).1
    exact strong_s2_point_read C T jj ii ij t s ((second j).mp ((new j jj t).mp tg)).2
      oldsg ga er ae ge mem er' be

include C in
theorem tail_grid_data {φ:UnarySchema 3} {Pack θ R w Ar J D D0 ext A Resp a b t u extra h Good eη e Clock:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (real:Baire_d I w R) (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A Resp a b t u extra)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (sub:M.MemberSubset Good T.κ) (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (gf:M.IsSetFunction I h)
    (coverage:GridCover C T D h Good eη e)
    (etaUnique:∀c,M.mem c θ→∀η η',LCProxyEtaRank C D c eη η→LCProxyEtaRank C D c eη η'→η=η')
    (cross:GridCross C T D h Good eη e):
    ∃Product Power X B P Q τ F B' P' Q',M.IsCartesianProduct I Product T.κ T.κ∧M.IsPowerSetOf Power R∧M.MemberSubset X Product∧
      M.IsSetFunctionFromTo I P X Power∧M.IsSetFunctionFromTo I Q X Power∧GridTables C D T.H h Good eη e X B P Q∧
      GridNormalized C (R:=R) (τ:=τ) (X:=X) (B:=B) (P:=P) (Q:=Q) (F:=F) (B':=B') (P':=P') (Q':=Q'):=by
  obtain ⟨Prod,Pow,X,B,P,Q,prod,pow,xsub,pf,qf,tab⟩:=tail_grid_tables C T pad pkt sub cf cs
  have nonempty p V (pv:Rd_entry_d p V Q):∃x,M.mem x V:=by
    obtain ⟨Pa,hpa,pa⟩:=pf.2.2 p (qf.input_mem_of_pairMember pv)
    obtain ⟨clk,α,i,c,g,η,pre,pair,ag,prior,restr,ga,er,ae,ge,past,fib⟩:=(tab.read p Pa V).mpr ⟨pa,pv⟩
    have ii:=proxy_prior_index C T prior
    obtain ⟨s⟩:=T.stage i ii
    obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T ii s (T.oθ.transitive T.κ T.kθ clk (sub clk ag))).mp prior
    obtain ⟨_,g',η',ga',er',g'e,cover⟩:=coverage i ii s ag
    obtain rfl:=etaUnique s.c s.cθ η η' er er'
    obtain ⟨r,hr⟩:=cover α ae
    exact ⟨r,(fib r).mpr hr⟩
  have apart p q (lt:LCTailLex (M:=M) p q) Pa V V' (pp:Rd_entry_d p Pa P) (pv:Rd_entry_d p V Q) (qv:Rd_entry_d q V' Q)
      r (rv:M.mem r V'):¬M.mem r Pa∧¬M.mem r V:=by
    obtain ⟨Pa',hp,qp⟩:=pf.2.2 q (qf.input_mem_of_pairMember qv)
    exact grid_lex_apart C T real pad pkt ctx sub cross ((tab.read p Pa V).mpr ⟨pp,pv⟩)
      ((tab.read q Pa' V').mpr ⟨qp,qv⟩) lt rv
  have behind p q (lt:LCTailLex (M:=M) p q) (qb:M.mem q B) Pa V (qp:Rd_entry_d q Pa P) (pv:Rd_entry_d p V Q):
      M.MemberSubset V Pa:=by
    obtain ⟨Pa',hp,pp⟩:=pf.2.2 p (qf.input_mem_of_pairMember pv)
    obtain ⟨V',hv,qv⟩:=qf.2.2 q (pf.input_mem_of_pairMember qp)
    exact fun r rv=>grid_lex_behind C T sub gf ((tab.read p Pa' V).mpr ⟨pp,pv⟩)
      ((tab.read q Pa V').mpr ⟨qp,qv⟩) lt ((tab.br q).mp qb).2 rv
  obtain ⟨τ,F,B',P',Q',inj,onto,data,rank,br,pr,qr⟩:=
    tail_lex_transport C (T.oθ.mem T.kθ) prod xsub tab.bsub pow pf qf nonempty apart behind
  exact ⟨Prod,Pow,X,B,P,Q,τ,F,B',P',Q',prod,pow,xsub,pf,qf,tab,inj,onto,data,rank,br,pr,qr⟩

#print axioms grid_cover_cross
#print axioms tail_grid_data
end UltimateL.RouteCol.LCFD
