import ColumnLCFDGXSelectedInstruction
import ColumnLCFDJointGoodCodes
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCSelectedCoverage / lcSelectedCoverage_m (D c v) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra,∃eta∈R,∃e∈R,∃h,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧GhSplit(w,v,eta,e)∧
    LCProxyEtaRank(D,c,eta,h)∧∀i∈h,∃r∈R,LCSelectedFibreMember(D,c,e,i,r)⟫

noncomputable def selected_coverage_formula:Formula 1 4:=lcSelectedCoverage_m (.bound 3) (.bound 2) .newest
theorem selected_coverage_closed:selected_coverage_formula.FreeClosed:=lcSelectedCoverage_m_freeClosed _ _ _ rfl rfl rfl

include C in
theorem selected_coverage_read {D D0 ext w R θ A P a b t u extra c v eta e H:M.Domain}
    (real:Baire_d I w R) (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (etaR:M.mem eta R) (er:M.mem e R) (spl:GhSplit Z w v eta e):
    Formula.satisfies (⟨fun i=>[v,H,c,D].get i,fun _=>D⟩:Env M 4) selected_coverage_formula↔
    ∃h,LCProxyEtaRank C D c eta h∧∀i,M.mem i h→∃r,M.mem r R∧LCSelectedFibreMember C D c e i r:=by
  have read:Formula.satisfies (⟨fun i=>[v,H,c,D].get i,fun _=>D⟩:Env M 4) selected_coverage_formula↔LCSelectedCoverage C D c v:=by
    simp only [selected_coverage_formula,lcSelectedCoverage_sat_l C];rfl
  refine read.trans ⟨?_,fun ⟨h,hr,hits⟩=>⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,eta,etaR,e,er,h,pad,pkt,spl,hr,hits⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',eta',_,e',_,h,pad',pkt',sp',hr,hits⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl sp'
  exact ⟨h,hr,hits⟩

/-- Actual Step 2 (8.3), including nonemptiness on every reflected
local fibre. It is a true query of the same stopped reflection history. -/
theorem gx_selected_coverage_large {w R θ Ar J Pack D D0 ext A P a b t u extra c eta e h Tfin z o:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (ct:M.mem c θ) (etaR:M.mem eta R) (er:M.mem e R)
    (top:LCProxyEtaRank C D c eta h)
    (hits:∀i,M.mem i h→∃r,M.mem r R∧LCSelectedFibreMember C D c e i r)
    (space:Fseq_space_d I w w Tfin)
    (deck:∀r,M.mem r R→∃s,M.mem s R∧∀H c,M.mem H T.X→M.mem c θ→
      (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) selected_coverage_formula)):
    ∃B,M.MemberSubset B T.len∧LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B∧
      ∀i,M.mem i B→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        ∃h',LCProxyEtaRank C D s.c eta h'∧
          ∀j,M.mem j h'→∃r,M.mem r R∧LCSelectedFibreMember C D s.c e j r:=by
  obtain ⟨v,vr,spl⟩:=gh_split_pair Z real etaR er
  obtain ⟨q,qr,read⟩:=deck v vr
  obtain ⟨r,rr,single⟩:=single_query Z real prod inj qr
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have truth:Formula.satisfies (⟨fun i=>[v,T.H,c,D].get i,fun _=>D⟩:Env M 4) selected_coverage_formula:=
    (selected_coverage_read C real pad pkt etaR er spl).mpr ⟨h,top,hits⟩
  have rq:LCQuery (M:=M) T.Q T.H c r:=(T.query ..).mpr ⟨hx,ct,rr,(single ..).mpr
    ((T.base ..).mpr ⟨hx,ct,qr,(read _ _ hx ct).mpr truth⟩)⟩
  obtainₛ B,br:=⟪i∈T.len | ∃e c0 U,LCAt(T.H,i,e,c0,U)∧r∈U⟫
  have bs:M.MemberSubset B T.len:=fun i ib=>((br i).mp ib).1
  refine ⟨B,bs,gx_reflection_large C T real prod inj ct space rr rq bs
    (fun i ii e b U at' ru=>(br i).mpr ⟨ii,e,b,U,at',ru⟩),?_⟩
  intro i ib s
  obtain ⟨e,c0,U,at',ru⟩:=((br i).mp ib).2
  obtain ⟨_,_,ue⟩:=stamped_at_unique C T.hf.1 at' s.at'
  have qr':LCQuery (M:=M) T.B s.pre s.c q:=(single ..).mp ((T.query ..).mp ((s.query r).mp (ue ▸ ru)).2).2.2.2
  exact (selected_coverage_read C real pad pkt etaR er spl).mp
    ((read s.pre s.c (fixed_prefix_in C T (bs i ib) s) s.cθ).mp ((T.base ..).mp qr').2.2.2)

#print axioms selected_coverage_read
#print axioms gx_selected_coverage_large
end UltimateL.RouteCol.LCFD
