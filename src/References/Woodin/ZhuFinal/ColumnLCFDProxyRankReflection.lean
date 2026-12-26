import ColumnLCFDGoodRankCode
import ColumnLCFDGXClockInjection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCProxyRankExists / lcProxyRankExists_m (D c code) in M using C,Z,I,Z.1 :=
  ⟪∃i,LCProxyCodeRank(D,c,code,i)⟫

noncomputable def proxy_rank_exists_formula:Formula 1 4:=lcProxyRankExists_m (.bound 3) (.bound 2) .newest
theorem proxy_rank_exists_closed:proxy_rank_exists_formula.FreeClosed:=lcProxyRankExists_m_freeClosed _ _ _ rfl rfl rfl

include C in
theorem proxy_rank_exists_read (code H c D:M.Domain):
    Formula.satisfies (⟨fun i=>[code,H,c,D].get i,fun _=>D⟩:Env M 4) proxy_rank_exists_formula↔
      ∃i,LCProxyCodeRank C D c code i:=by
  simp only [proxy_rank_exists_formula,lcProxyRankExists_sat_l C];rfl

/-- Actual 5.24 generator reflection. The SAME real selector code
is interpreted at each proxy A_c; it has one rank for the whole top degree. -/
theorem gx_proxy_rank_large {w R θ Ar J Pack D c code α Tfin z o:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (ct:M.mem c θ) (cr:M.mem code R)
    (top:LCProxyCodeRank C D c code α)
    (space:Fseq_space_d I w w Tfin)
    (deck:∀r,M.mem r R→∃s,M.mem s R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        Formula.satisfies (⟨fun i=>[r,H,k,D].get i,fun _=>D⟩:Env M 4) proxy_rank_exists_formula)):
    ∃B,M.MemberSubset B T.len∧LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B∧
      ∀i,M.mem i B→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        ∃β,M.mem β s.c∧M.mem β T.κ∧LCProxyCodeRank C D s.c code β:=by
  obtain ⟨q,qr,read⟩:=deck code cr
  obtain ⟨r,rr,single⟩:=single_query Z real prod inj qr
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have truth:Formula.satisfies (⟨fun i=>[code,T.H,c,D].get i,fun _=>D⟩:Env M 4) proxy_rank_exists_formula:=
    (proxy_rank_exists_read C ..).mpr ⟨α,top⟩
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
  obtain ⟨β,h⟩:=(proxy_rank_exists_read C ..).mp
    ((read s.pre s.c (fixed_prefix_in C T (bs i ib) s) s.cθ).mp ((T.base ..).mp qr').2.2.2)
  have bc:M.mem β s.c:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,b,_,_,_⟩:=h
    exact b
  exact ⟨β,bc,(T.oθ.mem T.kθ).transitive s.c s.cκ β bc,h⟩

/-- The reflected rank graph has the actual clock value as input. -/
set_predicate LCProxyClockRank / lcProxyClockRank_m (D H len Clock code a α) in M using C,Z,I,Z.1 :=
  ⟪∃i∈len,rd_entry0_sat_l(i,a,Clock)∧∃e c U,LCAt(H,i,e,c,U)∧LCProxyCodeRank(D,c,code,α)⟫

include C in
theorem proxy_clock_stage_read {φ:UnarySchema 3} {Pack θ R w Ar J D Clock code i α:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (ii:M.mem i T.len) (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i):
    LCProxyClockRank C D T.H T.len Clock code s.a α↔LCProxyCodeRank C D s.c code α:=by
  obtain ⟨a,ak,ia⟩:=cf.1.2.2 i ii
  obtain ⟨L,lr,clk⟩:=cs.2 i ii a ia
  obtain rfl:=restriction_same C lr s.prev
  obtain rfl:=clock_compare C T.oθ (T.oθ.transitive T.κ T.kθ a ak) s.aθ clk s.clock
  refine ⟨?_,fun h=>⟨i,ii,ia,s.e,s.c,s.U,s.at',h⟩⟩
  rintro ⟨j,jj,ja,e,c,U,at',h⟩
  obtain rfl:=cf.2 i j s.a ia ja
  obtain ⟨_,rfl,_⟩:=stamped_at_unique C T.hf.1 at' s.at'
  exact h

#print axioms proxy_rank_exists_read
#print axioms gx_proxy_rank_large
#print axioms proxy_clock_stage_read
end UltimateL.RouteCol.LCFD
