import ColumnLCFDGXRankedCoverage
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCProxyLong / lcProxyLong_m (H c) in M :=
  ⟪∃a∈c,LCClockLeast(H,a)⟫

noncomputable def proxy_long_formula:Formula 1 4:=lcProxyLong_m (.bound 1) (.bound 2)
theorem proxy_long_closed:proxy_long_formula.FreeClosed:=lcProxyLong_m_freeClosed _ _ rfl rfl

include C in
theorem proxy_long_read (y H c D:M.Domain):
    Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env M 4) proxy_long_formula↔
      LCProxyLong (M:=M) H c:=by
  simp only [proxy_long_formula,lcProxyLong_sat_l Z.1];rfl

include C in
theorem proxy_long_clock {θ H a c:M.Domain}
    (oθ:M.IsOrdinal θ) (at':M.mem a θ) (ct:M.mem c θ)
    (clk:LCClockLeast (M:=M) H a):
    LCProxyLong (M:=M) H c↔M.mem a c:=by
  refine ⟨?_,fun h=>⟨a,h,clk⟩⟩
  rintro ⟨b,bc,clk'⟩
  have eq:=clock_compare C oθ at' (oθ.transitive c ct b bc) clk clk'
  exact eq ▸ bc

set_predicate LCProxyCoding / lcProxyCoding_m (w R A c P a b t u F G U) in M using Z,I,Z.1 :=
  ⟪rd_entry0_sat_l(c,F,A)∧VpPairNorm(w,R,c,F,G)∧VpProgramChart(w,R,c,G,P,a,b,t,u,U)⟫

include C in
theorem proxy_coding_exists {w R θ A P a b t u c:M.Domain}
    (ad:M.IsDomainOf I θ A) (ct:M.mem c θ):
    ∃F G U,LCProxyCoding C w R A c P a b t u F G U∧GhPrograms Z w R c G P a b t u U:=by
  obtain ⟨F,cf⟩:=(ad c).mp ct
  obtain ⟨G,gc⟩:=vp_pair_norm_exists Z w R c F
  obtain ⟨U,uc,prog⟩:=vp_program_chart_exists Z w R c G P a b t u
  exact ⟨F,G,U,⟨cf,gc,uc⟩,prog⟩

include C in
theorem proxy_coding_unique {w R A c P a b t u F G U F' G' U':M.Domain}
    (af:M.IsSetFunction I A)
    (l:LCProxyCoding C w R A c P a b t u F G U)
    (r:LCProxyCoding C w R A c P a b t u F' G' U'):
    F=F'∧G=G'∧U=U':=by
  obtain rfl:=af.2 c F F' l.1 r.1
  obtain rfl:=vp_graph_eq_of_read Z l.2.1.1 r.2.1.1 (fun x i=>(l.2.1.2 x i).trans (r.2.1.2 x i).symm)
  exact ⟨rfl,rfl,vp_program_chart_unique Z l.2.2 r.2.2⟩

/-- A real query in the same stopped run makes an actual long proxy,
on a genuine GX-large set. No fresh reflection history is used. -/
theorem gx_long_proxy_large {w R θ Ar J Pack D A P a b t u c y Tfin z o:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (ct:M.mem c θ) (long:M.mem T.κ c) (yr:M.mem y R)
    (space:Fseq_space_d I w w Tfin)
    (deck:∀r,M.mem r R→∃s,M.mem s R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        Formula.satisfies (⟨fun i=>[r,H,k,D].get i,fun _=>D⟩:Env M 4) proxy_long_formula)):
    ∃B,M.MemberSubset B T.len∧LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B∧
      ∀i,M.mem i B→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        M.mem s.a s.c∧M.mem s.c T.κ∧
        ∃F G U,LCProxyCoding C w R A s.c P a b t u F G U∧
          M.IsSetFunctionFromTo I F R s.c∧M.IsSetSurjectiveOnto I F R s.c∧
          GhPrograms Z w R s.c G P a b t u U:=by
  obtain ⟨q,qr,read⟩:=deck y yr
  obtain ⟨r,rr,single⟩:=single_query Z real prod inj qr
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have truth:Formula.satisfies (⟨fun i=>[y,T.H,c,D].get i,fun _=>D⟩:Env M 4) proxy_long_formula:=
    (proxy_long_read C ..).mpr ⟨T.κ,long,T.clock⟩
  have rq:LCQuery (M:=M) T.Q T.H c r:=(T.query ..).mpr ⟨hx,ct,rr,(single ..).mpr
    ((T.base ..).mpr ⟨hx,ct,qr,(read _ _ hx ct).mpr truth⟩)⟩
  obtainₛ B,br:=⟪i∈T.len | ∃e c0 U,LCAt(T.H,i,e,c0,U)∧r∈U⟫
  have bs:M.MemberSubset B T.len:=fun i ib=>((br i).mp ib).1
  refine ⟨B,bs,gx_reflection_large C T real prod inj ct space rr rq bs (fun i ii e b U at' ru=>(br i).mpr ⟨ii,e,b,U,at',ru⟩),?_⟩
  intro i ib s
  have ii:=bs i ib
  obtain ⟨e,c0,U,at',ru⟩:=((br i).mp ib).2
  obtain ⟨_,_,ue⟩:=stamped_at_unique C T.hf.1 at' s.at'
  have qr':LCQuery (M:=M) T.B s.pre s.c q:=(single ..).mp ((T.query ..).mp ((s.query r).mp (ue ▸ ru)).2).2.2.2
  have rd:= (proxy_long_read C ..).mp ((read s.pre s.c (fixed_prefix_in C T ii s) s.cθ).mp ((T.base ..).mp qr').2.2.2)
  have ac: M.mem s.a s.c:=(proxy_long_clock C T.oθ s.aθ s.cθ s.clock).mp rd
  obtain ⟨F,G,V,pc,pg⟩:=proxy_coding_exists C (P:=P) (a:=a) (b:=b) (t:=t) (u:=u) ctx.ad s.cθ
  have ⟨ff,fs⟩:=ctx.rows s.c F pc.1 ⟨s.a,ac⟩
  exact ⟨ac,s.cκ,F,G,V,pc,ff,fs,pg⟩

#print axioms proxy_long_read
#print axioms proxy_long_clock
#print axioms proxy_coding_exists
#print axioms proxy_coding_unique
#print axioms gx_long_proxy_large
end UltimateL.RouteCol.LCFD
