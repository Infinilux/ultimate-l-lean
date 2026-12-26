import ColumnLCFDGXRankedTarget
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCGXScopedCover / lcGXScopedCover_m (D H e) in M using C,Z,I,Z.1 :=
  ⟪∃w R θ A P a b t u extra δ F G U,
    LCProgramPacket(D,w,R,θ,A,P,a,b,t,u,extra)∧δ∈θ∧LCScopedCoding(w,R,A,H,δ,P,a,b,t,u,F,G,U)∧
      ∀i∈δ,GhMeets(R,G,U,e,i)⟫
noncomputable def gx_cover_formula:Formula 1 4:=lcGXScopedCover_m (.bound 3) (.bound 1) (.bound 0)
theorem gx_cover_closed:gx_cover_formula.FreeClosed:=lcGXScopedCover_m_freeClosed _ _ _ rfl rfl rfl

include C in
theorem gx_scoped_cover_read {D w R θ A P a b t u extra H c e:M.Domain}
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra):
    Formula.satisfies (⟨fun i=>[e,H,c,D].get i,fun _=>D⟩:Env M 4) gx_cover_formula↔
      ∃δ F G U,M.mem δ θ∧LCScopedCoding C w R A H δ P a b t u F G U∧
        ∀i,M.mem i δ→GhMeets (M:=M) R G U e i:=by
  have rd:Formula.satisfies (⟨fun i=>[e,H,c,D].get i,fun _=>D⟩:Env M 4) gx_cover_formula↔LCGXScopedCover C D H e:=by
    simp only [gx_cover_formula,lcGXScopedCover_sat_l C];rfl
  refine rd.trans ⟨?_,?_⟩
  · rintro ⟨w',R',θ',A',P',a',b',t',u',extra',δ,F,G,U,pack',dt,sc,hits⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pack'
    exact ⟨δ,F,G,U,dt,sc,hits⟩
  · rintro ⟨δ,F,G,U,dt,sc,hits⟩
    exact ⟨w,R,θ,A,P,a,b,t,u,extra,δ,F,G,U,pack,dt,sc,hits⟩

theorem gx_whole_conjunction {φ:UnarySchema 3} {D θ R w Ar J r s:M.Domain}
    (T:FixedReflection C φ D θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (rr:M.mem r R) (sr:M.mem s R):
    ∃u,M.mem u R∧∀H c,M.mem H T.X→M.mem c θ→
      (LCQuery (M:=M) T.Q H c u↔LCQuery (M:=M) T.Q H c r∧LCQuery (M:=M) T.Q H c s):=by
  obtain ⟨u,ur,read⟩:=binary_query_conjunction Z real prod inj rr sr
  refine ⟨u,ur,fun H c hx ct=>⟨?_,?_⟩⟩
  · intro uq
    have ⟨r',s'⟩:=(read ..).mp ((T.query ..).mp uq).2.2.2
    exact ⟨(T.query ..).mpr ⟨hx,ct,rr,r'⟩,(T.query ..).mpr ⟨hx,ct,sr,s'⟩⟩
  · rintro ⟨rq,sq⟩
    exact (T.query ..).mpr ⟨hx,ct,ur,(read ..).mpr ⟨((T.query ..).mp rq).2.2.2,((T.query ..).mp sq).2.2.2⟩⟩

/-- A single actual legal query forces the local interpreter of e to
hit every reflected rank and the local clock to exceed the original
length γ, using the same coherent prefix norm. -/
theorem gx_ranked_coverage_query {w R θ A P a b t u extra D Pack Ar J c γ e F G U:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (ct:M.mem c θ) (γκ:M.mem γ T.κ) (er:M.mem e R)
    (sc:LCScopedCoding C w R A T.H T.κ P a b t u F G U)
    (hits:∀i,M.mem i T.κ→GhMeets (M:=M) R G U e i)
    (deck:∀r,M.mem r R→∃s,M.mem s R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        Formula.satisfies (⟨fun i=>[r,H,k,D].get i,fun _=>D⟩:Env M 4) gx_cover_formula))
    (tail:∀y,M.mem y R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        Formula.satisfies (⟨fun i=>[y,H,k,D].get i,fun _=>D⟩:Env M 4) clock_named_formula)):
    ∃d,M.mem d R∧LCQuery (M:=M) T.Q T.H c d∧
      ∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,M.mem d s.U→
        M.mem γ s.a∧∃F' G' U',LCScopedCoding C w R A s.pre s.a P a b t u F' G' U'∧
          ∀j,M.mem j s.a→GhMeets (M:=M) R G' U' e j:=by
  obtain ⟨r,rr,rq,tailRead⟩:=gx_clock_tail_query C T real prod inj ctx pack ct γκ tail
  obtain ⟨q,qr,read⟩:=deck e er
  obtain ⟨s,sr,single⟩:=single_query Z real prod inj qr
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have sq:LCQuery (M:=M) T.Q T.H c s:=(T.query ..).mpr ⟨hx,ct,sr,(single ..).mpr
    ((T.base ..).mpr ⟨hx,ct,qr,(read _ _ hx ct).mpr ((gx_scoped_cover_read C pack).mpr ⟨T.κ,F,G,U,T.kθ,sc,hits⟩)⟩)⟩
  obtain ⟨d,dr,conj⟩:=gx_whole_conjunction C T real prod inj rr sr
  refine ⟨d,dr,(conj _ _ hx ct).mpr ⟨rq,sq⟩,?_⟩
  intro i ii stage du
  have hp:=fixed_prefix_in C T ii stage
  have ⟨rq',sq'⟩:=(conj _ _ hp stage.cθ).mp ((stage.query d).mp du).2
  have gam: M.mem γ stage.a:=(tailRead i ii stage).mp ((stage.query r).mpr ⟨rr,rq'⟩)
  have atom:LCQuery (M:=M) T.B stage.pre stage.c q:=(single ..).mp ((T.query ..).mp sq').2.2.2
  obtain ⟨δ,F',G',U',dt,small,hits'⟩:=(gx_scoped_cover_read C pack).mp ((read _ _ hp stage.cθ).mp
    ((T.base ..).mp atom).2.2.2)
  obtain rfl:=clock_compare C T.oθ dt stage.aθ small.1 stage.clock
  exact ⟨gam,F',G',U',small,hits'⟩

#print axioms gx_ranked_coverage_query
end UltimateL.RouteCol.LCFD
