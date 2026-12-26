import ColumnLCFDGXCountable
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCClockNamed / lcClockNamed_m (D H y) in M using C,Z,I,Z.1 :=
  ⟪∃w R θ A P a b t u extra,
    LCProgramPacket(D,w,R,θ,A,P,a,b,t,u,extra)∧∃i,LCCoherentRead(w,R,A,H,y,i)⟫

noncomputable def clock_named_formula:Formula 1 4:=lcClockNamed_m (.bound 3) (.bound 1) (.bound 0)
theorem clock_named_closed:clock_named_formula.FreeClosed:=lcClockNamed_m_freeClosed _ _ _ rfl rfl rfl

include C in
theorem clock_named_read {D w R θ A P a b t u extra H c y:M.Domain}
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra):
    Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env M 4) clock_named_formula↔
      ∃i,LCCoherentRead C w R A H y i:=by
  have read:Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env M 4) clock_named_formula↔
      LCClockNamed C D H y:=by
    simp only [clock_named_formula,lcClockNamed_sat_l C];rfl
  refine read.trans ⟨?_,fun h=>⟨w,R,θ,A,P,a,b,t,u,extra,pack,h⟩⟩
  rintro ⟨w',R',θ',A',P',a',b',t',u',extra',p',i,rd⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack p'
  exact ⟨i,rd⟩

/-- Every actual global clock ordinal has a literal query whose appearance
in a stage is equivalent to that stage's previous clock exceeding it.
This rules out bounded reflection and vacuous finite stopping. -/
theorem gx_clock_tail_query {w R θ A P a b t u extra D Pack Ar J c α:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (ct:M.mem c θ) (ak:M.mem α T.κ)
    (deck:∀y,M.mem y R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        Formula.satisfies (⟨fun i=>[y,H,k,D].get i,fun _=>D⟩:Env M 4) clock_named_formula)):
    ∃r,M.mem r R∧LCQuery (M:=M) T.Q T.H c r∧
      ∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        (M.mem r s.U↔M.mem α s.a):=by
  obtain ⟨y,yr,yn⟩:=coherent_read_onto C ctx real ak
  obtain ⟨q,qr,read⟩:=deck y yr
  obtain ⟨r,rr,single⟩:=single_query Z real prod inj qr
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have truth:Formula.satisfies (⟨fun i=>[y,T.H,c,D].get i,fun _=>D⟩:Env M 4) clock_named_formula:=
    (clock_named_read C pack).mpr ⟨α,yn⟩
  refine ⟨r,rr,(T.query ..).mpr ⟨hx,ct,rr,(single ..).mpr
    ((T.base ..).mpr ⟨hx,ct,qr,(read _ _ hx ct).mpr truth⟩)⟩,?_⟩
  intro i ii s
  have hp:=fixed_prefix_in C T ii s
  have equiv:LCQuery (M:=M) T.Q s.pre s.c r↔
      ∃j,LCCoherentRead C w R A s.pre y j:=by
    refine ⟨fun rq=>?_,fun h=>?_⟩
    · have aq:LCQuery (M:=M) T.B s.pre s.c q:=(single ..).mp ((T.query ..).mp rq).2.2.2
      exact (clock_named_read C pack).mp ((read _ _ hp s.cθ).mp ((T.base ..).mp aq).2.2.2)
    · exact (T.query ..).mpr ⟨hp,s.cθ,rr,(single ..).mpr
        ((T.base ..).mpr ⟨hp,s.cθ,qr,(read _ _ hp s.cθ).mpr ((clock_named_read C pack).mpr h)⟩)⟩
  refine (s.query r).trans ((and_iff_right rr).trans (equiv.trans ⟨?_,?_⟩))
  · rintro ⟨j,rd⟩
    obtain ⟨glob,ja⟩:=(coherent_read_restrict C ctx ii s.aθ s.prev s.clock).mp rd
    exact (coherent_read_unique C ctx real glob yn) ▸ ja
  · intro aa
    exact ⟨α,(coherent_read_restrict C ctx ii s.aθ s.prev s.clock).mpr ⟨yn,aa⟩⟩

#print axioms gx_clock_tail_query
end UltimateL.RouteCol.LCFD
