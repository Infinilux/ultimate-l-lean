import ColumnLCFDConjClosure
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
structure FixedReflection (φ:UnarySchema 3) (D θ R w Ar J:M.Domain) where
  P : M.Domain
  X : M.Domain
  B : M.Domain
  Q : M.Domain
  F : M.Domain
  len : M.Domain
  κ : M.Domain
  H : M.Domain
  oθ : M.IsOrdinal θ
  lt : M.mem len θ
  kθ : M.mem κ θ
  recordSpace : ∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U
  hspace : ∀H,M.mem H X↔∃i,M.mem i θ∧M.IsSetFunctionFromTo I H i P
  base : ∀H c r,LCQuery (M:=M) B H c r↔M.mem H X∧M.mem c θ∧M.mem r R∧
    φ.denote (⟨fun i=>[H,c,D].get i,fun _=>D⟩:Env M 3) r
  query : ∀H c r,LCQuery (M:=M) Q H c r↔M.mem H X∧M.mem c θ∧M.mem r R∧
    LCAllTest (M:=M) w R Ar J B H c r
  recProof : M.IsRecursiveSequenceIn I (LCStampedStep (M:=M) Q R θ) F θ P
  restrict : M.IsRestrictionOf I H F len
  hf : M.IsSetFunctionFromTo I H len P
  clock : LCClockLeast (M:=M) H κ
  stage : ∀i,M.mem i len→Nonempty (StampedStage C Q θ R P F H len κ i)
  first : ∀i,M.mem i len→∃r,M.mem r R∧LCStampedFirst (M:=M) H i r
  reflect : ∀c,M.mem c θ→∀r,M.mem r R→LCQuery (M:=M) Q H c r→
    ∃i,M.mem i len∧∃s:StampedStage C Q θ R P F H len κ i,M.mem r s.U

include C in
theorem restrict_fn {F H θ P a:M.Domain} (oθ:M.IsOrdinal θ) (aθ:M.mem a θ)
    (ff:M.IsSetFunctionFromTo I F θ P) (hr:M.IsRestrictionOf I H F a):
    M.IsSetFunctionFromTo I H a P:=by
  refine ⟨⟨hr.1,fun i u v iu iv=>ff.1.2 i u v ((hr.2 i u).mp iu).2 ((hr.2 i v).mp iv).2⟩,?_,?_⟩
  · intro i
    constructor
    · intro ia
      obtain ⟨u,_,iu⟩:=ff.2.2 i (oθ.transitive a aθ i ia)
      exact ⟨u,(hr.2 i u).mpr ⟨ia,iu⟩⟩
    · rintro ⟨u,iu⟩
      exact ((hr.2 i u).mp iu).1
  · intro i ia
    obtain ⟨u,up,iu⟩:=ff.2.2 i (oθ.transitive a aθ i ia)
    exact ⟨u,up,(hr.2 i u).mpr ⟨ia,iu⟩⟩

theorem fixed_reflection_exists (φ:UnarySchema 3) (D:M.Domain)
    {θ R w Ar J:M.Domain} (hart:M.IsHartogsNumber I θ R)
    (reg:M.IsRegularCardinal I θ) (lim:∀x,M.mem x θ→∃y,M.mem y θ∧M.mem x y):
    Nonempty (FixedReflection C φ D θ R w Ar J):=by
  obtain ⟨P,space⟩:=record_space C θ R
  obtain ⟨X,xr⟩:=history_space Z θ P hart.1
  obtain ⟨B,_,_,br⟩:=base_table Z φ D θ R X
  obtain ⟨Q,_,_,qr⟩:=conjunction_table Z (w:=w) (P:=Ar) (J:=J) (B:=B) (R:=R) (θ:=θ) (X:=X)
  obtain ⟨F,rec,_⟩:=stamped_sequence C reg lim space (Q:=Q)
  obtain ⟨len,κ,H,lt,kθ,hr,clock,stage,first,reflect⟩:=stamped_reflection C hart rec space
  exact ⟨⟨P,X,B,Q,F,len,κ,H,hart.1,lt,kθ,space,xr,br,qr,rec,hr,
    restrict_fn C hart.1 lt rec.1.2 hr,clock,stage,first,reflect⟩⟩

include C in
theorem fixed_prefix_in {φ:UnarySchema 3} {D θ R w Ar J:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J) {i:M.Domain} (ii:M.mem i S.len)
    (s:StampedStage C S.Q θ R S.P S.F S.H S.len S.κ i):
    M.mem s.pre S.X:=by
  have iθ:=S.oθ.transitive S.len S.lt i ii
  exact (S.hspace s.pre).mpr ⟨i,iθ,restrict_fn C (S.oθ.mem S.lt) ii S.hf s.prev⟩

theorem fixed_semantic_reflection {φ:UnarySchema 3} {D θ R w Ar J c r:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J) (real:Baire_d I w R)
    (prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (cθ:M.mem c θ) (rr:M.mem r R)
    (truth:φ.denote (⟨fun i=>[S.H,c,D].get i,fun _=>D⟩:Env M 3) r):
    ∃i,M.mem i S.len∧∃s:StampedStage C S.Q θ R S.P S.F S.H S.len S.κ i,
      φ.denote (⟨fun j=>[s.pre,s.c,D].get j,fun _=>D⟩:Env M 3) r:=by
  obtain ⟨u,ur,eq⟩:=single_query Z real prod inj rr
  have hx: M.mem S.H S.X:=(S.hspace S.H).mpr ⟨S.len,S.lt,S.hf⟩
  have qc:LCQuery (M:=M) S.Q S.H c u:=(S.query ..).mpr ⟨hx,cθ,ur,
    (eq S.B S.H c).mpr ((S.base ..).mpr ⟨hx,cθ,rr,truth⟩)⟩
  obtain ⟨i,ii,s,us⟩:=S.reflect c cθ u ur qc
  have uq:LCQuery (M:=M) S.Q s.pre s.c u:=((s.query u).mp us).2
  have t:=((S.query ..).mp uq).2.2.2
  exact ⟨i,ii,s,((S.base ..).mp ((eq S.B s.pre s.c).mp t)).2.2.2⟩

#print axioms fixed_reflection_exists
#print axioms fixed_semantic_reflection
end UltimateL.RouteCol.LCFD
