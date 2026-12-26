import ColumnLCFDTailGrid
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

structure GridTables (D H h Good eη e X B P Q:M.Domain):Prop where
  bsub : M.MemberSubset B X
  xr : ∀p,M.mem p X↔∃Past Q',LCGridRow C D H h Good eη e p Past Q'
  br : ∀p,M.mem p B↔M.mem p X∧LCGridBoundary (M:=M) h p
  read : ∀p Past Q',LCGridRow C D H h Good eη e p Past Q'↔Rd_entry_d p Past P∧Rd_entry_d p Q' Q

include C in
theorem grid_row_typed {φ:UnarySchema 3} {Pack θ R w Ar J D h Good eη e p P Q Product:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (sub:M.MemberSubset Good T.κ) (prod:M.IsCartesianProduct I Product T.κ T.κ)
    (row:LCGridRow C D T.H h Good eη e p P Q):M.mem p Product:=by
  obtain ⟨a,α,j,c,g,η,pre,pair,ag,prior,restr,ga,er,ae,ge,past,fib⟩:=row
  have jj:=proxy_prior_index C T prior
  obtain ⟨s⟩:=T.stage j jj
  have ak:=sub a ag
  obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T jj s (T.oθ.transitive T.κ T.kθ a ak)).mp prior
  have ηκ:M.mem η T.κ:= (proxy_eta_bound C er).elim (fun eq=>eq.symm ▸ s.cκ)
    (fun ec=>(T.oθ.mem T.kθ).transitive s.c s.cκ η ec)
  exact (prod p).mpr ⟨s.a,ak,α,(T.oθ.mem T.kθ).transitive η ηκ α ae,pair⟩

/-- Actual pair-indexed tail tables, each value uniquely determined
    by its named old clock and its proxy rank. -/
theorem tail_grid_tables {φ:UnarySchema 3} {Pack θ R w Ar J D D0 ext A Resp a b t u extra h Good eη e Clock:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A Resp a b t u extra)
    (sub:M.MemberSubset Good T.κ) (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock):
    ∃Product Power X B P Q,M.IsCartesianProduct I Product T.κ T.κ∧M.IsPowerSetOf Power R∧M.MemberSubset X Product∧
      M.IsSetFunctionFromTo I P X Power∧M.IsSetFunctionFromTo I Q X Power∧GridTables C D T.H h Good eη e X B P Q:=by
  obtain ⟨Product,prod⟩:=ZF.exists_cartesianProduct Z I T.κ T.κ
  obtain ⟨Power,pow⟩:=ZF.exists_powerSet Z R
  obtainₛ X,xr:=⟪p∈Product | ∃Pa Q,LCGridRow(D,T.H,h,Good,eη,e,p,Pa,Q)⟫
  have xRead p:M.mem p X↔∃Pa Q,LCGridRow C D T.H h Good eη e p Pa Q:=
    (xr p).trans ⟨And.right,fun ⟨Pa,Q,row⟩=>⟨grid_row_typed C T sub prod row,Pa,Q,row⟩⟩
  obtainₛ B,br:=⟪p∈X | LCGridBoundary(h,p)⟫
  have psub p Pa Q (row:LCGridRow C D T.H h Good eη e p Pa Q):M.MemberSubset Pa R:=by
    obtain ⟨a,α,j,c,g,η,pre,pair,ag,prior,restr,ga,er,ae,ge,past,fib⟩:=row
    obtain ⟨Pa',past',sub⟩:=proxy_past_set_exists C (H:=pre) (h:=h) (Good:=Good) (eη:=eη) (e:=e) pad pkt
    have eq:=Z.1.eq_of_same_members _ _ fun r=>(past r).trans (past' r).symm
    exact eq.symm ▸ sub
  have qsub p Pa Q (row:LCGridRow C D T.H h Good eη e p Pa Q):M.MemberSubset Q R:=by
    obtain ⟨a,α,j,c,g,η,pre,pair,ag,prior,restr,ga,er,ae,ge,past,fib⟩:=row
    exact fun r rq=>proxy_fibre_typed C pad pkt ((fib r).mp rq)
  obtainₛ (point) P,pf,pr:=⟪p∈X ↦ Pa∈Power | ∃Q,LCGridRow(D,T.H,h,Good,eη,e,p,Pa,Q)⟫ using I
  case unique =>
    intro p px Pa Pa' h h'
    obtain ⟨Q,row⟩:=h
    obtain ⟨Q',row'⟩:=h'
    exact (grid_row_unique C T sub cf cs row row').1
  case bound =>
    intro p Pa px h
    obtain ⟨Q,row⟩:=h
    exact (pow Pa).mpr (psub p Pa Q row)
  obtainₛ (point) Q,qf,qr:=⟪p∈X ↦ Q∈Power | ∃Pa,LCGridRow(D,T.H,h,Good,eη,e,p,Pa,Q)⟫ using I
  case value =>
    intro p px
    obtain ⟨Pa,Q,row⟩:=(xRead p).mp px
    refine ⟨Q,(pow Q).mpr (qsub p Pa Q row),⟨Pa,row⟩,?_⟩
    rintro Q' ⟨Pa',row'⟩
    exact (grid_row_unique C T sub cf cs row row').2
  refine ⟨Product,Power,X,B,P,Q,prod,pow,fun p px=>((xr p).mp px).1,pf,qf,
    ⟨fun p pb=>((br p).mp pb).1,xRead,br,fun p Pa Q'=>⟨?_,?_⟩⟩⟩
  · intro row
    have px:=(xRead p).mpr ⟨Pa,Q',row⟩
    exact ⟨(pr p Pa).mpr ⟨px,Q',row⟩,(qr p Q').mpr ⟨px,Pa,row⟩⟩
  · rintro ⟨pp,pq⟩
    obtain ⟨_,other,row⟩:=(pr p Pa).mp pp
    obtain ⟨_,other',row'⟩:=(qr p Q').mp pq
    obtain ⟨_,rfl⟩:=grid_row_unique C T sub cf cs row row'
    exact row

#print axioms grid_row_typed
#print axioms tail_grid_tables
end UltimateL.RouteCol.LCFD
