import ColumnLCFDGXHODRankedMeasure
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {L:Structure.{0}} (C:L.Models ZFC)
local_alias "ZL" => ZFC.models_zf_l C
local_alias "IL" => kp_pair_l (ZF.modelsKP ZL)

set_predicate LCClockValue / lcClockValue_m (H i a) in L :=
  ⟪∃L,VpGrowRestriction(L,H,i)∧LCClockLeast(L,a)⟫
set_predicate LCClockFunction / lcClockFunction_m (H len κ F) in L using C,ZL,IL,ZL.1 :=
  ⟪Fn0_d(len,κ,F)∧∀i∈len,∀a,rd_entry0_sat_l(i,a,F)→LCClockValue(H,i,a)⟫

include C in
theorem restriction_same {H A B i:L.Domain}
    (ar:L.IsRestrictionOf IL A H i) (br:L.IsRestrictionOf IL B H i):A=B:=by
  apply ZL.1.eq_of_same_members
  intro z
  constructor
  · intro za
    obtain ⟨j,u,pair⟩:=ar.1 z za
    obtain ⟨z',pair',zb⟩:=(br.2 j u).mpr ((ar.2 j u).mp ⟨z,pair,za⟩)
    exact kpair_unique_l L ZL.1 pair' pair ▸ zb
  · intro zb
    obtain ⟨j,u,pair⟩:=br.1 z zb
    obtain ⟨z',pair',za⟩:=(ar.2 j u).mpr ((br.2 j u).mp ⟨z,pair,zb⟩)
    exact kpair_unique_l L ZL.1 pair' pair ▸ za

include C in
theorem stage_clock_increasing {φ:UnarySchema 3} {D θ R w Ar J i j:L.Domain}
    (T:FixedReflection C φ D θ R w Ar J)
    (ij:L.mem i j) (_ii:L.mem i T.len) (_jj:L.mem j T.len)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (t:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j):
    L.mem s.a t.a:=by
  obtain ⟨r,ir,record⟩:=s.at'
  have at':LCRecordEnd (M:=L) t.pre i s.e:=
    ⟨r,s.c,s.U,(t.prev.2 i r).mpr ⟨ij,ir⟩,record⟩
  exact t.clock.1 i s.e at' s.a (ordinal_advance_members C T.oθ s.aθ s.cθ s.advance).1

theorem clock_function_exists {φ:UnarySchema 3} {D θ R w Ar J:L.Domain}
    (T:FixedReflection C φ D θ R w Ar J):
    ∃F,LCClockFunction (L:=L) T.H T.len T.κ F∧L.IsSetInjectionFromTo IL F T.len T.κ∧
      (∀F',LCClockFunction (L:=L) T.H T.len T.κ F'→F'=F):=by
  let H:=T.H
  let len:=T.len
  let κ:=T.κ
  obtainₛ (point) F,ff,fr:=⟪i∈len ↦ a∈κ | LCClockValue(H,i,a)∧a∈κ⟫ using IL
  case total =>
    intro i ii
    obtain ⟨s⟩:=T.stage i ii
    exact ⟨s.a,⟨s.pre,s.prev,s.clock⟩,s.aκ⟩
  case unique =>
    intro i ii a b ha hb
    obtain ⟨⟨L',lr,clk⟩,ak⟩:=ha
    obtain ⟨⟨L'',lr',clk'⟩,bk⟩:=hb
    obtain rfl:=restriction_same C lr lr'
    exact clock_compare C T.oθ (T.oθ.transitive T.κ T.kθ a ak) (T.oθ.transitive T.κ T.kθ b bk) clk clk'
  have unique i a (ia:Rd_entry_d i a F) (ii:L.mem i T.len)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i):a=s.a:=by
    obtain ⟨_,⟨L',lr,clk⟩,ak⟩:=(fr i a).mp ia
    obtain rfl:=restriction_same C s.prev lr
    exact clock_compare C T.oθ (T.oθ.transitive T.κ T.kθ a ak) s.aθ clk s.clock
  refine ⟨F,⟨fn0_of_function_l (ZF.modelsKP ZL) ff,fun i ii a ia=>((fr i a).mp ia).2.1⟩,⟨ff,?_⟩,?_⟩
  · intro i j a ia ja
    have ii:=ff.input_mem_of_pairMember ia
    have jj:=ff.input_mem_of_pairMember ja
    obtain ⟨s⟩:=T.stage i ii
    obtain ⟨t⟩:=T.stage j jj
    have eq:s.a=t.a:=(unique i a ia ii s).symm.trans (unique j a ja jj t)
    rcases (T.oθ.mem T.lt).wellOrder.linear.compare i ii j jj with e|ij|ji
    · exact ZL.1.eq_of_same_members _ _ e
    · exact (KP.mem_irrefl_d (ZF.modelsKP ZL) t.a (eq ▸ stage_clock_increasing C T ij ii jj s t)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP ZL) s.a (eq.symm ▸ stage_clock_increasing C T ji jj ii t s)).elim
  · intro F' spec
    apply spec.1.ext_l ZL.1 (fn0_of_function_l (ZF.modelsKP ZL) ff)
    intro i ii
    obtain ⟨a,ak,ia⟩:=(fn0_function_l (ZF.modelsKP ZL) spec.1).2.2 i ii
    obtain ⟨s⟩:=T.stage i ii
    obtain ⟨L',lr,clk⟩:=spec.2 i ii a ia
    obtain rfl:=restriction_same C s.prev lr
    obtain rfl:=clock_compare C T.oθ (T.oθ.transitive T.κ T.kθ a ak) s.aθ clk s.clock
    exact ⟨s.a,ia,(fr i s.a).mpr ⟨ii,⟨s.pre,s.prev,s.clock⟩,s.aκ⟩⟩

variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
theorem local_clock_injection_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (φ:UnarySchema 3) {D θ B v Ar J:(hb_model_l Z q).Domain}
    (T:FixedReflection (hb_model_zfc_l Z q) φ D θ B v Ar J)
    (ho:Ob_d p T.H.val) (lo:Ob_d p T.len.val) (ko:Ob_d p T.κ.val):
    ∃F:(hb_model_l Z q).Domain,(hb_model_l Z q).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F T.len T.κ∧
      Ob_d p F.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨F,fr,fi,uniq⟩:=clock_function_exists C T
  let ψ:UnarySchema 3:=⟨closedₛ lcClockFunction_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ:Env N 3:=⟨fun i=>[T.H,T.len,T.κ].get i,fun _=>v⟩
  refine ⟨F,fi,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ (Fin.cases ho (Fin.cases lo (Fin.cases ko (fun i=>i.elim0)))) F
  intro F'
  have read:ψ.denote ρ F'↔LCClockFunction (L:=N) T.H T.len T.κ F':=by
    simp only [ψ,ρ,schema_eval,lcClockFunction_sat_l C];rfl
  exact read.trans ⟨uniq F',fun eq=>eq.symm ▸ fr⟩

#print axioms stage_clock_increasing
#print axioms clock_function_exists
#print axioms local_clock_injection_od
end UltimateL.RouteCol.LCFD
