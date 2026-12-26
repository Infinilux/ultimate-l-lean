import UltimateL_WoodinGHNormNamedOmegaStock

/-! One genuine stock in a Jensen successor for all omega-traces whose
values are covered by one member of an arbitrary, not necessarily
real-nameable, family of real-name charts. The traces and the DC choices
need only exist in the ambient model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1900000

set_predicate GhNormChartCovers / ghNormChartCovers_m (w R A G h) in M :=
  ⟪(∀ r ∈ R, ∀ x ∈ A, ∀ y ∈ A, rd_entry0_sat_l(r,x,G) → rd_entry0_sat_l(r,y,G) → GhNormObjEq(x,y)) ∧
    ∀ n ∈ w, ∀ y ∈ A, rd_entry0_sat_l(n,y,h) → ∃ r ∈ R, rd_entry0_sat_l(r,y,G)⟫

theorem gh_norm_chart_covers_delta {n} (w R A G h : Term n) : (ghNormChartCovers_m w R A G h).IsDelta0 :=
  .conj (.forallMem _ <| .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (gh_norm_obj_eq_delta ..))
    (.forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))

private set_predicate ChartData / chartData_m (w R f g A C p k) in M :=
  ⟪∃ G ∈ C, ∃ c ∈ R, kpair0_sat_l(k,G,c) ∧ GhNormOmegaNameRow(w,R,f,g,A,G,c,p)⟫

private set_predicate FamilyTrace / familyTrace_m (w R A C h) in M :=
  ⟪fn0_sat_l(w,A,h) ∧ ∃ G ∈ C, GhNormChartCovers(w,R,A,G,h)⟫

theorem gh_norm_trace_name {w R f g A G h : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (dc : Dc_d J w) (cv : GhNormChartCovers (M:=M) w R A G h) (fn : M.IsSetFunctionFromTo J h w A) :
    ∃ c,M.mem c R ∧ ∀p,M.mem p h ↔ GhNormOmegaNameRow (M:=M) w R f g A G c p := by
  obtainₛ B,join := ⟪w ∪ R⟫
  obtainₛ Q,_rel,read := ⟪n,r ∈ B | ∃y∈A,rd_entry0_sat_l(n,y,h) ∧ rd_entry0_sat_l(r,y,G)⟫ using J
  have total n (nw : M.mem n w) : ∃r,M.mem r R ∧ Rd_entry_d n r Q := by
    obtain ⟨y,ya,ny⟩ := fn.2.2 n nw
    obtain ⟨r,rr,ry⟩ := cv.2 n nw y ya ny
    exact ⟨r,rr,(read n r).mpr ⟨(join n).mpr (.inl nw),(join r).mpr (.inr rr),y,ya,ny,ry⟩⟩
  obtain ⟨S,sn,all⟩ := dc_uniformize_l Z real.1 dc total
  obtain ⟨c,cr,code⟩ := gh_ln_matrix Z real idx (fn0_function_l K sn)
  refine ⟨c,cr,fun p=>⟨?_,?_⟩⟩
  · intro ph
    obtain ⟨n,y,pc⟩ := fn.1.1 p ph
    have ny : Rd_entry_d n y h := ⟨p,pc,ph⟩
    have nw := fn.input_mem_of_pairMember ny
    obtain ⟨r,rr,nr⟩ := sn.2.1 n nw
    obtain ⟨_,_,v,_,nv,rv⟩ := (read n r).mp (all n r nr)
    exact ⟨n,nw,y,fn.output_mem_of_pairMember ny,pc,r,rr,code n r nr,fn.1.2 _ _ _ nv ny ▸ rv⟩
  · rintro ⟨n,nw,y,ya,pc,r,rr,rc,ry⟩
    obtain ⟨s,sr,ns⟩ := sn.2.1 n nw
    obtain rfl := gh_ln_payload_unique Z real sr rr (code n s ns) rc
    obtain ⟨_,_,v,va,nv,sv⟩ := (read n s).mp (all n s ns)
    obtain rfl := (gh_norm_obj_eq Z).mp (cv.1 s sr v va y ya sv ry)
    obtain ⟨p',pc',m⟩ := nv
    exact kpair_unique_l M Z.1 pc' pc ▸ m

theorem gh_norm_successor_chart_omega_stock {w R f g V U A C : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (tv : M.TransitiveSet V)
    (step : Jh_step_d V U) (ru : M.mem R U) (au : M.mem A U) (cu : M.mem C U) :
    ∃ B, M.mem B U ∧ ∀h,M.mem h B ↔ M.IsSetFunctionFromTo J h w A ∧ ∃G,M.mem G C ∧ GhNormChartCovers (M:=M) w R A G h := by
  have tr := jh_step_transitive_l K₁ tv step
  have rud := (jh_step_spec_l K₁ step).1
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have fu := tr R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gu := tr R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨P,pu,prod⟩ := gh_club_product Z rud wu au
  obtain ⟨D,du,keys⟩ := gh_club_product Z rud cu ru
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ chartData_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (gh_norm_omega_name_row_delta ..))) }
  let ρ : Env M 6 := ⟨fun j=>[w,R,f,g,A,C].get j,fun _=>w⟩
  obtain ⟨D',d'u,shelf⟩ := gh_norm_successor_row_shelf Z tv step pu du φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases fu (Fin.cases gu (Fin.cases au (Fin.cases cu fun j=>j.elim0))))))
  have cover h (fn : M.IsSetFunctionFromTo J h w A) (G) (gc : M.mem G C) (cv : GhNormChartCovers (M:=M) w R A G h) : M.mem h D' := by
    obtain ⟨c,cr,addr⟩ := gh_norm_trace_name Z real idx dc cv fn
    obtain ⟨k,pc⟩ := J.total G c
    obtain ⟨a,ad,sub,read⟩ := shelf k ((keys k).mpr ⟨G,gc,c,cr,pc⟩)
    have eq : a=h := by
      apply Z.1.eq_of_same_members
      intro p
      have law (pp : M.mem p P) : M.mem p a ↔ ChartData (M:=M) w R f g A C p k := by
        rw [read p pp];simp only [φ,schema_eval,chartData_sat_l Z.1];rfl
      constructor
      · intro pa
        obtain ⟨G',_,c',_,pc',row⟩ := (law (sub p pa)).mp pa
        obtain ⟨rfl,rfl⟩ := J.injective pc pc'
        exact (addr p).mpr row
      · intro ph
        obtain ⟨n,y,kp⟩ := fn.1.1 p ph
        have ny : Rd_entry_d n y h := ⟨p,kp,ph⟩
        exact (law ((prod p).mpr ⟨n,fn.input_mem_of_pairMember ny,y,fn.output_mem_of_pairMember ny,kp⟩)).mpr
          ⟨G,gc,c,cr,pc,(addr p).mp ph⟩
    exact eq ▸ ad
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ familyTrace_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ .conj (fn0_delta_l ..) (.existsMem _ (gh_norm_chart_covers_delta ..)) }
  let η : Env M 4 := ⟨fun j=>[w,R,A,C].get j,fun _=>w⟩
  obtain ⟨B,bu,filter⟩ := gh_norm_successor_separation Z tv step d'u ψ η
    (Fin.cases wu (Fin.cases ru (Fin.cases au (Fin.cases cu fun j=>j.elim0))))
  refine ⟨B,bu,fun h=>?_⟩
  have law : M.mem h B ↔ M.mem h D' ∧ Fn0_d w A h ∧ ∃G,M.mem G C ∧ GhNormChartCovers (M:=M) w R A G h := by
    rw [filter];simp only [ψ,schema_eval,familyTrace_sat_l Z.1];rfl
  exact law.trans ⟨fun t=>⟨fn0_function_l K t.2.1,t.2.2⟩,fun ⟨fn,G,gc,cv⟩=>⟨cover h fn G gc cv,fn0_of_function_l K fn,G,gc,cv⟩⟩

#print axioms gh_norm_trace_name
#print axioms gh_norm_successor_chart_omega_stock
end UltimateL.Intro.RankMarker
