import UltimateL_WoodinGHNormSuccessorSeparation
import UltimateL_WoodinGHPackAll

/-! All bounded candidate decoding graphs for all inputs in X are a
single native set in a genuine successor, even though that successor
need not satisfy Replacement or Power Set. Invalid codes simply have
a candidate subset, not necessarily a function. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1300000

include Z in
theorem gh_norm_successor_row_shelf {V U P X : M.Domain} (tv : M.TransitiveSet V)
    (step : Jh_step_d V U) (pu : M.mem P U) (xu : M.mem X U)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (params : ∀ i, M.mem (ρ.bound i) U) :
    ∃ D, M.mem D U ∧ ∀ k, M.mem k X → ∃ h, M.mem h D ∧ M.MemberSubset h P ∧
      ∀ p,M.mem p P → (M.mem p h ↔ φ.toBinarySchema.denote ρ p k) := by
  have rud := (jh_step_spec_l K₁ step).1
  obtain ⟨L,lu,read⟩ := gh_norm_successor_binary Z tv step pu xu φ ρ params
  obtain ⟨PX,pxu,prod⟩ := gh_club_product Z rud pu xu
  obtain ⟨B,bu,miss⟩ := rud.exists_l K .diff pxu lu lu
  obtain ⟨C,cu,good⟩ := rud.exists_l K .diff pxu bu bu
  have meets t : M.mem t C ↔ M.mem t PX ∧ M.mem t L := by
    constructor
    · intro tc
      have h := (good t).mp tc
      exact ⟨h.1,Classical.byContradiction fun no=>h.2 ((miss t).mpr ⟨h.1,no⟩)⟩
    · rintro ⟨tp,tl⟩
      exact (good t).mpr ⟨tp,fun tb=>((miss t).mp tb).2 tl⟩
  have exactEdge p k : Rd_entry_d p k C ↔ M.mem p P ∧ M.mem k X ∧ φ.toBinarySchema.denote ρ p k := by
    constructor
    · rintro ⟨t,pc,tc⟩
      obtain ⟨tp,tl⟩ := (meets t).mp tc
      obtain ⟨z,zp,b,bx,pc'⟩ := (prod t).mp tp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pc'
      exact ⟨zp,bx,(read p k zp bx).mp ⟨t,pc,tl⟩⟩
    · rintro ⟨pp,kx,val⟩
      obtain ⟨t,pc,tl⟩ := (read p k pp kx).mpr val
      exact ⟨t,pc,(meets t).mpr ⟨(prod t).mpr ⟨p,pp,k,kx,pc⟩,tl⟩⟩
  obtain ⟨D,du,rows⟩ := rud.exists_l K .fibers cu xu cu
  refine ⟨D,du,fun k kx=>?_⟩
  obtain ⟨h,faith⟩ := rd_fun_exists_l K .fiber C k C
  refine ⟨h,(rows h).mpr ⟨k,kx,faith⟩,fun p ph=>((exactEdge p k).mp ((faith p).mp ph)).1,fun p pp=>?_⟩
  exact (faith p).trans ((exactEdge p k).trans ⟨fun l=>l.2.2,fun h=>⟨pp,kx,h⟩⟩)

set_predicate GhNormAssignmentShelf / ghNormAssignmentShelf_m (w X f g o d P L D) in M :=
  ⟪(∀ n ∈ w, ∀ y ∈ X, ∃ p ∈ P, kpair0_sat_l(p,n,y)) ∧
    (∀ p ∈ P, ∃ n ∈ w, ∃ y ∈ X,kpair0_sat_l(p,n,y)) ∧
    (∀ k ∈ X, ∃ h ∈ L, h ⊆ P ∧ ∀ p ∈ P, p ∈ h ↔ GhPackRead(w,X,k,p)) ∧
     ∀ k ∈ X, ∃ h ∈ D, h ⊆ P ∧ ∀ p ∈ P,p ∈ h ↔ GhPackValue(w,X,f,g,o,d,k,p)⟫

theorem gh_norm_assignment_shelf_delta {n} (w X f g o d P L D : Term n) :
    (ghNormAssignmentShelf_m w X f g o d P L D).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.conj (.forallMem _ (.existsMem _ (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (gh_pack_read_delta ..))))))
           (.forallMem _ (.existsMem _ (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (gh_pack_value_delta ..))))))))

include Z in
theorem gh_norm_assignment_shelf_exists {V U w X f g o d : M.Domain} (tv : M.TransitiveSet V)
    (step : Jh_step_d V U) (wu : M.mem w U) (xu : M.mem X U)
    (fu : M.mem f U) (gu : M.mem g U) (ou : M.mem o U) (du : M.mem d U) :
    ∃ P L D,M.mem P U ∧ M.mem L U ∧ M.mem D U ∧ GhNormAssignmentShelf (M:=M) w X f g o d P L D := by
  obtain ⟨P,pu,prod⟩ := gh_club_product Z (jh_step_spec_l K₁ step).1 wu xu
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ ghPackRead_m (.bound 2) (.bound 3) .newest (.bound 1)
    delta0 := deltaₛ gh_pack_read_delta .. }
  let ρ : Env M 2 := ⟨fun i=>[w,X].get i,fun _=>w⟩
  obtain ⟨L,lu,lo⟩ := gh_norm_successor_row_shelf Z tv step pu xu φ ρ
    (Fin.cases wu (Fin.cases xu (fun i=>i.elim0)))
  let ψ : Delta0BinarySchema 6 := {
    code := closedₛ ghPackValue_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest (.bound 1)
    delta0 := deltaₛ gh_pack_value_delta .. }
  let η : Env M 6 := ⟨fun i=>[w,X,f,g,o,d].get i,fun _=>w⟩
  obtain ⟨D,dd,hi⟩ := gh_norm_successor_row_shelf Z tv step pu xu ψ η
    (Fin.cases wu (Fin.cases xu (Fin.cases fu (Fin.cases gu (Fin.cases ou (Fin.cases du (fun i=>i.elim0)))))))
  refine ⟨P,L,D,pu,lu,dd,?_,fun p pp=>(prod p).mp pp,?_,?_⟩
  · intro n nw y yx
    obtain ⟨p,pc⟩ := J.total n y
    exact ⟨p,(prod p).mpr ⟨n,nw,y,yx,pc⟩,pc⟩
  · intro k kx
    obtain ⟨h,hl,sub,eq⟩ := lo k kx
    refine ⟨h,hl,sub,fun p pp=> (eq p pp).trans ?_⟩
    simp only [φ,schema_eval,ghPackRead_sat_l Z.1];rfl
  · intro k kx
    obtain ⟨h,hd,sub,eq⟩ := hi k kx
    refine ⟨h,hd,sub,fun p pp=>(eq p pp).trans ?_⟩
    simp only [ψ,schema_eval,ghPackValue_sat_l Z.1];rfl

#print axioms gh_norm_successor_row_shelf
#print axioms gh_norm_assignment_shelf_delta
#print axioms gh_norm_assignment_shelf_exists
end UltimateL.Intro.RankMarker
