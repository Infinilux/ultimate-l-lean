import UltimateL_WoodinKWFibreCover
import YesMetaZFC.Model.Forcing.Ground.CountableDense

/-! In ZF an explicitly countable state space admits the dependent
runs we need. In particular DC in the Prikry extension is *not*
assumed. Select an allowed successor of minimum integer code. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 430000
open LargeCardinal Pmax


set_predicate GhKWCandidate / ghKWCandidate_m (R h x i) in M using Z.1 :=
  ⟪∃ y, rd_entry0_sat_l(x,y,R) ∧ rd_entry0_sat_l(y,i,h)⟫

set_predicate GhKWFirstStep / ghKWFirstStep_m (R h x y) in M using Z.1 :=
  ⟪rd_entry0_sat_l(x,y,R) ∧ ∃ i, rd_entry0_sat_l(y,i,h) ∧ ∀ j ∈ i, ¬ GhKWCandidate(R,h,x,j)⟫

include Z in
theorem gh_kw_first_step {R h X w x : M.Domain} (hw : M.IsOmega w)
    (inj : M.IsSetInjectionFromTo J h X w)
    (next : ∃ y, M.mem y X ∧ Rd_entry_d x y R) :
    ∃ y, M.mem y X ∧ GhKWFirstStep (M:=M) R h x y ∧
      ∀ z, GhKWFirstStep (M:=M) R h x z → y=z := by
  obtain ⟨a,ax,xa⟩ := next
  obtain ⟨i,iw,ai⟩ := inj.1.2.2 a ax
  let φ : UnarySchema 3 := ⟨closedₛ ghKWCandidate_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun k => [R,h,x].get k,fun _ => h⟩
  have sat j : φ.denote ρ j ↔ GhKWCandidate (M:=M) R h x j := by
    simp only [φ,schema_eval,ghKWCandidate_sat_l Z]
    rfl
  obtain ⟨j,oj,hit,least⟩ := ZF.ordinal_min_l Z φ ρ ((hw.isOrdinal K).mem iw)
    ((sat i).mpr ⟨a,xa,ai⟩)
  obtain ⟨y,xy,yj⟩ := (sat j).mp hit
  have no k kj h := least k kj ((sat k).mpr h)
  refine ⟨y,inj.1.input_mem_of_pairMember yj,⟨xy,j,yj,no⟩,?_⟩
  rintro z ⟨xz,k,zk,low⟩
  rcases KP.ordinal_trichotomy_l K oj ((hw.isOrdinal K).mem (inj.1.output_mem_of_pairMember zk)) with e|jk|kj
  · exact inj.2 y z j yj (e.symm ▸ zk)
  · exact (low j jk ⟨y,xy,yj⟩).elim
  · exact (no k kj ⟨z,xz,zk⟩).elim

theorem gh_kw_counted_run {X w R a : M.Domain} (hw : M.IsOmega w)
    (count : M.CardinalLessOrEqual J X w) (ax : M.mem a X)
    (total : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ Rd_entry_d x y R) :
    ∃ f, M.IsSetFunctionFromTo J f w X ∧
      (∀ o, (∀ x, ¬ M.mem x o) → Rd_entry_d o a f) ∧
      ∀ i j x y, M.SuccessorOf j i → Rd_entry_d i x f → Rd_entry_d j y f →
        Rd_entry_d x y R := by
  obtain ⟨h,inj⟩ := count
  obtainₛ (point) F,ff,read := ⟪x∈X ↦ y∈X | GhKWFirstStep(R,h,x,y)⟫ using J
  case value => exact fun x hx => gh_kw_first_step Z hw inj (total x hx)
  obtain ⟨f,fmap,zero,step⟩ := ZFC.iterate_l J Z hw ff ax
  exact ⟨f,fmap,zero,fun i j x y suc ix jy => ((read x y).mp (step i j x y suc ix jy)).2.1⟩

#print axioms gh_kw_counted_run
end UltimateL.Intro.RankMarker
