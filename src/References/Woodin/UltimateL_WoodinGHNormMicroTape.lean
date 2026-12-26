import UltimateL_WoodinGHNormMicroTower

/-! A single bounded formula recognizes genuine finite rudimentary microstep
histories, also at nonstandard model naturals.  Rows of a tape are absolute
as soon as the formula holds after the collapse; its codomain need not be
transitive, or contain any particular power set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 850000

set_predicate GhNormMicroTape / ghNormMicroTape_m (e n V D G) in M using K :=
  ⟪Fn0_d(n,D,G) ∧ (∀ X ∈ D, rd_entry0_sat_l(e,X,G) → KP.succ0_sat_l(X,V)) ∧
    ∀ i ∈ n, ∀ j ∈ n, ∀ X ∈ D, ∀ Y ∈ D, KP.succ0_sat_l(j,i) →
        rd_entry0_sat_l(i,X,G) → rd_entry0_sat_l(j,Y,G) → rd_step_sat_l(X,Y)⟫

theorem gh_norm_micro_tape_delta {d} (e n V D G : Term d) : (ghNormMicroTape_m e n V D G).IsDelta0 :=
  .conj (fn0_delta_l ..) <| .conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (KP.succ0_delta_l ..))) <|
    .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <|
    .imp (KP.succ0_delta_l ..) <| .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (rd_step_delta_l ..)

include Z in
theorem gh_norm_jensen_micro_tape {e w n V U A P Q : M.Domain} (hw : M.IsOmega w) (ee : ∀ z, ¬M.mem z e)
    (nw : M.mem n w) (step : Jh_step_d V U) (tower : GhNormMicroTower Z w V U A P Q) :
    ∃ D G, M.mem D U ∧ M.mem G U ∧ GhNormMicroTape (M:=M) e n V D G ∧ M.IsRestrictionOf J G Q n := by
  have rud := (jh_step_spec_l K₁ step).1
  obtain ⟨G,gu,res⟩ := tower.finite n nw
  obtain ⟨D,du,ran⟩ := rud.exists_l K .range gu gu gu
  have read y : M.mem y D ↔ ∃ i, Rd_entry_d i y G := ran y
  have gf := res.isSetFunctionFromTo tower.function (hw.transitive K n nw)
  have into : M.IsSetFunctionFromTo J G n D := ⟨gf.1,gf.2.1,fun i h=>by
    obtain ⟨Y,_,iy⟩ := gf.2.2 i h
    exact ⟨Y,(read Y).mpr ⟨i,iy⟩,iy⟩⟩
  refine ⟨D,G,du,gu,⟨fn0_of_function_l K into,?_,?_⟩,res⟩
  · intro X _ ex
    exact tower.function.1.2 e A X (tower.zero e ee) ((res.2 e X).mp ex).2 ▸ tower.base
  · intro i _ j _ X _ Y _ sj ix jy
    exact tower.next i j X Y sj ((res.2 i X).mp ix).2 ((res.2 j Y).mp jy).2

include Z in
theorem gh_norm_micro_tape_match {e w n V U A P Q D G : M.Domain} (hw : M.IsOmega w)
    (ee : ∀ z, ¬ M.mem z e) (nw : M.mem n w) (tower : GhNormMicroTower Z w V U A P Q)
    (tape : GhNormMicroTape (M:=M) e n V D G) {i X : M.Domain} (ix : Rd_entry_d i X G) :
    Rd_entry_d i X Q := by
  have fn := fn0_function_l K tape.1
  have complete j (jw : M.mem j w) : M.mem j n → ∀ Y, Rd_entry_d j Y G → Rd_entry_d j Y Q := by
    apply hw.induction (fun j=>M.mem j n → ∀ Y, Rd_entry_d j Y G → Rd_entry_d j Y Q) ?_ ?_ ?_ j jw
    · obtainₛ T,st := ⟪j ∈ w | j ∈ n → ∀ Y, rd_entry0_sat_l(j,Y,G) → rd_entry0_sat_l(j,Y,Q)⟫
      exact ⟨T,st⟩
    · intro o zo _ Y oy
      have eq : o=e := Z.1.eq_of_same_members _ _ fun z=>iff_of_false (zo z) (ee z)
      subst o
      have s := tape.2.1 Y (fn.output_mem_of_pairMember oy) oy
      have sy : Y=A := Z.1.eq_of_same_members _ _ fun z=>(s z).trans (tower.base z).symm
      exact sy ▸ tower.zero e ee
    · intro j _ ih k sk kn Y ky
      have jn := (hw.isOrdinal K).mem nw |>.transitive k kn j sk.predecessor_mem
      obtain ⟨X,xd,jx⟩ := fn.2.2 j jn
      have s := tape.2.2 j jn k kn X xd Y (fn.output_mem_of_pairMember ky) sk jx ky
      obtain ⟨Y',_,ky'⟩ := tower.function.2.2 k (hw.transitive K n nw k kn)
      exact rd_step_unique_l Z.1 s (tower.next j k X Y' sk (ih jn X jx) ky') ▸ ky'
  have in' := fn.input_mem_of_pairMember ix
  exact complete i (hw.transitive K n nw i in') in' X ix

#print axioms gh_norm_jensen_micro_tape
#print axioms gh_norm_micro_tape_match
end UltimateL.Intro.RankMarker
