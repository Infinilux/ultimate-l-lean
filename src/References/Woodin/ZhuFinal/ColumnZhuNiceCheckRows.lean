import ColumnZhuFiniteAdequateCapture
import YesMetaZFC.Model.Forcing.Names.ActualValuation

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 3000000

/-- Explicit bounded check-name certificate on one literal transitive
support, with the same one condition label throughout. -/
set_predicate ZhuCheckRows / zhu_check_rows_m (A a B F) in M satisfies zhu_check_rows_read :=
  ⟪fn0_sat_l(A,B,F) ∧ (∀ x ∈ A,∀ t ∈ B, rd_entry0_sat_l(x,t,F) →
    ((∀ p ∈ t,∃ y ∈ x,∃ s ∈ B, rd_entry0_sat_l(y,s,F) ∧ kpair0_sat_l(p,s,a)) ∧
     (∀ y ∈ x,∀ s ∈ B,rd_entry0_sat_l(y,s,F) → ∃ p ∈ t,kpair0_sat_l(p,s,a))))⟫

theorem zhu_check_rows_delta {n} (A a B F : Term n) : (zhu_check_rows_m A a B F).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (kpair0_delta_l ..)))))))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM

theorem zhu_check_rows_exists {A a Q : M.Domain} (aQ : M.mem a Q) (tr : M.TransitiveSet A) :
    ∃ B F,ZhuCheckRows A a B F∧(∀ t,M.mem t B↔∃ x,M.mem x A∧Rd_entry_d x t F) := by
  let ψ : BinarySchema 1 := {code := closedₛ check_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _=>a,fun _=>a⟩
  have read x t : ψ.denote ρ x t↔Check_d M a x t := by
    simp only [ψ,schema_eval,check_sat_l M Z.1]
    rfl
  obtain ⟨B,F,ff,fr⟩ := ZFC.collect_choice_l I CM ψ ρ A
    (fun x _=>by obtain ⟨t,tc,_,_⟩:=zf_check_l M Z aQ x;exact ⟨t,(read x t).mpr tc⟩)
  obtain ⟨B',br⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  have fn : M.IsSetFunctionFromTo I F A B' := ⟨ff.1,ff.2.1,fun x hx=>by
    obtain ⟨t,_,xt⟩ := ff.2.2 x hx
    exact ⟨t,(br t).mpr ⟨x,xt⟩,xt⟩⟩
  have f0 := fn0_of_function_l (ZF.modelsKP Z) fn
  have checks x t (xt : Rd_entry_d x t F) := (read x t).mp (fr x t xt)
  refine ⟨B',F,⟨f0,?_⟩,fun t=>(br t).trans ⟨fun ⟨x,xt⟩=>⟨x,(f0.bound_l xt).1,xt⟩,fun ⟨x,_,xt⟩=>⟨x,xt⟩⟩⟩
  intro x xA t _ xt
  refine ⟨?_,?_⟩
  · intro p pt
    obtain ⟨y,s,yx,sc,pp⟩ := (check_mem_l M Z.1 (check_ind_l M Z) (checks x t xt) p).mp pt
    obtain ⟨u,uB,yu⟩ := f0.2.1 y (tr x xA y yx)
    have eq := check_unique_l M Z.1 (check_ind_l M Z) a y u s (checks y u yu) sc
    exact ⟨y,yx,u,uB,yu,eq.symm ▸ pp⟩
  · intro y yx s sB ys
    obtain ⟨p,pp⟩ := I.total s a
    exact ⟨p,(check_mem_l M Z.1 (check_ind_l M Z) (checks x t xt) p).mpr ⟨y,s,yx,checks y s ys,pp⟩,pp⟩

/-- Bounded row certificate is sufficient for the actual ground check
definition. Thus no check-name truth is imported from a partial model. -/
theorem zhu_check_rows_certificate {A a B F : M.Domain} (tr : M.TransitiveSet A) (tab : ZhuCheckRows A a B F) :
    Check_graph_d M a F := by
  constructor
  · intro p pf
    obtain ⟨x,_,t,_,pp⟩ := tab.1.1 p pf
    exact ⟨x,t,pp⟩
  · intro x t xt
    obtain ⟨xA,tB⟩ := tab.1.bound_l xt
    obtain ⟨r₁,r₂⟩ := tab.2 x xA t tB xt
    refine ⟨?_,?_⟩
    · intro y yx
      obtain ⟨s,_,ys⟩ := tab.1.2.1 y (tr x xA y yx)
      exact ⟨s,ys⟩
    · intro p
      constructor
      · intro pt
        obtain ⟨y,yx,s,sB,ys,pp⟩ := r₁ p pt
        exact ⟨y,s,yx,ys,pp⟩
      · rintro ⟨y,s,yx,ys,pp⟩
        obtain ⟨q,qt,qp⟩ := r₂ y yx s (tab.1.bound_l ys).2 ys
        exact (kpair_unique_l M Z.1 qp pp) ▸ qt

#print axioms zhu_check_rows_exists
#print axioms zhu_check_rows_certificate
end UltimateL.RouteCol
