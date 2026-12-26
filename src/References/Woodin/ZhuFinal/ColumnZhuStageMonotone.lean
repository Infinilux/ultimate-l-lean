import ColumnZhuActualNestedStages

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000
include CM

theorem zhu_stage_mono {w η L : M.Domain} (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε) :
    ∀ i j δ ε,M.mem i j→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε := by
  let φ : BinarySchema 0 := {code := closedₛ .conj (.mem (.bound 1) .newest) (Formula.isOrdinal .newest)}
  let σ : Env M 0 := ⟨Fin.elim0,fun _=>w⟩
  have sat x y : φ.denote σ x y↔M.mem x y∧M.IsOrdinal y := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_isOrdinal_iff]
    rfl
  have all := ZF.rel_chain_l I Z φ σ hw fn (by
    intro x y z _ _ _ xy yz
    have hyz := (sat y z).mp yz
    exact (sat x z).mpr ⟨hyz.2.transitive y hyz.1 x ((sat x y).mp xy).1,hyz.2⟩) (by
    intro i j δ ε sj ie je
    obtain ⟨_,_,_,_,reg,_,_,_⟩ := woodin j ε je
    exact (sat δ ε).mpr ⟨inc i j δ ε sj ie je,reg.isCardinal.1⟩)
  exact fun i j δ ε ij ie je=>((sat δ ε).mp (all i j δ ε ij ie je)).1

/-- The actual bounded order of stages ensures that any finite
previous stage can be kept by raising the stage index. -/
theorem zhu_stage_rank_subset {w η L : M.Domain} (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {i j δ ε V U : M.Domain}
    (ie : Rd_entry_d i δ η) (je : Rd_entry_d j ε η)
    (vr : V_d I δ V) (ur : V_d I ε U) (ij : M.MemberSubset i j) :
    M.MemberSubset V U := by
  have iw := fn.input_mem_of_pairMember ie
  have jw := fn.input_mem_of_pairMember je
  rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare i iw j jw with eq|lt|gt
  · have eq' := Z.1.eq_of_same_members _ _ eq
    have de := fn.1.2 i δ ε ie (eq'.symm ▸ je)
    have ve := ZF.v_unique_l I Z vr (de.symm ▸ ur)
    exact ve ▸ fun x hx=>hx
  · have h := zhu_stage_mono CM hw fn woodin inc i j δ ε lt ie je
    exact ZF.v_mono_l I Z vr ur ((v_ordinal_l I ur).1 δ h)
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (ij j gt)).elim

#print axioms zhu_stage_mono
#print axioms zhu_stage_rank_subset
end UltimateL.RouteCol
