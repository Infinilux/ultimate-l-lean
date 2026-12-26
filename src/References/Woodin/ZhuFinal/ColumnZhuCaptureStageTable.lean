import ColumnZhuHullGeneric

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2300000

set_predicate ZhuStageTablePacket / zhu_stage_table_packet_m (w δ r) in M using I satisfies zhu_stage_packet_read :=
  ⟪st_card_le(r,w) ∧ ∃ v:3, (⋀ᶠ i:3, v[i] ∈ r) ∧
      v_sat_l(δ,v[0]) ∧ (∀ a, a ∈ v[1] ↔ Ct_cond_d(w,v[0] , a)) ∧
      (∀ a b, rd_entry0_sat_l(a, b, v[2]) ↔ a ∈ v[1] ∧ b ∈ v[1] ∧ Ft_le_d(a,b))⟫

/-- All low stages have one actual table of finite packages; the table
can be put in the single captured hull. No stage-by-stage external
choice of the carriers, orders or ranks. -/
theorem zhu_capture_stage_table {w η L : M.Domain} (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ) :
    ∃ B F,M.IsSetFunctionFromTo I F w B∧
      ∀ i δ r,Rd_entry_d i δ η→Rd_entry_d i r F→ZhuStageTablePacket CM w δ r := by
  let ψ : BinarySchema 2 := {code := closedₛ .existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 4))
    (zhu_stage_table_packet_m (.bound 3) .newest (.bound 1)))}
  let ρ : Env M 2 := ⟨fun i=>[w,η].get i,fun _=>w⟩
  have read i r : ψ.denote ρ i r ↔ ∃ δ,Rd_entry_d i δ η∧ZhuStageTablePacket CM w δ r := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,zhu_stage_packet_read CM Z.1]
    rfl
  obtain ⟨B,F,tab,choice⟩ := ZFC.collect_choice_l I CM ψ ρ w (by
    intro i iw
    obtain ⟨δ,_,ie⟩ := fn.2.2 i iw
    obtain ⟨_,V,_,_,_,_,rank,_⟩ := woodin i δ ie
    obtain ⟨Q,car⟩ := ct_carrier_exists_l I Z w V
    obtain ⟨S,ord,_⟩ := ct_order_exists_l Z car
    let v : Fin 3 → M.Domain := fun i=>[V,Q,S].get i
    obtain ⟨r,finite,members⟩ := ZF.finite_params_l I Z hw v
    exact ⟨r,(read i r).mpr ⟨δ,ie,ZF.finite_countable_l I Z hw finite,
      v,fun i=>(members (v i)).mpr ⟨i,rfl⟩,rank,car,ord⟩⟩)
  refine ⟨B,F,tab,?_⟩
  intro i δ r di ri
  obtain ⟨δ',di',pack⟩ := (read i r).mp (choice i r ri)
  exact (fn.1.2 i δ' δ di' di) ▸ pack

#print axioms zhu_capture_stage_table
end UltimateL.RouteCol
