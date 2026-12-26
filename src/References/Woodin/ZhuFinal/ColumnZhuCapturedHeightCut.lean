import ColumnZhuHeightCut
import YesMetaZFC.SetTheory.Pmax.Prep.MASyntax

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3300000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

theorem zhu_captured_height_cut
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L k l κ δ V : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (ηX : M.mem η S.X) (kw : M.mem k w) (lw : M.mem l w)
    (sl : M.SuccessorOf l k) (ke : Rd_entry_d k κ η)
    (kd : M.mem κ δ) (wr : M.mem w δ) (vr : V_d I δ V) (lim : M.IsLimitOrdinal δ) :
    ∃ U F,M.mem U S.X∧M.mem F S.X∧M.mem U V∧M.mem F V∧ZhuHeightCut w η l κ U F := by
  have trH := ZF.h_transitive_l I Z S.hereditary
  have kX := mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem kw
  have lX := mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem lw
  have κX := mh_function_value_mem_l Z hw trH S.model S.sub S.elem ηX kX
    (fn0_of_function_l (ZF.modelsKP Z) fn) ke
  obtain ⟨U,UX,su⟩ := mh_insert_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem κX κX
  have limU : M.SuccessorOf U κ := fun x=>(su x).trans ⟨fun h=>h.elim Or.inl (fun e=>Or.inr (e ▸ fun _=>Iff.rfl)),
    fun h=>h.elim Or.inl (fun e=>Or.inr (Z.1.eq_of_same_members _ _ e))⟩
  have uv := ZF.v_ordinal_mem_l I Z vr (Pmax.Prep.succ_mem_limit_l Z lim kd limU)
  obtain ⟨w',_,hw',wκ,reg,_,_,_⟩ := woodin k κ ke
  have bound : ∀ i,M.mem i w→M.mem i l→∃ α,M.mem α U∧Rd_entry_d i α η := by
    intro i iw il
    obtain ⟨α,_,ie⟩:=fn.2.2 i iw
    rcases (sl i).mp il with lt|eq
    · exact ⟨α,(su α).mpr (.inl (zhu_stage_mono CM hw fn (fun i d e=>woodin i d e) inc i k α κ lt ie ke)),ie⟩
    · have ik := Z.1.eq_of_same_members _ _ eq
      have ea := fn.1.2 i α κ ie (ik.symm ▸ ke)
      exact ⟨α,(su α).mpr (.inr ea),ie⟩
  obtain ⟨F,cut⟩ := zhu_height_cut_exists CM limU reg.isCardinal.1 bound fn.1.2
  have fh := ZFC.h_relation_l CM hw S.reg S.above S.hereditary (S.sub.subset _ S.omegaIn)
    (S.sub.subset _ UX) (fun p hp=>by obtain ⟨x,xw,y,yU,pp⟩:=cut.1.1 p hp;exact ⟨x,xw,y,yU,pp⟩)
  let ρ : Env M 5 := ⟨fun i=>[w,η,l,κ,U].get i,fun _=>w⟩
  let ψ : Delta0UnarySchema 5 := {
    code := closedₛ zhu_height_cut_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ zhu_height_cut_delta .. }
  have read F : ψ.toUnarySchema.denote ρ F↔ZhuHeightCut w η l κ U F := by
    simp only [ψ,schema_eval,zhu_height_cut_read Z.1];rfl
  obtain ⟨F',FX,fc⟩ := mh_delta_witness_l I Z hw trH S.model S.sub S.elem ψ ρ
    (Fin.cases S.omegaIn (Fin.cases ηX (Fin.cases lX (Fin.cases κX (Fin.cases UX (fun i=>Fin.elim0 i)))))) fh ((read F).mpr cut)
  have cf := (read F').mp fc
  exact ⟨U,F',UX,FX,uv,zhu_height_cut_rank CM vr lim (ZF.v_ordinal_mem_l I Z vr wr) uv cf,cf⟩

#print axioms zhu_captured_height_cut
end UltimateL.RouteCol
