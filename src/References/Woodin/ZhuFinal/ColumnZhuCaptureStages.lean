import ColumnZhuCaptureStageTable

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000

/-- An actual stage of the SAME captured hull, with its own genuine
generic hit filter. The finite stage table is an actual ground object. -/
structure ZhuCapturedStage (w η X i : M.Domain)
    (hn : Nonempty {x : M.Domain // M.mem x X}) where
  delta : M.Domain
  rankSet : M.Domain
  conditions : M.Domain
  orderSet : M.Domain
  edge : Rd_entry_d i delta η
  rank : V_d I delta rankSet
  carrier : Ct_carrier_d I w rankSet conditions
  order : ∀ a b,Entry_d M a b orderSet ↔ M.mem a conditions∧M.mem b conditions∧Ft_le_d a b
  rankIn : M.mem rankSet X
  condIn : M.mem conditions X
  orderIn : M.mem orderSet X
  generic : Generic_d (rt_model_l X hn) ⟨conditions,condIn⟩ ⟨orderSet,orderIn⟩ ⟨conditions,condIn⟩
    (fun p=>ZhuCapturedCondition X conditions p.val)

/-- The evaluated capture supplies all actual low generics simultaneously
on one original hull. No higher Woodin above the cofinal sequence is
used. All stage predicates are read from the same actual table. -/
theorem zhu_capture_stages
    {w η L o δ V b C : M.Domain}
    (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η → Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (empty : ∀ x,¬M.mem x o) (eδ : Rd_entry_d o δ η)
    (rank : V_d I δ V) (condition : Ct_cond_d I w V b)
    (countC : M.CardinalLessOrEqual I C w) :
    ∃ χ H X c R d T B F,
      M.IsRegularCardinal I χ ∧ M.mem w χ ∧ H_d I χ H ∧
      Smem_d I c H R ∧ Ssub_d I c d H R X T ∧ Selem_d I w c d ∧
      M.CardinalLessOrEqual I X w ∧ M.MemberSubset C X ∧
      M.mem η X ∧ M.mem b X ∧ M.mem F X ∧ M.IsSetFunctionFromTo I F w B ∧
      (∃ t,M.mem t b∧Ch_hit_d b X t) ∧
      ∃ wX : M.mem w X, ∀ i,M.mem i w→
        Nonempty (ZhuCapturedStage CM w η X i ⟨⟨w,wX⟩⟩) := by
  obtain ⟨B,F,tab,read⟩ := zhu_capture_stage_table CM hw fn woodin
  obtain ⟨C',cr⟩ := KP.exists_insert (ZF.modelsKP Z) C F
  have c' := ZF.countable_insert_l I Z hw countC cr
  obtain ⟨χ,H,X,reg,above,hH,elem,count,cX,wX,eX,bX,hit,capture⟩ :=
    sh14_capture_hull_l CM hw fn woodin inc empty eδ rank condition c'
  obtain ⟨c,R,d,T,model,sub,el⟩ := elem
  have fX := cX F ((cr F).mpr (.inr rfl))
  refine ⟨χ,H,X,c,R,d,T,B,F,reg,above,hH,model,sub,el,count,
    (fun a ha=>cX a ((cr a).mpr (.inl ha))),eX,bX,fX,tab,hit,wX,?_⟩
  intro i iw
  have iX := mh_natural_mem_l CM hw reg above hH model sub el iw
  obtain ⟨δ,_,ie⟩ := fn.2.2 i iw
  obtain ⟨r,_,ir⟩ := tab.2.2 i iw
  have rX := mh_function_value_mem_l Z hw (ZF.h_transitive_l I Z hH) model sub el fX iX
    (fn0_of_function_l (ZF.modelsKP Z) tab) ir
  obtain ⟨rct,v,vR,vr,vc,vo⟩ := read i δ r ie ir
  have rr := ch_countable_subset_l CM hw reg above hH model sub el wX rX rct
  have vX := rr (v 0) (vR 0)
  have qX := rr (v 1) (vR 1)
  have sX := rr (v 2) (vR 2)
  obtain ⟨w',_,hw',above',reg',_,_,_⟩ := woodin i δ ie
  have wδ : M.mem w δ := hw'.eq_l Z.1 hw ▸ above'
  have wV := ZF.v_ordinal_mem_l I Z vr wδ
  have gen := zhu_captured_hull_generic CM hw reg above hH model sub el count
    wX vX qX sX reg'.isLimitOrdinal vr wV vc vo
    (fun D DX DV dense=>capture i δ (v 0) D ie vr DX DV dense)
  refine ⟨⟨δ,v 0,v 1,v 2,ie,vr,vc,vo,vX,qX,sX,?_⟩⟩
  exact gen

#print axioms zhu_capture_stages
end UltimateL.RouteCol
