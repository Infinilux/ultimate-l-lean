import ColumnZhuEvalDomain

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000

set_predicate ZhuHitStages / zhu_hit_stages_m (w η X a) in M using I satisfies zhu_hit_stages_read :=
  ⟪(∃ i ∈ w, ∃ δ V, rd_entry0_sat_l(i,δ,η) ∧ v_sat_l(δ,V) ∧ Ct_cond_d(w,V,a)) ∧
    ∃ t ∈ a, ch_hit_sat_l(a,X,t)⟫

theorem zhu_low_cond_mono {w V W a : M.Domain}
    (h : Ct_cond_d I w V a) (sub : M.MemberSubset V W) : Ct_cond_d I w W a := by
  obtain ⟨⟨aV,X,S,uni,stat⟩,cot⟩ := h
  exact ⟨⟨sub a aV,X,S,uni,stat⟩,cot⟩

/-- Actual directed union, using one original countable capturing hull's
generic hits throughout the entire cofinal sequence. -/
theorem zhu_eval_union
    {w η L χ H c R X d T : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (count : M.CardinalLessOrEqual I X w) (wX : M.mem w X)
    (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (stages : ∀ i,M.mem i w→Nonempty (ZhuCapturedStage CM w η X i ⟨⟨w,wX⟩⟩)) :
    ∃ G,M.MemberSubset G X ∧
      (∀ a,M.mem a G↔M.mem a X∧ZhuHitStages CM w η X a) ∧
      (∃ a,M.mem a G) ∧
      (∀ a,M.mem a G→∃ t,M.mem t a∧Ch_hit_d a X t) ∧
      ∀ a b,M.mem a G→M.mem b G→∃ e,M.mem e G∧
        (∃ t,M.mem t e∧Ch_hit_d e X t)∧Ft_le_d e a∧Ft_le_d e b := by
  obtainₛ G,gr := ⟪a ∈ X | ZhuHitStages(w,η,X,a)⟫ using I
  have row i (iw : M.mem i w) (a : M.Domain)
      (st : ZhuCapturedStage CM w η X i ⟨⟨w,wX⟩⟩) :
      ZhuCapturedCondition X st.conditions a → M.mem a G := by
    intro ha
    exact (gr a).mpr ⟨ha.2.1,⟨i,iw,st.delta,st.rankSet,st.edge,st.rank,(st.carrier a).mp ha.1⟩,ha.2.2⟩
  have init : ∃ a,M.mem a G := by
    obtain ⟨o,_,ow⟩ := hw.1.1
    obtain ⟨s⟩ := stages o ow
    obtain ⟨a,ag⟩ := s.generic.inhabited
    exact ⟨a.val,row o ow a.val s ag⟩
  refine ⟨G,fun a ha=>((gr a).mp ha).1,gr,init,
    fun a ha=>((gr a).mp ha).2.2,?_⟩
  intro a b aG bG
  obtain ⟨aX,⟨i,iw,δ,V,ie,vr,ac⟩,ah⟩ := (gr a).mp aG
  obtain ⟨bX,⟨j,jw,ε,U,je,ur,bc⟩,bh⟩ := (gr b).mp bG
  obtain ⟨si⟩ := stages i iw
  obtain ⟨sj⟩ := stages j jw
  have δeq := fn.1.2 i δ si.delta ie si.edge
  have εeq := fn.1.2 j ε sj.delta je sj.edge
  have Veq := ZF.v_unique_l I Z vr (δeq.symm ▸ si.rank)
  have Ueq := ZF.v_unique_l I Z ur (εeq.symm ▸ sj.rank)
  have directed (k : M.Domain) (kw : M.mem k w)
      (s : ZhuCapturedStage CM w η X k ⟨⟨w,wX⟩⟩)
      (hc : Ct_cond_d I w s.rankSet a) (hc' : Ct_cond_d I w s.rankSet b) :
      ∃ e,M.mem e G∧(∃ t,M.mem t e∧Ch_hit_d e X t)∧Ft_le_d e a∧Ft_le_d e b := by
    obtain ⟨ω',_,hw',wd,rg,_,_,_⟩ := woodin k s.delta s.edge
    have wd' : M.mem w s.delta := hw'.eq_l Z.1 hw ▸ wd
    obtain ⟨e,eq,ex,eh,ea,eb⟩ := zhu_captured_directed CM hw reg above hH model sub elem count wX s.rankIn
      rg.isLimitOrdinal s.rank (ZF.v_ordinal_mem_l I Z s.rank wd') s.carrier
      ((s.carrier a).mpr hc) ((s.carrier b).mpr hc') aX bX ah bh
    exact ⟨e,row k kw e s ⟨eq,ex,eh⟩,eh,ea,eb⟩
  obtain ⟨_,_,_,_,rgδ,_,_,_⟩ := woodin i δ ie
  obtain ⟨_,_,_,_,rgε,_,_,_⟩ := woodin j ε je
  have od := rgδ.isLimitOrdinal.1
  have oe := rgε.isLimitOrdinal.1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) od oe with he|hlt|hgt
  · have vu := ZF.v_unique_l I Z vr (he.symm ▸ ur)
    exact directed i iw si (Veq ▸ ac) (Veq ▸ vu.symm ▸ bc)
  · exact directed j jw sj (Ueq ▸ zhu_low_cond_mono CM ac (ZF.v_mono_l I Z vr ur (oe.1 δ hlt))) (Ueq ▸ bc)
  · exact directed i iw si (Veq ▸ ac) (Veq ▸ zhu_low_cond_mono CM bc (ZF.v_mono_l I Z ur vr (od.1 ε hgt)))

#print axioms zhu_low_cond_mono
#print axioms zhu_eval_union
end UltimateL.RouteCol
