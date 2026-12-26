import ColumnZhuInitialPrefixRow
import ColumnZhuBadGenericGlobal
import ColumnZhuActualRankCount
import ColumnZhuStageCountOrdered

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Actual literal bad-filter backgrounds over the same original bounded
old rank and its high old rank; the bad low extension is counted inside
one actual later evaluated low background. -/
theorem zhu_bad_initial_low
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {m D HF i j Q T G : M.Domain}
    (rank : V_d I m D) (above : M.mem w m) (card : M.IsCardinal I m)
    (high : ZhuHighRankPair CM S D)
    (hf : V_d I w HF) (hfX : M.mem HF S.X)
    {si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩}
    {sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩}
    (B : ZhuActualLowStage CM S si sj.rankSet) (ij : M.mem i j)
    (vh : M.mem sj.rankSet D)
    (qD : M.mem Q B.D) (tD : M.mem T B.D)
    (O : Cond_order_d M Q T Q)
    (gen : Gset_d Q T Q S.W0 G)
    (gD : M.mem G high.moved) (gs : M.MemberSubset G Q) :
    ∃ (low : ZhuBGValues CM B.D Q T G) (_Hdata : ZhuBGValues CM high.old Q T G),
      M.MemberSubset B.D high.old ∧
      (∀p,M.mem p B.D→∀t,M.mem t high.old→M.MemberSubset t p→M.mem t B.D) ∧
      ∃ u v,∃ su : ZhuCapturedStage CM w η S.X u ⟨⟨w,S.omegaIn⟩⟩,
      ∃ sv : ZhuCapturedStage CM w η S.X v ⟨⟨w,S.omegaIn⟩⟩,
      M.mem u w∧M.mem v w∧M.mem u v∧
      ∃ Y : ZhuActualLowStage CM S su sv.rankSet,
      ∃ hn : Nonempty {x // M.mem x Y.data.base.Y},
      ∃ NY : (rt_model_l Y.data.base.Y hn).Models ZFC,
      ∃ wy : M.mem w Y.data.base.Y,
      ∃ yy : M.mem low.base.Y Y.data.base.Y,
        M.mem G Y.data.base.Y ∧ M.MemberSubset B.D Y.data.base.Y ∧
        (rt_model_l Y.data.base.Y hn).CardinalLessOrEqual
          (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l NY))) ⟨low.base.Y,yy⟩ ⟨w,wy⟩ := by
  have dd := (high.old_low_rank CM S vh B.rankEdge).2
  have bw := S.W0tr B.D (S.F0iso.function.bound_l B.rankEdge).2
  have hw0 := S.W0tr high.old (S.F0iso.function.bound_l high.oldEdge).2
  have gl : Gset_d Q T Q B.D G := ⟨gen.proper,gen.inhabited,gen.upward,gen.directed,
    fun p hp a ha de=>gen.meets p hp a (bw _ ha) de⟩
  have gh := high.gset_high_old CM S gen
  -- The lower old ground already has its genuine native presentation.
  have hdn : Nonempty {x // M.mem x B.D} := ⟨⟨Q,qD⟩⟩
  have NC0 : (rt_model_l B.D hdn).Models ZFC := by
    refine ⟨?_,?_⟩
    · exact ⟨fun a b h=>Subtype.ext (Z.1.eq_of_same_members a.val b.val (fun x=>by
        constructor
        · intro hx
          exact (h ⟨x,B.data.base.transitive _ a.property _ hx⟩).mp hx
        · intro hx
          exact (h ⟨x,B.data.base.transitive _ b.property _ hx⟩).mpr hx))⟩
    · intro s hs
      rw [Structure.satisfiesSentence_iff]
      intro free
      exact (smem_formula_l I B.data.base.source hdn s.formula ⟨Fin.elim0,free⟩).mpr
        ((Structure.satisfiesSentence_iff _ s).mp (B.data.base.native.2 s hs) free)
  obtain ⟨raw⟩ := zhu_low_background CM B.data.base.transitive hdn NC0 qD tD O gl
  obtain ⟨low⟩ := zhu_bg_values CM raw
  obtain ⟨rawH⟩ := zhu_low_background CM high.oldtr ⟨⟨w,high.oldw⟩⟩ high.oldZF (dd _ qD) (dd _ tD) O gh
  obtain ⟨Hdata⟩ := zhu_bg_values CM rawH
  have cv : ∀p,M.mem p B.D→∀t,M.mem t high.old→M.MemberSubset t p→M.mem t B.D := by
    intro p hp t ht sub
    obtain ⟨p',pe⟩ := S.F0iso.onto p (bw _ hp)
    have pv := (S.F0iso.member p' sj.rankSet p B.D pe B.rankEdge).mpr hp
    exact zhu_low_all_subsets CM S hw sj.rank pv B.rankEdge pe (hw0 _ ht) sub
  obtain ⟨u,v,su,sv,uw,vw,ju,suv,Y,gY,dY⟩ := zhu_bad_filter_birth CM S hw fn woodin inc rank above card high hf hfX B ij qD
    (by obtain ⟨p,pg⟩:=gen.inhabited; exact ⟨p,gs _ pg⟩) gD gs
  obtain ⟨k,l,sk,sl,kw,lw,kl,vk,_,U,hn,NCU,wy,dy,yy,cD,cY⟩ :=
    zhu_actual_stage_count_ordered CM S hw fn woodin inc hf hfX vw Y suv.predecessor_mem
  have yy0 := U.data.base.Ytr
  have gu := yy0 _ yy _ gY
  have du := yy0 _ yy _ dY
  let N := rt_model_l U.data.base.Y hn
  let NZ := ZFC.models_zf_l NCU
  let J := kp_pair_l (ZF.modelsKP NZ)
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection NZ J
    (show N.MemberSubset ⟨B.D,du⟩ ⟨Y.data.base.Y,yy⟩ from fun a ad=>Y.data.base.Ytr _ dY _ ad)
  obtain ⟨g,gi⟩ := cY
  have dc := ZF.exists_compositionInjection NZ J fi gi
  obtain ⟨ly,cl⟩ := zhu_bg_count_inside CM low yy0 hn NZ du gu wy hw dc
  exact ⟨low,Hdata,dd,cv,k,l,sk,sl,kw,lw,kl,U,hn,NCU,wy,ly,gu,fun a ad=>yy0 _ du _ ad,cl⟩

#print axioms zhu_bad_initial_low
end UltimateL.RouteCol
