import ColumnZhuBadFilterCode
import ColumnZhuActualRankCount

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- The exact bad small generic is born in one actual low background,
not just an external subset of an old small poset. Its literal real
code is obtained in the high evaluated model and read back in a
later low background containing the same old enumeration. -/
theorem zhu_bad_filter_birth
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {m D HF i j Q G : M.Domain}
    (rank : V_d I m D) (above : M.mem w m) (card : M.IsCardinal I m)
    (P : ZhuHighRankPair CM S D)
    (hf : V_d I w HF) (hfX : M.mem HF S.X)
    {si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩}
    {sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩}
    (B : ZhuActualLowStage CM S si sj.rankSet) (ij : M.mem i j)
    (qD : M.mem Q B.D) (qne : ∃q,M.mem q Q)
    (gD : M.mem G P.moved) (gs : M.MemberSubset G Q) :
    ∃ u v,∃ su : ZhuCapturedStage CM w η S.X u ⟨⟨w,S.omegaIn⟩⟩,
      ∃ sv : ZhuCapturedStage CM w η S.X v ⟨⟨w,S.omegaIn⟩⟩,
      M.mem u w∧M.mem v w∧M.mem j u∧M.SuccessorOf v u∧
      ∃ Y : ZhuActualLowStage CM S su sv.rankSet,
        M.mem G Y.data.base.Y∧M.mem B.D Y.data.base.Y := by
  have jw := fn.input_mem_of_pairMember sj.edge
  obtain ⟨u,v,su,sv,uw,vw,ju,_,Y,hn,NY,wy,dy,_,count,_⟩ :=
    zhu_actual_stage_count CM S hw fn woodin inc hf hfX jw B ij
  let N := rt_model_l Y.data.base.Y hn
  let NZ := ZFC.models_zf_l NY
  let J := kp_pair_l (ZF.modelsKP NZ)
  let n : N.Domain := ⟨w,wy⟩
  have yt := Y.data.base.Ytr
  let d : N.Domain := ⟨B.D,dy⟩
  let q : N.Domain := ⟨Q,yt _ dy _ qD⟩
  let iN : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective iN := fun _ _ eq=>Subtype.ext eq
  have full : ∀a z,M.mem z (iN a)↔∃b,N.mem b a∧iN b=z :=
    fun a z=>⟨fun hz=>⟨⟨z,yt _ a.property _ hz⟩,hz,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  obtain ⟨h,hi⟩ := count
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection NZ J (show N.MemberSubset q d from
    fun a aq=>B.data.base.transitive _ qD _ aq)
  obtain ⟨g,gi⟩ := ZF.exists_compositionInjection NZ J fi hi
  obtain ⟨q0,hq0⟩ := qne
  let q₀ : N.Domain := ⟨q0,yt _ q.property _ hq0⟩
  obtain ⟨e,ef,er⟩ := ZF.injection_retract_l J NZ gi (fun _ h=>h) (show N.mem q₀ q from hq0)
  have f0 : M.IsSetFunctionFromTo I e.val w Q := image_function_l (hEN:=Z.1)
    (hPN:=KP.exists_pair (ZF.modelsKP Z)) iN ii full ef
  have fo : M.IsSetSurjectiveOnto I e.val w Q := by
    intro a aq
    let a' : N.Domain := ⟨a,yt _ q.property _ aq⟩
    obtain ⟨k,kw,ak⟩ := gi.1.2.2 a' aq
    exact ⟨k.val,kw,(image_entry_iff_l iN ii full (KP.exists_pair (ZF.modelsKP NZ)) Z.1 k a' e).mp (er a' k ak)⟩
  have yin := P.low_background_inside CM S hw rank above card Y
  obtain ⟨r,rm,rr,read⟩ := zhu_bad_filter_code CM P.movedtr ⟨⟨w,P.movedw⟩⟩ P.movedZF
    P.movedw (yin _ q.property) gD (yin _ e.property) f0 fo gs
  have ru := S.Utr _ (S.FUiso.function.bound_l P.movedEdge).2 _ rm
  let ord := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨k,kw,uk,vk⟩ : ∃k,M.mem k w∧M.MemberSubset u k∧M.MemberSubset v k := by
    rcases ord.wellOrder.linear.compare u uw v vw with eq|lt|gt
    · exact ⟨v,vw,fun x hx=>(eq x).mp hx,fun _ h=>h⟩
    · exact ⟨v,vw,(ord.mem vw).transitive.memberSubset lt,fun _ h=>h⟩
    · exact ⟨u,uw,fun _ h=>h,(ord.mem uw).transitive.memberSubset gt⟩
  obtain ⟨u',v',su',sv',u'w,v'w,ku',svs,Y',ry,_⟩ :=
    zhu_actual_common_relations CM S hw fn woodin inc hf hfX kw ru rr ru rr
  have uu : M.MemberSubset u u' := fun x hx=>(ord.mem u'w).transitive k ku' x (uk x hx)
  have vv : M.MemberSubset v v' := fun x hx=>(svs x).mpr (.inl ((ord.mem u'w).transitive k ku' x (vk x hx)))
  have ysub := zhu_actual_nested_stages CM Y Y'
    (zhu_stage_rank_subset CM hw fn woodin inc su.edge su'.edge su.rank su'.rank uu)
    (zhu_stage_rank_subset CM hw fn woodin inc sv.edge sv'.edge sv.rank sv'.rank vv)
  obtain ⟨hn',NY'⟩ := Y'.data.base.target_native CM
  have gy := zhu_bad_filter_from_code CM Y'.data.base.Ytr hn' (ZFC.models_zf_l NY')
    (ysub _ wy) (ysub _ q.property) (ysub _ e.property) ry gs read
  have ju' : M.mem j u' := (ord.mem u'w).transitive k ku' j (uk _ ju)
  exact ⟨u',v',su',sv',u'w,v'w,ju',svs,Y',gy,ysub _ dy⟩

#print axioms zhu_bad_filter_birth
end UltimateL.RouteCol
