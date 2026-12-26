import ColumnZhuStageMonotone

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3500000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

theorem ZhuFiniteAdequateCapture.natural_relation_to_U
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {HF y : M.Domain} (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (hy : M.mem y S.E) (rel : ZhuNatRelation w y) :
    M.mem y S.U := by
  have hft := v_transitive_l I hf
  have hc := ZFC.v_omega_countable_l CM hw hf
  have hfs := ch_countable_subset_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem S.omegaIn hfX hc
  have sub : M.MemberSubset y HF := by
    intro p hp
    obtain ⟨n,nw,m,mw,pp⟩ := rel p hp
    exact ZF.v_kpair_mem_l Z (hw.isLimitOrdinal (ZF.modelsKP Z)) hf
      (ZF.v_ordinal_mem_l I Z hf nw) (ZF.v_ordinal_mem_l I Z hf mw) pp
  obtain ⟨u,uU,yu⟩ := S.FUiso.function.2.1 y hy
  exact (mc_fixed_subset_l (ZF.models_kpi_l Z) hft (fun a ha=>S.XE a (hfs a ha)) sub
    ((S.FUread y u).mp yu).2).symm ▸ uU

/-- Any two actual relations of the evaluated target occur in ONE
later genuine low stage, with stage bound above a specified old stage.
No degree selector or uncountable simultaneous choice is used. -/
theorem zhu_actual_common_relations
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {HF y z b : M.Domain} (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (bw : M.mem b w)
    (hy : M.mem y S.U) (ry : ZhuNatRelation w y)
    (hz : M.mem z S.U) (rz : ZhuNatRelation w z) :
    ∃ i j,∃ si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩,
    ∃ sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩,
    M.mem i w∧M.mem j w∧M.mem b i∧M.SuccessorOf j i∧
    ∃ B : ZhuActualLowStage CM S si sj.rankSet,M.mem y B.data.base.Y∧M.mem z B.data.base.Y := by
  obtain ⟨i,j,k,si,sj,sk,iw,jw,kw,js,ks,B,yB⟩ := zhu_actual_low_cover CM S hw fn woodin inc hf hfX hy ry
  obtain ⟨i',j',k',si',sj',sk',iw',jw',kw',js',ks',B',zB⟩ := zhu_actual_low_cover CM S hw fn woodin inc hf hfX hz rz
  let ord := hw.isOrdinal (ZF.modelsKP Z)
  have max (a c : M.Domain) (aw : M.mem a w) (cw : M.mem c w) :
      ∃ d,M.mem d w∧M.MemberSubset a d∧M.MemberSubset c d := by
    rcases ord.wellOrder.linear.compare a aw c cw with eq|lt|gt
    · exact ⟨c,cw,fun x hx=>(eq x).mp hx,fun _ h=>h⟩
    · exact ⟨c,cw,(ord.mem cw).transitive a lt,fun _ h=>h⟩
    · exact ⟨a,aw,fun _ h=>h,(ord.mem aw).transitive c gt⟩
  obtain ⟨p,pw,jp,j'p⟩ := max j j' jw jw'
  obtain ⟨q,qw,pq,bq⟩ := max p b pw bw
  obtain ⟨u,us,uw⟩ := hw.1.2 q qw
  obtain ⟨v,vs,vw⟩ := hw.1.2 u uw
  obtain ⟨f,fs,fw⟩ := hw.1.2 v vw
  obtain ⟨su⟩ := S.stages u uw
  obtain ⟨sv⟩ := S.stages v vw
  obtain ⟨sf⟩ := S.stages f fw
  have bu : M.mem b u := by
    rcases ord.wellOrder.linear.compare b bw q qw with eq|lt|gt
    · exact (us q).mpr (.inr fun x=>Iff.rfl) |> fun h=> (Z.1.eq_of_same_members _ _ eq).symm ▸ h
    · exact (us b).mpr (.inl lt)
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) q (bq q gt)).elim
  have qu : M.MemberSubset q u := fun x hx=>(us x).mpr (.inl hx)
  have uv : M.MemberSubset u v := fun x hx=>(vs x).mpr (.inl hx)
  have iu : M.MemberSubset i u := fun x hx=>qu x (pq x (jp x ((js x).mpr (.inl hx))))
  have i'u : M.MemberSubset i' u := fun x hx=>qu x (pq x (j'p x ((js' x).mpr (.inl hx))))
  have jv : M.MemberSubset j v := fun x hx=>uv x (qu x (pq x (jp x hx)))
  have j'v : M.MemberSubset j' v := fun x hx=>uv x (qu x (pq x (j'p x hx)))
  obtain ⟨D⟩ := zhu_actual_low_stage CM S hw fw su sv sf
    (inc u v su.delta sv.delta vs su.edge sv.edge) (inc v f sv.delta sf.delta fs sv.edge sf.edge)
    (woodin v sv.delta sv.edge) (woodin f sf.delta sf.edge)
  have sub1 := zhu_actual_nested_stages CM B D
    (zhu_stage_rank_subset CM hw fn woodin inc si.edge su.edge si.rank su.rank iu)
    (zhu_stage_rank_subset CM hw fn woodin inc sj.edge sv.edge sj.rank sv.rank jv)
  have sub2 := zhu_actual_nested_stages CM B' D
    (zhu_stage_rank_subset CM hw fn woodin inc si'.edge su.edge si'.rank su.rank i'u)
    (zhu_stage_rank_subset CM hw fn woodin inc sj'.edge sv.edge sj'.rank sv.rank j'v)
  exact ⟨u,v,su,sv,uw,vw,bu,vs,D,sub1 y yB,sub2 z zB⟩

#print axioms ZhuFiniteAdequateCapture.natural_relation_to_U
#print axioms zhu_actual_common_relations
end UltimateL.RouteCol
