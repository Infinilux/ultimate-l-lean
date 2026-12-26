import ColumnZhuActualDenseExtend

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3500000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

include CM in
theorem zhu_natural_bound {a b : M.Domain} (hw : M.IsOmega w)
    (aw : M.mem a w) (bw : M.mem b w) :
    ∃ c,M.mem c w∧M.MemberSubset a c∧M.MemberSubset b c := by
  let ord := hw.isOrdinal (ZF.modelsKP Z)
  rcases ord.wellOrder.linear.compare a aw b bw with eq|lt|gt
  · exact ⟨b,bw,fun x hx=>(eq x).mp hx,fun _ h=>h⟩
  · exact ⟨b,bw,(ord.mem bw).transitive a lt,fun _ h=>h⟩
  · exact ⟨a,aw,fun _ h=>h,(ord.mem aw).transitive b gt⟩

/-- Any two actually born objects, with arbitrarily large prescribed
old prefix length, occur together at a genuine later low stage of the
same evaluated hull. The selected indices obey the actual successor
relationships used by both prefix absorption and dense extension. -/
theorem zhu_born_stage_pair
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {x y b : M.Domain} (bw : M.mem b w)
    (xb : ZhuLowBorn CM w η S.X S.W0 S.F0 x) (yb : ZhuLowBorn CM w η S.X S.W0 S.F0 y) :
    ∃ i k l j,∃ si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩,
      ∃ sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩,
      M.mem i w∧M.mem k w∧M.mem l w∧M.mem j w∧
      M.SuccessorOf k i∧M.SuccessorOf l k∧M.SuccessorOf j l∧M.MemberSubset b i∧
      ∃ B : ZhuActualLowStage CM S si sj.rankSet,M.mem x B.data.base.Y∧M.mem y B.data.base.Y := by
  obtain ⟨i,j,si,sj,iw,jw,ij,B,xB⟩ := zhu_low_born_stage CM S hw fn woodin inc xb
  obtain ⟨i',j',si',sj',iw',jw',ij',B',yB⟩ := zhu_low_born_stage CM S hw fn woodin inc yb
  obtain ⟨m,mw,jm,j'm⟩ := zhu_natural_bound CM hw jw jw'
  obtain ⟨a,aw,ma,ba⟩ := zhu_natural_bound CM hw mw bw
  obtain ⟨k,ks,kw⟩ := hw.1.2 a aw
  obtain ⟨l,ls,lw⟩ := hw.1.2 k kw
  obtain ⟨u,us,uw⟩ := hw.1.2 l lw
  obtain ⟨v,vs,vw⟩ := hw.1.2 u uw
  obtain ⟨sa⟩ := S.stages a aw
  obtain ⟨su⟩ := S.stages u uw
  obtain ⟨sv⟩ := S.stages v vw
  let ord := hw.isOrdinal (ZF.modelsKP Z)
  have ka : M.mem a k := ks.predecessor_mem
  have ku : M.mem k u := (us k).mpr (.inl ls.predecessor_mem)
  have au : M.mem a u := (ord.mem uw).transitive k ku a ka
  obtain ⟨T⟩ := zhu_actual_low_stage CM S hw vw sa su sv
    (zhu_stage_mono CM hw fn woodin inc a u sa.delta su.delta au sa.edge su.edge)
    (inc u v su.delta sv.delta vs su.edge sv.edge)
    (woodin u su.delta su.edge) (woodin v sv.delta sv.edge)
  have ja : M.MemberSubset j a := fun n hn=>ma n (jm n hn)
  have j'a : M.MemberSubset j' a := fun n hn=>ma n (j'm n hn)
  have ia : M.MemberSubset i a := fun n hn=>ja n ((ord.mem jw).transitive i ij n hn)
  have i'a : M.MemberSubset i' a := fun n hn=>j'a n ((ord.mem jw').transitive i' ij' n hn)
  have aa : M.MemberSubset a u := (ord.mem uw).transitive a au
  have xT := zhu_actual_nested_stages CM B T
    (zhu_stage_rank_subset CM hw fn woodin inc si.edge sa.edge si.rank sa.rank ia)
    (zhu_stage_rank_subset CM hw fn woodin inc sj.edge su.edge sj.rank su.rank (fun n hn=>aa n (ja n hn))) x xB
  have yT := zhu_actual_nested_stages CM B' T
    (zhu_stage_rank_subset CM hw fn woodin inc si'.edge sa.edge si'.rank sa.rank i'a)
    (zhu_stage_rank_subset CM hw fn woodin inc sj'.edge su.edge sj'.rank su.rank (fun n hn=>aa n (j'a n hn))) y yB
  exact ⟨a,k,l,u,sa,su,aw,kw,lw,uw,ks,ls,us,ba,T,xT,yT⟩

theorem zhu_born_natural_relation
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {HF y : M.Domain} (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (hy : M.mem y S.U) (rel : ZhuNatRelation w y) :
    ZhuLowBorn CM w η S.X S.W0 S.F0 y := by
  obtain ⟨i,j,k,si,sj,sk,iw,jw,kw,js,ks,B,h⟩ := zhu_actual_low_cover CM S hw fn woodin
     inc hf hfX hy rel
  exact zhu_low_stage_born CM iw jw js.predecessor_mem B h

#print axioms zhu_born_stage_pair
#print axioms zhu_born_natural_relation
end UltimateL.RouteCol
