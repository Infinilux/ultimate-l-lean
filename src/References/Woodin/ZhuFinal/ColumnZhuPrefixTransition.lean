import ColumnZhuPrefixState

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4400000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

theorem zhu_prefix_row_born_in_U
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {n K : M.Domain} (row : ZhuPrefixRow CM w η S.X S.W0 S.F0 n K) : M.mem K S.U := by
  obtain ⟨i,j,si,sj,iw,jw,ij,B,h⟩ := zhu_low_born_stage CM S hw fn woodin inc row.2.1
  exact B.evalU K h

/-- One actual native transition meets the arbitrary selected
old dense requirement AND the actual evaluated-real requirement,
when either applies. Neither condition is silently omitted. -/
theorem zhu_prefix_transition
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (ηX : M.mem η S.X) {HF P R P0 R0 : M.Domain}
    (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (prod : Fp_product_d Z w η P R) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    {s a : M.Domain} (state : ZhuPrefixState CM w η S.X S.W0 S.F0 s) :
    ∃ t, ZhuPrefixState CM w η S.X S.W0 S.F0 t∧
      ZhuPrefixChallenge CM w η S.X S.W0 S.F0 S.U P0 R0 s a t := by
  obtain ⟨n,H,sp,nw,born,Cn,Rn,b,C0,Rn0,old,ce,cr,prev⟩ := state
  have Csub := zhu_collapsed_prefix_subset CM S prod nw old pe ce
  obtain ⟨m,Cm,Rm,bm,Cm0,Rm0,J, mw,nm,mid,cE,rE,gen,JB,forward,hit⟩ :
      ∃ m Cm Rm bm Cm0 Rm0 J, M.mem m w ∧ M.MemberSubset n m ∧
        Fp_stage_d Z w η m Cm Rm bm ∧ Rd_entry_d Cm Cm0 S.F0∧Rd_entry_d Rm Rm0 S.F0∧
        Gset_d Cm0 Rm0 Cm0 S.W0 J∧ZhuLowBorn CM w η S.X S.W0 S.F0 J∧
        (∀ q,M.mem q H→∃ p,M.mem p J∧Fp_le_d I p q)∧
        ((M.mem a S.W0 ∧ M.MemberSubset a P0∧ZhuGlobalDense P0 R0 a)→
          ∃ d,M.mem d a∧∃ p,M.mem p J∧Fp_le_d I p d) := by
    rcases Classical.em (M.mem a S.W0 ∧ M.MemberSubset a P0∧ZhuGlobalDense P0 R0 a) with cond|no
    · obtain ⟨l,C',R',t,C0',R0',K,d,p,lw,nl,bl,stage,cE,rE,gen,kb,proj,da,pK,pd⟩ :=
        zhu_prefix_dense_step CM S hw fn woodin inc ηX hf hfX nw nw prod pe re old ce cr prev born
          cond.1 cond.2.1 cond.2.2
      exact ⟨l,C',R',t,C0',R0',K,lw,(hw.members_areOrdinals (ZF.modelsKP Z) l lw).transitive n nl,
        stage,cE,rE,gen,kb,fun q qH=>(proj q (prev.proper q qH).1).mp qH,fun _=>⟨d,da,p,pK,pd⟩⟩
    · exact ⟨n,Cn,Rn,b,C0,Rn0,H,nw,fun _ h=>h,old,ce,cr,prev,born,
        fun q h=>⟨q,h,Fp_le_d.refl_l I q⟩,fun p=>(no p).elim⟩
  obtain ⟨B,Bw,aB⟩ : ∃ B,M.mem B w∧(M.mem a w→M.MemberSubset a B) := by
    rcases Classical.em (M.mem a w) with ha|no
    · exact ⟨a,ha,fun _ _ h=>h⟩
    · exact ⟨m,mw,fun h=>(no h).elim⟩
  obtain ⟨y,yU,yrel,eqy⟩ :
      ∃ y,M.mem y S.U∧ZhuNatRelation w y∧(M.mem a S.U∧ZhuNatRelation w a→y=a) := by
    rcases Classical.em (M.mem a S.U∧ZhuNatRelation w a) with yes|no
    · exact ⟨a,yes.1,yes.2,fun _=>rfl⟩
    · obtain ⟨o,empty,ow⟩ := hw.1.1
      have oe := S.XE o (mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem ow)
      exact ⟨o,S.natural_relation_to_U CM hw hf hfX oe (fun p h=>(empty p h).elim),
        fun p h=>(empty p h).elim,fun h=>(no h).elim⟩
  obtain ⟨l,C',R',t,C0',R0',K,V,τ,lw,ml,bl,stage,cE',rE',kg,kBorn,proj,vW,τV,supp,val,low⟩ :=
    zhu_prefix_real_step CM S hw fn woodin inc ηX hf hfX mw Bw mid cE rE gen JB yU yrel
  have nl : M.mem n l := by
    have lin := (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare n nw m mw
    rcases lin with eq|lt|gt
    · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ ml
    · exact (hw.members_areOrdinals (ZF.modelsKP Z) l lw).transitive m ml n lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) m (nm m gt)).elim
  have al (aw : M.mem a w) : M.mem a l := by
    rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare a aw B Bw with eq|lt|gt
    · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ bl
    · exact (hw.members_areOrdinals (ZF.modelsKP Z) l lw).transitive B bl a lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) B (aB aw B gt)).elim
  have Ksub := zhu_collapsed_prefix_subset CM S prod lw stage pe cE'
  obtain ⟨t',tp⟩ := I.total l K
  refine ⟨t',⟨l,K,tp,lw,kBorn,C',R',t,C0',R0',stage,cE',rE',kg⟩,?_,l,K,tp,al,?_,?_⟩
  · refine ⟨n,H,l,K,sp,tp,nl,?_⟩
    intro q qH
    obtain ⟨d,dJ,dq⟩ := forward q qH
    obtain ⟨p,pK,pd⟩ := (proj d (gen.proper d dJ).1).mp dJ
    exact ⟨p,pK,(zhu_collapsed_prefix_order CM S hw prod pe re
      (Ksub p (kg.proper p pK).1) (Csub q (prev.proper q qH).1)).mpr (pd.trans_l I dq)⟩
  · intro h
    obtain ⟨d,da,p,pJ,pd⟩ := hit h
    obtain ⟨q,qK,qp⟩ := (proj p (gen.proper p pJ).1).mp pJ
    exact ⟨d,da,q,qK,(zhu_collapsed_prefix_order CM S hw prod pe re
      (Ksub q (kg.proper q qK).1) (h.2.1 d da)).mpr (qp.trans_l I pd)⟩
  · intro yes
    have eq := eqy yes
    exact ⟨C',R',t,C0',V,τ,stage,cE',vW,τV,supp,eq ▸ val,low⟩

#print axioms zhu_prefix_row_born_in_U
#print axioms zhu_prefix_transition
end UltimateL.RouteCol
