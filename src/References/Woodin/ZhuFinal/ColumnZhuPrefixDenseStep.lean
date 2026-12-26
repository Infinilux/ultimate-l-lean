import ColumnZhuPrefixRealStep

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- A genuine full-product dense set from the old hull is met by
a longer prefix whose filter is still born in the low-stage union. -/
theorem zhu_prefix_dense_step
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (ηX : M.mem η S.X) {HF n b P R P0 R0 Cn Rn top Cn0 Rn0 H D0 : M.Domain}
    (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (nw : M.mem n w) (bw : M.mem b w)
    (prod : Fp_product_d Z w η P R)
    (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (old : Fp_stage_d Z w η n Cn Rn top)
    (ce : Rd_entry_d Cn Cn0 S.F0) (cr : Rd_entry_d Rn Rn0 S.F0)
    (prev : Gset_d Cn0 Rn0 Cn0 S.W0 H) (born : ZhuLowBorn CM w η S.X S.W0 S.F0 H)
    (dW : M.mem D0 S.W0) (dsub : M.MemberSubset D0 P0) (dense : ZhuGlobalDense P0 R0 D0) :
    ∃ l C' R' t C0' R0' K d0 p,
      M.mem l w ∧ M.mem n l ∧ M.mem b l∧
      Fp_stage_d Z w η l C' R' t∧Rd_entry_d C' C0' S.F0∧Rd_entry_d R' R0' S.F0∧
      Gset_d C0' R0' C0' S.W0 K ∧ ZhuLowBorn CM w η S.X S.W0 S.F0 K ∧
      (∀ q,M.mem q Cn0→(M.mem q H↔∃ p,M.mem p K∧Fp_le_d I p q))∧
      M.mem d0 D0∧M.mem p K∧Fp_le_d I p d0 := by
  obtain ⟨D,d,c,c0,r,de,dD,dP,dX,rw,df,nr,cc,cE,cH,cut⟩ :=
    zhu_global_dense_projection CM S hw prod nw old pe re ce cr prev dW dsub dense
  obtain ⟨d0,_,dE⟩ := S.F0iso.function.2.1 d dX
  have dd := (S.F0iso.member d D d0 D0 dE de).mp dD
  obtain ⟨a,aw,ra,ba⟩ := zhu_natural_bound CM hw rw bw
  obtain ⟨i,k,l,j,si,sj,iw,kw,lw,jw,ks,ls,js,ai,B,hB,_⟩ :=
    zhu_born_stage_pair CM S hw fn woodin inc aw born born
  let ord := hw.isOrdinal (ZF.modelsKP Z)
  have kj : M.mem k j := (js k).mpr (.inl ls.predecessor_mem)
  have ij : M.mem i j := (ord.mem jw).transitive k kj i ks.predecessor_mem
  have nk : M.MemberSubset n k := fun x hx=>(ks x).mpr (.inl (ai x (ra x (nr x hx))))
  have bk : M.MemberSubset b k := fun x hx=>(ks x).mpr (.inl (ai x (ba x hx)))
  have rl : M.MemberSubset r l := fun x hx=>(ls x).mpr (.inl ((ks x).mpr (.inl (ai x (ra x hx)))))
  have nL : M.mem n l := by
    rcases ord.wellOrder.linear.compare n nw l lw with eq|lt|gt
    · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) k (nk k ((eq k).mpr ls.predecessor_mem)))
    · exact lt
    · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) k (nk k ((ord.mem nw).transitive l gt k ls.predecessor_mem)))
  have bL : M.mem b l := by
    rcases ord.wellOrder.linear.compare b bw l lw with eq|lt|gt
    · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) k (bk k ((eq k).mpr ls.predecessor_mem)))
    · exact lt
    · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) k (bk k ((ord.mem bw).transitive l gt k ls.predecessor_mem)))
  obtain ⟨u,v,su,sv,uw,vw,uv,lu,ju,Y,hn,NY,wy,dY,yY,countD,countY⟩ :=
    zhu_actual_stage_count_ordered CM S hw fn woodin inc hf hfX lw B ij
  have hY := Y.data.base.Ytr B.data.base.Y yY H hB
  obtain ⟨C',R',t,C0',R0',K,Ks,cE',rE',kY,kg,proj,p,pK,pd⟩ :=
    zhu_actual_prefix_dense_extend CM S hw fn woodin inc ηX B nw iw kw lw ks ls nk ks.predecessor_mem kj
      old ce cr prev rw rl df dX nr cut cc cE dE cH Y.data.base.Ytr hn NY wy dY hY countD
  exact ⟨l,C',R',t,C0',R0',K,d0,p,lw,nL,bL,Ks,cE',rE',kg,
    zhu_low_stage_born CM uw vw uv Y kY,proj,dd,pK,pd⟩

#print axioms zhu_prefix_dense_step
end UltimateL.RouteCol
