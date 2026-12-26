import ColumnZhuBornStagePair
import ColumnZhuStageCountOrdered

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

set_predicate ZhuOldLowSupport / zhu_old_low_support_m (w η W F y) in M using I satisfies zhu_old_low_support_read :=
  ⟪∃ j∈w,∃ δ V,∃ D∈W,rd_entry0_sat_l(j,δ,η) ∧ v_sat_l(δ,V) ∧ rd_entry0_sat_l(V,D,F) ∧ y∈D⟫

theorem zhu_natural_relation_low_subset
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {HF y V δ D : M.Domain} (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (vr : V_d I δ V) (wd : M.mem w δ) (ve : Rd_entry_d V D S.F0)
    (rel : ZhuNatRelation w y) : M.MemberSubset y D := by
  have hfs := ch_countable_subset_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem
    S.omegaIn hfX (ZFC.v_omega_countable_l CM hw hf)
  intro p hp
  obtain ⟨n,nw,m,mw,pp⟩ := rel p hp
  have ph := ZF.v_kpair_mem_l Z (hw.isLimitOrdinal (ZF.modelsKP Z)) hf
    (ZF.v_ordinal_mem_l I Z hf nw) (ZF.v_ordinal_mem_l I Z hf mw) pp
  have pv := v_transitive_l I vr HF (ZF.v_mem_l I Z hf vr wd) p ph
  obtain ⟨p0,_,pe⟩ := S.F0iso.function.2.1 p (hfs p ph)
  have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) (v_transitive_l I hf) hfs ph
    ((S.F0read p p0).mp pe).2
  exact eq.symm ▸ (S.F0iso.member p V p0 D pe ve).mp pv

/-- Actual prefix extension simultaneously captures a prescribed
literal evaluated real in a genuine bounded old name, while retaining
all earlier filter rows and the fact that the longer filter is born in
the actual evaluated low-stage union. -/
theorem zhu_prefix_real_step
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (ηX : M.mem η S.X) {HF y n b P R top P0 R0 H : M.Domain}
    (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (nw : M.mem n w) (bw : M.mem b w)
    (old : Fp_stage_d Z w η n P R top) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (prev : Gset_d P0 R0 P0 S.W0 H) (born : ZhuLowBorn CM w η S.X S.W0 S.F0 H)
    (hy : M.mem y S.U) (rel : ZhuNatRelation w y) :
    ∃ l C' R' t C0' R0' K V τ,
      M.mem l w ∧ M.mem n l ∧ M.mem b l∧
      Fp_stage_d Z w η l C' R' t∧Rd_entry_d C' C0' S.F0∧Rd_entry_d R' R0' S.F0∧
      Gset_d C0' R0' C0' S.W0 K ∧ ZhuLowBorn CM w η S.X S.W0 S.F0 K ∧
      (∀ q,M.mem q P0→(M.mem q H↔∃ p,M.mem p K∧Fp_le_d I p q))∧
      M.mem V S.W0∧M.mem τ V∧Supp_d M C0' V∧Nv_value_d K V τ y ∧ ZhuOldLowSupport CM w η S.W0 S.F0 V := by
  have yb := zhu_born_natural_relation CM S hw fn woodin inc hf hfX hy rel
  obtain ⟨r,rw,nr,br⟩ := zhu_natural_bound CM hw nw bw
  obtain ⟨i,k,l,j,si,sj,iw,kw,lw,jw,ks,ls,js,ri,B,hB,yB⟩ :=
    zhu_born_stage_pair CM S hw fn woodin inc rw born yb
  let ord := hw.isOrdinal (ZF.modelsKP Z)
  have kj : M.mem k j := (js k).mpr (.inl ls.predecessor_mem)
  have ij : M.mem i j := (ord.mem jw).transitive k kj i ks.predecessor_mem
  have nk : M.MemberSubset n k := fun x hx=>(ks x).mpr (.inl (ri x (nr x hx)))
  have bk : M.MemberSubset b k := fun x hx=>(ks x).mpr (.inl (ri x (br x hx)))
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
  obtain ⟨C',R',t,C0',R0',K,Ks,cE,rE,kY,kg,proj,Ddata,dU,cap⟩ :=
    zhu_actual_prefix_advance CM S hw fn woodin inc ηX B nw iw kw lw ks ls nk ks.predecessor_mem kj
      old pe re prev hB Y.data.base.Ytr hn NY yY wy countY
  have kBorn := zhu_low_stage_born CM uw vw uv Y kY
  have wd : M.mem w sj.delta := by
    obtain ⟨w',_,hw',h,_,_,_,_⟩ := woodin j sj.delta sj.edge
    exact hw'.eq_l Z.1 hw ▸ h
  obtain ⟨V,τ,vd,vt,vs,val⟩ := Ddata.mem_value CM
    (cap y yB (zhu_natural_relation_low_subset CM S hw hf hfX sj.rank wd B.rankEdge rel))
  exact ⟨l,C',R',t,C0',R0',K,V,τ,lw,nL,bL,Ks,cE,rE,kg,kBorn,proj,
    S.W0tr B.D (S.F0iso.function.bound_l B.rankEdge).2 V vd,vt,vs,val,j,jw,sj.delta,sj.rankSet,B.D,(S.F0iso.function.bound_l B.rankEdge).2,sj.edge,sj.rank,B.rankEdge,vd⟩

#print axioms zhu_natural_relation_low_subset
#print axioms zhu_prefix_real_step
end UltimateL.RouteCol
