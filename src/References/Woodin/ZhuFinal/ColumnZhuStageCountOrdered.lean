import ColumnZhuActualRelationUnion

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4300000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- A genuine old bounded stage's rank and its actual name extension
are both internally counted in one sufficiently high actual low stage
of the same evaluated hull. This is the countability needed to create
fresh block generics without an external covering premise. -/
theorem zhu_actual_stage_count_ordered
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {HF i j b : M.Domain} (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (bw : M.mem b w)
    {si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩}
    {sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩}
    (B : ZhuActualLowStage CM S si sj.rankSet)
    (ij : M.mem i j) :
    ∃ u v,∃ su : ZhuCapturedStage CM w η S.X u ⟨⟨w,S.omegaIn⟩⟩,
    ∃ sv : ZhuCapturedStage CM w η S.X v ⟨⟨w,S.omegaIn⟩⟩,
    M.mem u w∧M.mem v w∧M.mem u v∧M.mem b u∧M.mem j u∧
    ∃ Y : ZhuActualLowStage CM S su sv.rankSet,
    ∃ hn : Nonempty {x // M.mem x Y.data.base.Y},
    ∃ NY : (rt_model_l Y.data.base.Y hn).Models ZFC,
    ∃ wy : M.mem w Y.data.base.Y,
    ∃ dy : M.mem B.D Y.data.base.Y,
    ∃ yy : M.mem B.data.base.Y Y.data.base.Y,
      (rt_model_l Y.data.base.Y hn).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l NY))) ⟨B.D,dy⟩ ⟨w,wy⟩ ∧
      (rt_model_l Y.data.base.Y hn).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l NY))) ⟨B.data.base.Y,yy⟩ ⟨w,wy⟩ := by
  let hn : Nonempty {x // M.mem x S.H} := ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩
  have we := S.XE _ S.omegaIn
  obtain ⟨o,empty,ow⟩ := hw.1.1
  have oe := S.XE o (mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem ow)
  have ne : o≠w := fun eq=>empty o (eq.symm ▸ ow)
  obtain ⟨f,fE,ff,fi⟩ := zhu_eval_counted_injection CM hw S.reg S.above S.hereditary hn S.EH S.witness
    we B.traceE B.traceCount
  obtain ⟨D,DE,dr⟩ := zhu_eval_diagram_table CM hw S.reg S.above S.hereditary hn S.EH S.witness
    we B.traceE fE B.genericE oe we
  obtain ⟨P,PE,pr⟩ := zhu_eval_diagram_table CM hw S.reg S.above S.hereditary hn S.EH S.witness
    we B.traceE fE B.genericE we we
  have nrD : ZhuNatRelation w D := fun p hp=>by
    obtain ⟨n,nw,m,mw,pp,_⟩ := dr.1 p hp
    exact ⟨n,nw,m,mw,pp⟩
  have nrP : ZhuNatRelation w P := fun p hp=>by
    obtain ⟨n,nw,m,mw,pp,_⟩ := pr.1 p hp
    exact ⟨n,nw,m,mw,pp⟩
  have du := S.natural_relation_to_U CM hw hf hfX DE nrD
  have pu := S.natural_relation_to_U CM hw hf hfX PE nrP
  have jw := fn.input_mem_of_pairMember sj.edge
  let ord := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨b',bb,bj⟩ : ∃ b',M.mem b' w∧M.MemberSubset b b'∧M.MemberSubset j b' := by
    rcases ord.wellOrder.linear.compare b bw j jw with eq|lt|gt
    · exact ⟨j,jw,⟨fun x hx=>(eq x).mp hx,fun _ h=>h⟩⟩
    · exact ⟨j,jw,⟨(ord.mem jw).transitive b lt,fun _ h=>h⟩⟩
    · exact ⟨b,bw,⟨fun _ h=>h,(ord.mem bw).transitive j gt⟩⟩
  obtain ⟨u,v,su,sv,uw,vw,bu,vs,Y,dY,pY⟩ := zhu_actual_common_relations CM S hw fn woodin inc hf hfX bb du nrD pu nrP
  have bound (x : M.Domain) (xw : M.mem x w) (sub : M.MemberSubset x b') : M.mem x u := by
    rcases ord.wellOrder.linear.compare x xw u uw with eq|lt|gt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) b' (sub b' ((eq b').mpr bu))).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) b' (sub b' ((ord.mem xw).transitive u gt b' bu))).elim
  have bU := bound b bw bj.1
  have jU := bound j jw bj.2
  have iU := (ord.mem uw).transitive j jU i ij
  have iv : M.MemberSubset i u := (ord.mem uw).transitive i iU
  have jv : M.MemberSubset j v := fun x hx=>(vs x).mpr (.inl ((ord.mem uw).transitive j jU x hx))
  have nested := zhu_actual_nested_stages CM B Y
    (zhu_stage_rank_subset CM hw fn woodin inc si.edge su.edge si.rank su.rank iv)
    (zhu_stage_rank_subset CM hw fn woodin inc sj.edge sv.edge sj.rank sv.rank jv)
  have wy : M.mem w Y.data.base.Y := by
    have wV := ZF.v_ordinal_mem_l I Z sv.rank (by
      obtain ⟨w',_,hw',h,_,_,_,_⟩ := woodin v sv.delta sv.edge
      exact hw'.eq_l Z.1 hw ▸ h)
    obtain ⟨w',_,we'⟩ := S.F0iso.function.2.1 w S.omegaIn
    have ws : M.MemberSubset w S.X := fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx
    have eqw := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z)) ws (fun _ h=>h)
      ((S.F0read w w').mp we').2
    have wD := (S.F0iso.member w sv.rankSet w' Y.D we' Y.rankEdge).mp wV
    exact (Y.data.base.ground_filter CM).1 w (eqw.symm ▸ wD)
  obtain ⟨Hn,NY⟩ := Y.data.base.target_native CM
  obtain ⟨F,map,fr⟩ := zhu_old_rank_map CM (v_transitive_l I sj.rank) B.traceRead S.F0iso S.W0tr B.rankEdge
  obtain ⟨bt,mp⟩ := zhu_old_map_iff.mp map
  have mi : Mc_iso_d B.trace B.D F := ⟨mp,fun x y z xz yz=>
    S.F0iso.injective x y z ((fr x z).mp xz).2 ((fr y z).mp yz).2⟩
  have de : ∀ n,Rd_entry_d n n D↔M.mem n w∧∃ a,M.mem a B.trace∧Rd_entry_d a n f := by
    intro n
    rw [zhu_diagram_table_entry dr]
    have eq (a b : M.Domain) : (∀ x,M.mem x a↔M.mem x b)↔a=b :=
      ⟨Z.1.eq_of_same_members a b,fun h=>h ▸ fun _=>Iff.rfl⟩
    simp only [ZhuDiagramBit,eq,ne,false_and,not_false_eq_true,true_and,false_or]
    constructor
    · rintro ⟨nw,_,a,at',b,bt,an,bn,h⟩
      exact ⟨nw,a,at',an⟩
    · rintro ⟨nw,a,at',an⟩
      exact ⟨nw,nw,a,at',a,at',an,an,rfl,.inl (fun _=>trivial)⟩
  have pe : ∀ n m,Rd_entry_d n m P↔M.mem n w∧M.mem m w∧∃ a,M.mem a B.trace∧∃ b,M.mem b B.trace∧
    Rd_entry_d a n f∧Rd_entry_d b m f∧M.mem a b := by
    intro n m
    rw [zhu_diagram_table_entry pr]
    have eq (a b : M.Domain) : (∀ x,M.mem x a↔M.mem x b)↔a=b :=
      ⟨Z.1.eq_of_same_members a b,fun h=>h ▸ fun _=>Iff.rfl⟩
    simp [ZhuDiagramBit,eq]
  obtain ⟨dy,cD⟩ := zhu_low_count_diagram CM Y.data.base.Ytr Hn (ZFC.models_zf_l NY) wy dY pY bt mi fi de pe
  have ky := nested B.K (B.data.base.ground_filter CM).2
  obtain ⟨yy,cY⟩ := zhu_bg_count_inside CM B.data Y.data.base.Ytr Hn (ZFC.models_zf_l NY) dy ky wy hw cD
  exact ⟨u,v,su,sv,uw,vw,vs.predecessor_mem,bU,jU,Y,Hn,NY,wy,dy,yy,cD,cY⟩

#print axioms zhu_actual_stage_count_ordered
end UltimateL.RouteCol
