import UBScaleAugmentClosure
import YesMetaZFC.Model.SetTheory.Reflection.SkolemWitnessTree
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Same native closure tree, using the genuinely augmented operation
family, with the original Skolem closure still recoverable from it. -/
structure GoodSh_tree_d (ω c X R u C L T E K f T' E' K' Q D J Y d h F A : M.Domain) : Prop where
  model : Smdl_d I c X R
  skolem : Ssk_d I ω c X u C L T E K
  aug_domain : M.IsCartesianProduct I E' T' L
  aug_graph : M.IsSetFunctionFromTo I K' E' X
  closure : ∀ N, M.MemberSubset N X → (Fc_closed_d I ω T' K' N ↔ Fc_closed_d I ω T K N ∧ Fs_closed_d I ω f N)
  positions : Fseq_space_d I ω ω Q
  tasks : M.IsCartesianProduct I D T' Q
  index : M.IsSetInjectionFromTo I J D ω
  letters : M.IsCartesianProduct I Y X ω
  left : M.IsSetFunctionFromTo I d Y X
  right : M.IsSetFunctionFromTo I h Y ω
  coordinates : ∀ v x l, M.mem v Y → KPair_d M v x l → Rd_entry_d v x d ∧ Rd_entry_d v l h
  sequences : Fseq_space_d I ω Y F
  tree : Tree_d F A
  nodes : ∀ p, M.mem p A ↔ Cl_word_d Z ω X T' J K' Y d h p

theorem GoodSh_tree_d.elementary_l {ω c X R u C L T E K f T' E' K' Q D J Y d h F A q : M.Domain}
    (tree : GoodSh_tree_d Z ω c X R u C L T E K f T' E' K' Q D J Y d h F A) (hw : M.IsOmega ω)
    (fq : M.IsSetFunctionFromTo I q ω Y) (branch : Branch_d F A q) :
    ∃ N c' R' e, Ssub_d I c c' X R N R' ∧ Selem_d I ω c c' ∧ M.CardinalLessOrEqual I N ω ∧
      Fn0_d ω N e ∧ M.IsRangeOf I N e ∧ Fseq_recode_d I d q e ∧
      Fc_closed_d I ω T K N ∧ Fs_closed_d I ω f N := by
  obtain ⟨e,_,N,fe,_,de,_,range,sub,count,closed⟩ := cl_tree_closed_l Z hw tree.positions tree.tasks
    (fn0_of_function_l (ZF.modelsKP Z) tree.index.1) tree.aug_graph.1 tree.left tree.right tree.sequences tree.nodes fq branch
  obtain ⟨old,good⟩ := (tree.closure N sub).mp closed
  obtain ⟨c',R',model,elem⟩ := selem_of_skolem_l I Z hw tree.model tree.skolem.codes sub
    (tree.skolem.point_mem_l I Z hw tree.model old) (tree.skolem.closed_l I sub old)
  exact ⟨N,c',R',e,model,elem,count,fe.retarget_l (fun i x ix => (range x).mpr ⟨i,ix⟩),range,de,old,good⟩

theorem GoodSh_tree_d.of_closed_l {ω c X R u C L T E K f T' E' K' Q D J Y d h F A N e : M.Domain}
    (tree : GoodSh_tree_d Z ω c X R u C L T E K f T' E' K' Q D J Y d h F A) (hw : M.IsOmega ω)
    (sub : M.MemberSubset N X) (old : Fc_closed_d I ω T K N) (good : Fs_closed_d I ω f N)
    (fe : Fn0_d ω N e) (onto : M.IsSetSurjectiveOnto I e ω N) :
    ∃ q, M.IsSetFunctionFromTo I q ω Y ∧ Branch_d F A q ∧ Fseq_recode_d I d q e := by
  have closed := (tree.closure N sub).mpr ⟨old,good⟩
  obtain ⟨v,fv,run⟩ := cl_witness_l Z hw tree.positions tree.tasks tree.index tree.skolem.params
    tree.aug_domain tree.aug_graph sub closed fe onto
  obtain ⟨q,fq,de,hv⟩ := cl_pair_word_l Z tree.letters tree.left tree.right tree.coordinates (fe.mono_target_l sub) fv
  exact ⟨q,fq,cl_tree_branch_l Z tree.left tree.right tree.sequences tree.nodes fq de hv run,de⟩

theorem goodSh_tree_l (CZ : M.Models ZFC) {ω c X R u C L T E K f : M.Domain}
    (hw : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CZ))) c X R)
    (K₀ : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CZ))) ω c X u C L T E K)
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CZ))) f L X) :
    let Z := ZFC.models_zf_l CZ
    ∃ T' E' K' Q D J Y d h F A, GoodSh_tree_d Z ω c X R u C L T E K f T' E' K' Q D J Y d h F A := by
  let Z := ZFC.models_zf_l CZ
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨id,identity⟩ := ZF.exists_identityBijection Z I ω
  have countT := ZF.countable_product_l I Z hw (scode_countable_l I Z hw K₀.codes) ⟨id,identity.1⟩ K₀.labels
  obtain ⟨T',E',K',count',augD,augK,closure⟩ :=
    augment_finitary_closure CZ hw K₀.params K₀.domain K₀.graph countT ff
  obtain ⟨Q,positions,countQ⟩ := ZF.fseq_countable_space_l I Z hw (X:=ω) ⟨id,identity.1⟩
  obtain ⟨D,tasks⟩ := ZF.exists_cartesianProduct Z I T' Q
  obtain ⟨J,index⟩ := ZF.countable_product_l I Z hw count' countQ tasks
  obtain ⟨Y,letters⟩ := ZF.exists_cartesianProduct Z I X ω
  obtain ⟨d,h,left,right,coordinates⟩ := cl_pair_maps_l Z letters
  obtain ⟨F,sequences⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨A,tree,nodes⟩ := cl_tree_exists_l Z left right sequences (T:=T') (J:=J) (K:=K')
  exact ⟨T',E',K',Q,D,J,Y,d,h,F,A,model,K₀,augD,augK,closure,positions,tasks,index,
    letters,left,right,coordinates,sequences,tree,nodes⟩

#print axioms GoodSh_tree_d.elementary_l
#print axioms GoodSh_tree_d.of_closed_l
#print axioms goodSh_tree_l
end UltimateL.HODSeat.UBScaleSource
