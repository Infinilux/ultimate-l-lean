import UBScaleGoodShTree
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
theorem goodSh_counted_l (CZ : M.Models ZFC) {ω c X R u C L T E K f : M.Domain}
    (hw : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CZ))) c X R)
    (K₀ : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CZ))) ω c X u C L T E K)
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CZ))) f L X) :
    let Z := ZFC.models_zf_l CZ
    ∃ T' E' K' Q D J Y d h F A, GoodSh_tree_d Z ω c X R u C L T E K f T' E' K' Q D J Y d h F A ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) T' ω := by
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
  exact ⟨T',E',K',Q,D,J,Y,d,h,F,A,⟨model,K₀,augD,augK,closure,positions,tasks,index,
    letters,left,right,coordinates,sequences,tree,nodes⟩,count'⟩


#print axioms goodSh_counted_l
end UltimateL.HODSeat.UBScaleSource
