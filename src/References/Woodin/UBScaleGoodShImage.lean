import UBScaleGoodShTree
import YesMetaZFC.Model.Forcing.Ground.GenericTree
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (j : M.Domain → N.Domain) (inj : Function.Injective j)
  (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN inj full

/-- Completeness in a larger model needs closure under the ACTUAL
image of the enlarged operation graph, not absoluteness of all new
subsets of the source shell. The identical ground-tree image suffices. -/
theorem GoodSh_tree_d.image_closed_branch
    {ω c X R u C L T E K f T' E' K' Q D H Y d h F A : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (j ω))
    (tree : GoodSh_tree_d hM ω c X R u C L T E K f T' E' K' Q D H Y d h F A)
    {U e : N.Domain} (sub : N.MemberSubset U (j X)) (closed : Fc_closed_d J (j ω) (j T') (j K') U)
    (fe : Fn0_d (j ω) U e) (onto : N.IsSetSurjectiveOnto J e (j ω) U) :
    ∃ q, N.IsSetFunctionFromTo J q (j ω) (j Y) ∧ Branch_d (j F) (j A) q ∧ Fseq_recode_d J (j d) q e := by
  obtain ⟨tree',nodes⟩ := image_cl_tree_l hM hN j inj full hw hw' tree.left tree.right tree.tree tree.nodes
  have positions := image_fseq_l hM hN j inj full hw hw' tree.positions
  have tasks := image_product_l (hEN:=hN.1) (hPN:=KP.exists_pair (ZF.modelsKP hN)) j inj full tree.tasks
  have index := image_injection_l (hEN:=hN.1) (hPN:=KP.exists_pair (ZF.modelsKP hN)) j inj full tree.index
  have params := image_fseq_l hM hN j inj full hw hw' tree.skolem.params
  have dom := image_product_l (hEN:=hN.1) (hPN:=KP.exists_pair (ZF.modelsKP hN)) j inj full tree.aug_domain
  have op := image_function_l (hEN:=hN.1) (hPN:=KP.exists_pair (ZF.modelsKP hN)) j inj full tree.aug_graph
  have letters := image_product_l (hEN:=hN.1) (hPN:=KP.exists_pair (ZF.modelsKP hN)) j inj full tree.letters
  have left := image_function_l (hEN:=hN.1) (hPN:=KP.exists_pair (ZF.modelsKP hN)) j inj full tree.left
  have right := image_function_l (hEN:=hN.1) (hPN:=KP.exists_pair (ZF.modelsKP hN)) j inj full tree.right
  have seq := image_fseq_l hM hN j inj full hw hw' tree.sequences
  have coords v x l (hv : N.mem v (j Y)) (pair : KPair_d N v x l) :
      Rd_entry_d v x (j d) ∧ Rd_entry_d v l (j h) := by
    obtain ⟨v₀,hv₀,rfl⟩ := (full Y v).mp hv
    obtain ⟨x₀,l₀,pair₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP hM) hN.1 j inj full pair
    have edge := image_entry_iff_l j inj full (KP.exists_pair (ZF.modelsKP hM)) hN.1
    have reads := tree.coordinates v₀ x₀ l₀ hv₀ pair₀
    exact ⟨(edge v₀ x₀ d).mp reads.1,(edge v₀ l₀ h).mp reads.2⟩
  obtain ⟨v,fv,run⟩ := cl_witness_l hN hw' positions tasks index params dom op sub closed fe onto
  obtain ⟨q,fq,de,hv⟩ := cl_pair_word_l hN letters left right coords (fe.mono_target_l sub) fv
  exact ⟨q,fq,cl_tree_branch_l hN left right seq nodes fq de hv run,de⟩

#print axioms GoodSh_tree_d.image_closed_branch
end UltimateL.HODSeat.UBScaleSource
