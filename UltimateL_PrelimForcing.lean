import UltimateL_PrelimZFC

/-!
# Internal coding of the order in Definition 2.4

Build the actual set of ordered pairs and the upstream forcing-order
certificate. This construction works on *any* set of model objects C.
Identifying a particular C with the elementary X* conditions is separate.
-/

namespace UltimateL.Prelim

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate endExtensionCode / endExtensionFormula (δ Y X) in M using I :=
  ⟪X ⊆ Y ∧ ∀ x ∈ Y, (∃ β ∈ X, β ∈ δ ∧ ∃ U, V_d(β, U) ∧ x ∈ U) → x ∈ X⟫

theorem endExtensionCode_iff (δ Y X : M.Domain) :
    endExtensionCode I δ Y X ↔ EndExt M δ (V_d I) Y X :=
  ⟨fun h => ⟨h.1, fun x low hy => h.2 x hy low⟩,
    fun h => ⟨h.1, fun x hy low => h.2 x low hy⟩⟩

omit I in
theorem endExt_graph (zf : M.Models ZF) (δ C : M.Domain) :
    ∃ R, (∀ Y X, Entry_d M Y X R ↔
      M.mem Y C ∧ M.mem X C ∧ EndExt M δ (V_d (kp_pair_l (ZF.modelsKP zf))) Y X) ∧
      Cond_order_d M C R C ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP zf)) R C := by
  let J := kp_pair_l (ZF.modelsKP zf)
  obtainₛ R, rel, read := ⟪Y, X ∈ C | endExtensionCode(δ, Y, X)⟫ using J
  have graph (Y X) : Entry_d M Y X R ↔
      M.mem Y C ∧ M.mem X C ∧ EndExt M δ (V_d J) Y X :=
    (read Y X).trans (and_congr Iff.rfl (and_congr Iff.rfl (endExtensionCode_iff J δ Y X)))
  refine ⟨R, graph, ⟨?_, ?_, ?_⟩, rel⟩
  · exact fun X hx => (graph X X).mpr ⟨hx, hx, EndExt.refl M _ _ X⟩
  · exact fun Z Y X hz _ hx zy yx => (graph Z X).mpr
      ⟨hz, hx, ((graph Z Y).mp zy).2.2.trans ((graph Y X).mp yx).2.2⟩
  · exact fun X _ h => (KP.mem_irrefl_d (ZF.modelsKP zf) C ((graph X C).mp h).2.1).elim

end UltimateL.Prelim
