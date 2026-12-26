import UBBooleanInit
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
open YesMetaZFC.Model.Forcing.Internal
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal LargeCardinal Descriptive Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.WeakCollapse UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
/-- Reused word-for-word from the repository's gh_constructible_word_dictionary.
This is ordinary constructibility of the entire finite word space. -/
theorem boolean_word_dictionary {w α Q F : M.Domain} (hw : M.IsOmega w)
    (oa : M.IsOrdinal α) (prod : M.IsCartesianProduct I Q w α)
    (fs : Fseq_space_d I w Q F) :
    L_d Q ∧ L_d F ∧ ∃ τ h, M.IsOrdinal τ ∧ L_d h ∧
      M.IsSetBijectionFromTo I h τ F := by
  let L := l_model_l (ZF.models_kpi_l Z)
  let W := l_model_zf_l Z
  let k := ZF.modelsKP W
  let e : FullMap L M :=
    ⟨Subtype.val, fun _ _ eq => Subtype.ext eq, fun x y =>
      ⟨fun hy => ⟨⟨y,l_transitive_l (ZF.models_kpi_l Z) x.property hy⟩,hy,rfl⟩,
       fun ⟨_,hy,eq⟩ => eq ▸ hy⟩⟩
  obtain ⟨w₀,hw₀⟩ := ZF.exists_omega W
  obtain rfl : w=e.map w₀ := hw.eq_l Z.1
    (image_omega_kp_l e.map e.inj e.full W K hw₀)
  let a : L.Domain := ⟨α,l_ordinal_l (ZF.models_kpi_l Z) oa⟩
  obtain ⟨q,hq⟩ := ZF.exists_cartesianProduct W (kp_pair_l k) w₀ a
  have pq : M.IsCartesianProduct I (e.map q) (e.map w₀) α :=
    image_product_l e.map e.inj e.full hq
  obtain rfl : Q = e.map q := Z.1.eq_of_same_members _ _ fun i => (prod i).trans (pq i).symm
  obtain ⟨f,hf⟩ := ZF.fseq_space_exists_l (kp_pair_l k) W hw₀ q
  have sf := image_fseq_l W Z e.map e.inj e.full hw₀ hw hf
  obtain rfl : F = e.map f := Z.1.eq_of_same_members _ _ fun i => (fs i).trans (sf i).symm
  obtain ⟨τ,ct,h,bij⟩ := ZFC.cardinal_rep_l (kp_pair_l k) (l_model_zfc_l Z) f
  exact ⟨q.property,f.property,e.map τ,e.map h,
    (KP.kp_ord_image_l k K e.map e.inj e.full).mp ct.1,h.property,
    KP.kp_bijection_image_l k K e.map e.inj e.full bij⟩


include Z in
theorem suslin_boolean_diagram {w R Λ Y F T : M.Domain}
    (dc : Dc_d I w) (real : Baire_d I w R)
    (oΛ : M.IsOrdinal Λ) (pair : M.IsCartesianProduct I Y w Λ)
    (fs : Fseq_space_d I w Y F) (tree : Tree_d F T) :
    ∃ κ U E N L p, M.IsOrdinal κ ∧ M.MemberSubset U κ ∧ M.mem p U ∧ Wf_rel_d U E ∧
      ∀ x, M.mem x R → ∀ V, Bsem_d I U E N L x V →
        (M.mem p V ↔ Tp_projection_d I w w Y F T x) := by
  obtain ⟨_,_,τ,h,oτ,_,bij⟩ := boolean_word_dictionary Z real.1 oΛ pair fs
  exact suslin_boolean_diagram_of_dictionary Z real.1 dc real pair fs tree bij oτ
#print axioms suslin_boolean_diagram
end UltimateL.HODSeat.UBScaleSource
