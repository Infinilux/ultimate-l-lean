import UBScaleOrdinalRecode
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include C in
theorem common_label_surjections {H₀ H₁ : M.Domain}
    (ne₀ : ∃ h, M.mem h H₀) (ne₁ : ∃ h, M.mem h H₁) :
    ∃ Λ f g, M.IsOrdinal Λ ∧
      M.IsSetFunctionFromTo I f Λ H₀ ∧ M.IsSetSurjectiveOnto I f Λ H₀ ∧
      M.IsSetFunctionFromTo I g Λ H₁ ∧ M.IsSetSurjectiveOnto I g Λ H₁ := by
  obtain ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I H₀ H₁
  obtain ⟨l,r,lf,rf,read⟩ := cl_pair_maps_l Z prod
  obtain ⟨Λ,card,bj⟩ := ZFC.cardinal_rep_l I C B
  obtain ⟨e,eb⟩ := bj
  obtain ⟨f,ff,fr⟩ := ZF.fseq_compose_l I Z lf eb.1.1
  obtain ⟨g,gf,gr⟩ := ZF.fseq_compose_l I Z rf eb.1.1
  obtain ⟨a,a₀⟩ := ne₀
  obtain ⟨b,b₁⟩ := ne₁
  refine ⟨Λ,f,g,card.1,ff,?_,gf,?_⟩
  · intro x x₀
    obtain ⟨p,pair⟩ := I.total x b
    have hp := (prod p).mpr ⟨x,x₀,b,b₁,pair⟩
    obtain ⟨i,iw,ip⟩ := eb.2 p hp
    exact ⟨i,iw,(fr.2 i x).mpr ⟨p,ip,(read p x b hp pair).1⟩⟩
  · intro x x₁
    obtain ⟨p,pair⟩ := I.total a x
    have hp := (prod p).mpr ⟨a,a₀,x,x₁,pair⟩
    obtain ⟨i,iw,ip⟩ := eb.2 p hp
    exact ⟨i,iw,(gr.2 i x).mpr ⟨p,ip,(read p a x hp pair).2⟩⟩
include C in
theorem common_ordinal_tree_pair_l {w H₀ H₁ Y₀ Y₁ F₀ F₁ T₀ T₁ : M.Domain}
    (hw : M.IsOmega w)
    (ne₀ : ∃ h, M.mem h H₀) (ne₁ : ∃ h, M.mem h H₁)
    (p₀ : M.IsCartesianProduct I Y₀ w H₀) (p₁ : M.IsCartesianProduct I Y₁ w H₁)
    (sp₀ : Fseq_space_d I w Y₀ F₀) (sp₁ : Fseq_space_d I w Y₁ F₁)
    (tr₀ : Tree_d F₀ T₀) (tr₁ : Tree_d F₁ T₁) :
    ∃ Λ Y F S₀ S₁, M.IsOrdinal Λ ∧ M.IsCartesianProduct I Y w Λ ∧ Fseq_space_d I w Y F ∧
      Tree_d F S₀ ∧ Tree_d F S₁ ∧
      (∀ x, (Tp_projection_d I w w Y F S₀ x ↔ Tp_projection_d I w w Y₀ F₀ T₀ x) ∧
        (Tp_projection_d I w w Y F S₁ x ↔ Tp_projection_d I w w Y₁ F₁ T₁ x)) ∧
      ∀ (N : Structure.{u}) (W : N.Models ZF) (e : CheckedMap M N) (_hw' : N.IsOmega (e.map w)),
        ∀ x, (Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map Y) (e.map F) (e.map S₀) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map Y₀) (e.map F₀) (e.map T₀) x) ∧
        (Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map Y) (e.map F) (e.map S₁) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map Y₁) (e.map F₁) (e.map T₁) x) := by
  obtain ⟨Λ,f,g,oΛ,ff,fo,gf,go⟩ := common_label_surjections C ne₀ ne₁
  obtain ⟨Y,pair⟩ := ZF.exists_cartesianProduct Z I w Λ
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨S₀,s₀,ground₀,image₀⟩ := recode_with_cardinal_surjection Z hw oΛ pair p₀ fs sp₀ tr₀ ff fo
  obtain ⟨S₁,s₁,ground₁,image₁⟩ := recode_with_cardinal_surjection Z hw oΛ pair p₁ fs sp₁ tr₁ gf go
  exact ⟨Λ,Y,F,S₀,S₁,oΛ,pair,fs,s₀,s₁,fun x=>⟨ground₀ x,ground₁ x⟩,
    fun N W e hw' x=>⟨image₀ N W e hw' x,image₁ N W e hw' x⟩⟩
#print axioms common_ordinal_tree_pair_l
end UltimateL.HODSeat.UBScaleSource
