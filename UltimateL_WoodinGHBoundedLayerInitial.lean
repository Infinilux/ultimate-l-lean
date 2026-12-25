import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Ord.Natural
import UltimateL_WoodinGHBoundedLayerReady

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable (hw : M.IsOmega w) (wk : M.mem w κ) (card : M.IsCardinal J κ)

/- In ZF every product of two ordinals below an uncountable initial
ordinal is still below it. No regularity assumption. -/
include Z hw wk card in
theorem gh_layer_product_small (ak : M.mem a κ) (ik : M.mem i κ)
    (mul : M.IsOrdinalMultiplication J h a i) : M.mem h κ := by
  obtain ⟨ν,nk,inf,⟨F,fi⟩,⟨G,gi⟩⟩ := ZF.common_cardinal_l J Z card.1 wk ak ik
  obtainₛ X,xp := ⟪a × i⟫ using J
  obtainₛ Y,yp := ⟪ν × ν⟫ using J
  obtain ⟨p,pi⟩ := ZF.exists_cartesianProductInjection Z J xp yp fi gi
  obtain ⟨q,qi⟩ := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z J
    ⟨inf.1,Structure.Equinumerous.refl Z J ν⟩ yp
    (ZF.infiniteCardinal_selfMultiplication Z J hw (ZF.omega_cardinal_l J Z hw) inf)
  have eq := ZF.equinumerous_cartesianProduct_ordinalMultiplication Z J
    (card.1.mem ak) (card.1.mem ik) xp mul
  obtain ⟨r,ri⟩ := eq.symm Z J
  obtain ⟨s,si⟩ := ZF.exists_compositionInjection Z J ri.1 pi
  obtain ⟨u,ui⟩ := ZF.exists_compositionInjection Z J si qi
  have oh := ZF.ordinalMultiplication_isOrdinal Z J (card.1.mem ak) (card.1.mem ik) mul
  suffices bad : M.MemberSubset κ h → False by
    rcases KP.ordinal_trichotomy_l K oh card.1 with e|lt|gt
    · exact (bad (e ▸ fun _ => id)).elim
    · exact lt
    · exact (bad (oh.transitive κ gt)).elim
  intro sub
  obtain ⟨l,li⟩ := ZF.exists_inclusionInjection Z J sub
  exact ZF.cardinal_not_le_member_l J Z card nk (ZF.exists_compositionInjection Z J li ui)

include Z hw wk card in
theorem gh_layer_omega_initial : M.IsOrdinalMultiplication J κ w κ := by
  have ow := hw.isOrdinal K
  have inf : M.IsInfiniteCardinal J w κ :=
    ⟨card,ZF.exists_inclusionInjection Z J (card.1.transitive w wk)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw) inf
  obtain ⟨h,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z J w card.1
  rcases ZF.ordinalMultiplication_right_eq_or_mem Z J ow (hw.isLimitOrdinal K).2.1 card.1 mul with rfl|kh
  · exact mul
  obtain ⟨V,read,u⟩ := (ZF.ordinalMultiplication_limit_iff Z J ow lim).mp mul
  obtain ⟨v,vV,kv⟩ := (u κ).mp kh
  obtain ⟨i,ik,mi⟩ := (read v).mp vV
  exact (KP.mem_irrefl_d K κ (card.1.transitive v (gh_layer_product_small Z hw wk card wk ik mi) κ kv)).elim

#print axioms gh_layer_product_small
#print axioms gh_layer_omega_initial
end UltimateL.Intro.RankMarker
