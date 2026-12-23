import UltimateL_WoodinGHCutPairOrder

/-! Closure of the genuine regular endpoint under the canonical ordinal
pairing. The conclusion includes all order and collapse witnesses for use
inside a transitive carrier. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {U : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (tr : M.TransitiveSet S)
    (ju : Ja_d (M:=M) S κ U)

variable {D R t p c : M.Domain}

def GhCutPairData (U a b c : M.Domain) : Prop :=
  M.mem a U ∧ M.mem b U ∧ M.mem c U ∧
    ∃ t, M.mem t U ∧ ∃ p, M.mem p U ∧ ∃ X, M.mem X U ∧ ∃ R, M.mem R U ∧
      ∃ D, M.mem D U ∧ ∃ F, M.mem F U ∧ KPair_d M p a b ∧ M.IsOrdinal t ∧
      M.IsCanonicalOrdinalPairOrder J R X t ∧ M.mem p X ∧ M.IsPredecessorSet J D R X p ∧
      M.IsWellOrderCollapseFunction J F R X D ∧ M.IsRangeOf J c F

include hw wk reg tr ju in
set_option maxHeartbeats 1500000 in
theorem gh_cut_pair (ak : M.mem a κ) (bk : M.mem b κ) (pair : Oc_pair_d J a b c) :
    M.mem c κ ∧ GhCutPairData Z U a b c := by
  have oc := (oc_pair_types_l J Z pair).2.2
  obtain ⟨_,p,pab,op⟩ := pair
  obtain ⟨t,tk,at',bt,_⟩ := gh_club_larger Z hw wk reg tr ak bk
  have ot := reg.isCardinal.1.mem tk
  have sub := ja_ordinal_subset_l P₀ tr reg.isCardinal.1 ju.2
  have tu := sub t tk
  obtain ⟨X,xu,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z reg.isLimitOrdinal ju) tu tu
  have px := (prod p).mpr ⟨a,at',b,bt,pab⟩
  obtain ⟨R,order,_⟩ := ZF.exists_canonicalOrdinalPairWellOrder Z J ot prod
  obtain ⟨D,F,pred,collapse,ran⟩ := oc_at_value_l J Z ot order px op
  have ru := gh_cut_order_mem Z reg tr ju tu xu order
  have pu := ja_transitive_l S P₀ tr ju.2 X xu p px
  have du := gh_cut_pred_mem Z reg tr ju pu xu ru pred
  have ck := gh_cut_grid_range Z reg tk prod collapse ran oc
  have fu := gh_cut_collapse Z hw wk reg tr ju du ru ck collapse ran
  exact ⟨ck,sub a ak,sub b bk,sub c ck,t,tu,p,pu,X,xu,R,ru,D,du,F,fu,
    pab,ot,order,px,pred,collapse,ran⟩

include hw wk reg tr ju in
theorem gh_cut_pair_exists (ak : M.mem a κ) (bk : M.mem b κ) :
    ∃ c, M.mem c κ ∧ Oc_pair_d J a b c ∧ GhCutPairData Z U a b c := by
  obtain ⟨c,pair⟩ := oc_pair_exists_l J Z (reg.isCardinal.1.mem ak) (reg.isCardinal.1.mem bk)
  obtain ⟨ck,data⟩ := gh_cut_pair Z hw wk reg tr ju ak bk pair
  exact ⟨c,ck,pair,data⟩

#print axioms gh_cut_pair
#print axioms gh_cut_pair_exists
end UltimateL.Intro.RankMarker
