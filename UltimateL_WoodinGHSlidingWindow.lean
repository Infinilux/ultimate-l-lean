import UltimateL_WoodinGHSlidingPrefix
import UltimateL_WoodinGHSlidingRelation
import UltimateL_WoodinGHSlidingLevel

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

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

include Z in
/-- A proper limit block above a prescribed cut containing all the
specified parameters. Reconstructed independently from the nested
height bounds; no extra reflection or choice in U. -/
theorem gh_sliding_upper
    (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (height : ∀ i, M.mem i β ↔ M.mem i U ∧ M.IsOrdinal i)
    (cross : LimitCrossValues_d β U) (zb : M.mem ζ β)
    (l : List M.Domain) (data : ∀ y ∈ l, M.mem y U) :
    ∃ h D, M.mem h β ∧ M.mem ζ h ∧ M.IsLimitOrdinal h ∧ Ja_d S h D ∧
      ∀ y ∈ l, M.mem y D := by
  obtain ⟨d,db,Q,jq,all⟩ := gh_support_finite Z lim lev l data
  have tq := ja_transitive_l S P₀ tr jq.2
  have tu := ja_transitive_l S P₀ tr lev.2
  have oz := lim.1.mem zb
  obtain ⟨h,hb,hh⟩ := gh_nested_height_ready Z tq lim lev tu height cross
    (ja_mem_l S P₀ db jq.2 lev.2) zb
  obtain ⟨lh,zh⟩ := gh_nested_height_lim Z tq oz hh
  have dh := gh_nested_height_base Z tq jq.1 (ja_ordinal_subset_l P₀ tr jq.1 jq.2) oz hh
  obtain ⟨D,jd⟩ := ja_value_exists_l S P₀ h
  exact ⟨h,D,hb,zh,lh,⟨lh.1,jd⟩,fun y hy =>
    ja_mono_l S P₀ (lh.1.transitive d dh) jq.2 jd y (all y hy)⟩

#print axioms gh_sliding_upper
end UltimateL.Intro.RankMarker
