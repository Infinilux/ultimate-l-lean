import UltimateL_WoodinGHSlidingWindow
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


variable (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (height : ∀ i, M.mem i β ↔ M.mem i U ∧ M.IsOrdinal i)
    (cross : LimitCrossValues_d β U)

include Z tr lim lev height cross in
theorem gh_sliding_all_windows (zb : M.mem ζ β) (db : M.mem d β)
    (jq : Ja_d S d Q) :
    ∃ h D, M.mem h β ∧ M.mem ζ h ∧ M.IsLimitOrdinal h ∧ Ja_d S h D ∧
      ∀ R, M.mem R Q → ∀ η F W, M.mem η ζ → M.IsSetFunctionFromTo J F R η →
        M.IsSetSurjectiveOnto J F R η → M.mem W Q →
        (∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y)) →
          M.mem F D := by
  have tq := ja_transitive_l S P₀ tr jq.2
  have tu := ja_transitive_l S P₀ tr lev.2
  have oz := lim.1.mem zb
  obtain ⟨h,hb,hh⟩ := gh_nested_height_ready Z tq lim lev tu height cross
    (ja_mem_l S P₀ db jq.2 lev.2) zb
  obtain ⟨lh,zh⟩ := gh_nested_height_lim Z tq oz hh
  have dh := gh_nested_height_base Z tq jq.1 (ja_ordinal_subset_l P₀ tr jq.1 jq.2) oz hh
  obtain ⟨D,jd⟩ := ja_value_exists_l S P₀ h
  refine ⟨h,D,hb,zh,lh,⟨lh.1,jd⟩,?_⟩
  intro R rq η F W ez fn onto wq cmp
  have rd := ja_mono_l S P₀ (lh.1.transitive d dh) jq.2 jd R rq
  have eb := lim.1.transitive ζ zb η ez
  have oe := oz.mem ez
  have lift := fun {a} (ab : M.mem a β) (sa : M.MemberSubset a η) =>
    gh_sliding_plate_step Z oe fn onto cmp tr lim lev height cross db jq.2 wq rq ab sa
  have plate : GhOrdinalPlate (M:=M) S Q R F η := by
    refine (lift eb (fun _ i => i) ?_).1
    intro j je
    obtainₛ V,cut := ⟪i ∈ η | ¬ GhOrdinalPlate(S,Q,R,F,i)⟫
    apply Classical.byContradiction
    intro no
    obtain ⟨i,iv,first⟩ := KP.mem_minimal_exists_d K ⟨j,(cut j).mpr ⟨je,no⟩⟩
    obtain ⟨ie,miss⟩ := (cut i).mp iv
    apply miss
    refine (lift (lim.1.transitive η eb i ie) (oe.transitive i ie) ?_).1
    exact fun k ki => Classical.byContradiction fun h =>
      first k ((cut k).mpr ⟨oe.transitive i ie k ki,h⟩) ki
  obtain ⟨G,gd,read⟩ := gh_ordinal_plate_below Z tq oz ez hh jd plate
  have ed := ja_ordinal_subset_l P₀ tr lh.1 jd η (lh.1.transitive ζ zh η ez)
  exact gh_sliding_trim Z lh tr ⟨lh.1,jd⟩ rd ed gd fn read


#print axioms gh_sliding_all_windows
end UltimateL.Intro.RankMarker
