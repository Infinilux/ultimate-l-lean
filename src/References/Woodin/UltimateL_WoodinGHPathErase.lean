import UltimateL_WoodinGHPathWide
import UltimateL_WoodinGHThinOrdinalCover

/-! The empty-oracle instances of the ordinal erasure lemmas use the
ranked path argument in place of a general union principle. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R D e q x : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (ψ : Kh_form_m 2) (empty : ∀ a, ¬ M.mem a e)

include real ad dc empty in
theorem gh_thin_erased_small_of_ad
    (read : ∀ y, M.mem y D ↔ GhThinRead (M:=M) (ghThinOrdErase ψ) w R e w y) :
    M.CardinalLessOrEqual J D w := by
  obtain ⟨A,_,⟨U,h,_,_,cover⟩,law,_⟩ := gh_path_joint_hod Z real ad dc empty ψ
  have eq : D = A := Z.1.eq_of_same_members _ _ fun y => (read y).trans (law y).symm
  subst D
  exact gh_thin_small Z real.1 ⟨U,h,cover⟩

include real ad dc empty in
theorem gh_thin_wide_no_ordinal_cap_of_ad
    (wide : GhThinWide Z w R x) (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (hit : GhThinRead (M:=M) ψ w R e q x) (small : M.CardinalLessOrEqual J D w)
    (cover : ∀ y, GhThinRead (M:=M) ψ w R e q y → M.mem y D) : False := by
  obtain ⟨y,yr,out,_,test⟩ :=
    gh_path_wide Z real ad dc empty ψ wide hit.1 oq qh hit.2 small
  exact out (cover y ⟨yr,test⟩)

#print axioms gh_thin_erased_small_of_ad
#print axioms gh_thin_wide_no_ordinal_cap_of_ad
end UltimateL.Intro.RankMarker
