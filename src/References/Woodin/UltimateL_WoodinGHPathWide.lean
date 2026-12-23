import UltimateL_WoodinGHPathAggregate
import UltimateL_WoodinGHThinIndexed

/-! The omitted real of the indexed gap escapes every countable
HC section with any countable ordinal parameter. No enumeration of
that parameter in HOD is assumed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (idx : Kc_index_d J w f g)
variable (ψ : Kh_form_m 2)

variable (wide : GhThinWide Z w R x) (xr : M.mem x R)
variable (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)

include real ad dc ez wide xr oq qh in
theorem gh_path_not_small (ok : Kh_truth_d z (Kh_counted_d w) ψ (fun i => [x,q].get i)) :
    ¬ GhPathSmall Z ψ w R z q := by
  intro small
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  have eq : z = o := Z.1.eq_of_same_members _ _ fun a =>
    ⟨fun h => (ez _ h).elim,fun h => (empty _ h).elim⟩
  subst o
  obtain ⟨D,size,read,_⟩ := gh_path_combined Z real ad dc ez ow ψ
  have yes := (gh_path_aggregate Z real (x:=x) (z:=z) ψ).mpr
    ⟨xr,q,qh,(gh_path_filter Z real ψ xr qh).mpr ⟨ok,oq,small⟩⟩
  obtain ⟨y,hit,out⟩ := wide _ z ez yes D size
  exact out ((read y).mpr hit)

include real ad dc ez wide xr oq qh in
set_option maxHeartbeats 1400000 in
theorem gh_path_wide (ok : Kh_truth_d z (Kh_counted_d w) ψ (fun i => [x,q].get i))
    {D : M.Domain} (small : M.CardinalLessOrEqual J D w) :
    ∃ y, M.mem y R ∧ ¬ M.mem y D ∧ ¬ Od_d y ∧
      Kh_truth_d z (Kh_counted_d w) ψ (fun i => [y,q].get i) := by
  obtainₛ O,od := ⟪y ∈ R | Od_d(y)⟫
  have os := gh_od_reals_countable Z real ad dc (D:=O)
    (fun y h => ((od y).mp h).1) (fun y h => ((od y).mp h).2)
  obtainₛ U,both := ⟪D ∪ O⟫
  obtain ⟨_,cnt⟩ := ZF.countable_union_two_l J Z real.1 small os both
  obtain ⟨B,read⟩ := gh_thin_set Z ψ (w:=w) (r:=R) (e:=z) (c:=q)
  apply Classical.byContradiction
  intro no
  have sub : M.MemberSubset B U := by
    intro y yb
    obtain ⟨yr,yes⟩ := (read y).mp yb
    apply (both y).mpr
    by_cases yd : M.mem y D
    · exact .inl yd
    exact .inr ((od y).mpr ⟨yr,Classical.byContradiction fun h => no ⟨y,yr,yd,h,yes⟩⟩)
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J sub
  exact gh_path_not_small Z real ad dc ez ψ wide xr oq qh ok
    ⟨B,ZF.exists_compositionInjection Z J inc cnt,read⟩

#print axioms gh_path_not_small
#print axioms gh_path_wide
end UltimateL.Intro.RankMarker
