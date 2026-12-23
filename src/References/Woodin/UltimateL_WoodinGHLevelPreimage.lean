import UltimateL_WoodinGHProjectionLevels
import UltimateL_WoodinGHFirstOmission

/-! A continuous preimage pulls back the entire family of levels without making any choices of their presentations. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
variable (idx : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (er : M.MemberSubset E R) (ar : M.MemberSubset A R)

include real ad dc th idx in
set_option maxHeartbeats 1800000 in
theorem gh_level_preimage (family : GhLevelUnion Z w R θ κ A)
    (cont : Cont_d J I R f) (ip : Ip_d J R f A E) :
    GhLevelUnion Z w R θ κ E := by
  obtain ⟨W,each,law⟩ := family
  obtainₛ V,un := ⟪κ ∪ R⟫
  obtainₛ S,_rel,read := ⟪i,x ∈ V | ∃ y ∈ R, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(i,y,W)⟫ using J
  have eq i (ik : M.mem i κ) x (xr : M.mem x R) :
      Rd_entry_d i x S ↔ ∃ y, M.mem y R ∧ Rd_entry_d x y f ∧ Rd_entry_d i y W :=
    (read i x).trans ((and_iff_right ((un _).mpr (.inl ik))).trans
      (and_iff_right ((un _).mpr (.inr xr))))
  refine ⟨S,?_,?_⟩
  · intro i ik B cell
    obtain ⟨C,h⟩ := gh_index_cell Z R W i
    apply gh_presented_preimage Z real ad dc th idx (each i ik C h) cont
    intro x
    refine (cell x).trans (and_congr_right fun xr => (eq i ik x xr).trans ⟨?_,?_⟩)
    · rintro ⟨y,yr,xy,iy⟩
      exact ⟨y,xy,(h y).mpr ⟨yr,iy⟩⟩
    rintro ⟨y,xy,yc⟩
    obtain ⟨yr,iy⟩ := (h y).mp yc
    exact ⟨y,yr,xy,iy⟩
  intro x
  refine (ip x).trans (and_congr_right fun xr => ⟨?_,?_⟩)
  · rintro ⟨y,xy,ya⟩
    obtain ⟨yr,i,ik,iy⟩ := (law y).mp ya
    exact ⟨i,ik,(eq i ik x xr).mpr ⟨y,yr,xy,iy⟩⟩
  rintro ⟨i,ik,ix⟩
  obtain ⟨y,yr,xy,iy⟩ := (eq i ik x xr).mp ix
  exact ⟨y,xy,(law y).mpr ⟨yr,i,ik,iy⟩⟩

include real ad dc th idx in
theorem gh_level_signed (family : GhLevelUnion Z w R θ κ A)
    (le : GhSignedReducible Z R I E A) :
    GhLevelUnion Z w R θ κ E ∨ ∃ C, Cm_d R E C ∧ GhLevelUnion Z w R θ κ C := by
  rcases le with ⟨_,cont,ip⟩|⟨B,f,comp,cont,ip⟩
  · exact .inl (gh_level_preimage Z real ad dc th idx family cont ip)
  obtainₛ C,cut := ⟪x ∈ R | x ∉ E⟫
  right
  refine ⟨C,cut,gh_level_preimage Z real ad dc th idx family cont ?_⟩
  intro x
  refine (cut x).trans (and_congr_right fun xr => ⟨?_,?_⟩)
  · intro no
    obtain ⟨y,yr,xy⟩ := cont.1.2.2 x xr
    refine ⟨y,xy,Classical.byContradiction fun miss =>
      no ((ip x).mpr ⟨xr,y,xy,(comp y).mpr ⟨yr,miss⟩⟩)⟩
  rintro ⟨y,xy,ya⟩ xe
  obtain ⟨_,z,xz,zb⟩ := (ip x).mp xe
  obtain rfl := cont.1.1.2 _ _ _ xy xz
  exact ((comp y).mp zb).2 ya

include real ad dc th in
theorem gh_level_of_reduction (family : GhLevelUnion Z w R θ κ A)
    (er : M.MemberSubset E R) (red : Reduces (M := M) w R E A) :
    GhLevelUnion Z w R θ κ E := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨f,map,read⟩ := red
  have cont := (gh_continuous_iff_prefix_map Z real idx).mpr map
  apply gh_level_preimage Z real ad dc th idx family cont
  intro x
  constructor
  · intro xe
    obtain ⟨y,yr,xy⟩ := cont.1.2.2 x (er x xe)
    exact ⟨er x xe,y,xy,(read x (er x xe) y yr xy).mp xe⟩
  rintro ⟨xr,y,xy,ya⟩
  exact (read x xr y (cont.1.output_mem_of_pairMember xy) xy).mpr ya

#print axioms gh_level_preimage
#print axioms gh_level_signed
#print axioms gh_level_of_reduction
end UltimateL.Intro.RankMarker
