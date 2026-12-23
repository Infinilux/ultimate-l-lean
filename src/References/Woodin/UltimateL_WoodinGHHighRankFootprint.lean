import UltimateL_WoodinGHLeastHitHeight
import UltimateL_WoodinGHPrincipalRankExclusion
import UltimateL_WoodinGHProtectedRootRequirements

/-! A limit rank above omega retains all real sets in the larger
carrier. This puts a necessary restriction on the choice of carrier,
independently of the syntax, assignments or ordinal parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable {p b t H β W : M.Domain} (ry : Rd_closed_d Y) (wy : M.mem w Y)
    (frame : GhCutFrame Z Y w q x α X E)

variable {θ f g I L : M.Domain}
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ok : M.IsOrdinal κ)
    (early : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ) (pres : GhPresented Z w R θ A)
    (lim : M.IsLimitOrdinal α) (wa : M.mem w α)
    (xy : M.mem X Y) (rank : Vr_d Y α X) (xu : M.mem X U)

include real ty lim wa xy rank in
theorem gh_high_rank_contains_real_sets (ry' : M.mem R Y)
    (hr : M.MemberSubset H R) (hy : M.mem H Y) : M.mem H X := by
  have wx := rank.ordinal_subset_l Z ty xy w wa
  have rx : M.mem R X := by
    apply rank.relations_mem_l ty xy lim wx wx ry'
    intro u ur
    exact (fn0_of_function_l K ((real.2 u).mp ur)).1
  exact rank.subset_mem_l ty xy rx hy hr

include real ty lim wa xy rank xu in
theorem gh_high_rank_no_new_real_sets (tu : M.TransitiveSet U) (ry' : M.mem R Y)
    (hr : M.MemberSubset H R) (hy : M.mem H Y) : M.mem H U :=
  tu X xu H (gh_high_rank_contains_real_sets Z real ty lim wa xy rank ry' hr hy)

include real ad dc th idx ok early bad ar seed ju pres ty lim wa xy rank xu in
theorem gh_high_rank_all_presented (ry' : M.mem R Y)
    (hr : M.MemberSubset H R) (hy : M.mem H Y) : GhPresented Z w R θ H := by
  have reg := gh_exit_regular Z real ad dc th ok early bad
  obtain ⟨b,bk,T,jt,xt⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 X).mp xu
  have native := gh_presented_jensen_below_first_exit Z real ad dc th idx ok early bad
    ar seed pres bk ⟨ok.mem bk,jt⟩
  have ht := ja_transitive_l S P₀ seed.transitive jt X xt H
    (gh_high_rank_contains_real_sets Z real ty lim wa xy rank ry' hr hy)
  exact gh_native_carrier_real_section_presented Z real ad dc th idx native ht hr

include ok bad in
theorem gh_presented_original_coincidence
    (gap : GhIndexedGap Z w R θ I x f g) (orig : GhOriginalSeed (M:=M) R x B T Y)
    (bp : GhPresented Z w R θ B) : GhExitModelCoincidence Z w R θ x f g := by
  obtain ⟨D,V,dr,v,all⟩ := gap.generator
  obtain ⟨P,W,point⟩ := gh_principal_point_of_od Z gap.real gap.dc gap.theta dr v all gap.finite
    gap.minimum gap.xr gap.od
  apply (gh_coincidence_iff_principal_and_failure Z gap point).mpr
  refine ⟨?_,κ,ok,bad⟩
  apply (gh_principal_presented_iff_good_seed Z gap.real gap.ad gap.dc gap.theta gap.finite point).mpr
  have root := gh_original_seed_native Z gap.real orig
  obtain ⟨br,t,tr,ready,_⟩ := orig
  exact ⟨B,T,bp,br,t,decode,decode_closed,
    (gh_named_root_iff_named_generator Z gap.real gap.theta t gap.xr decode decode_closed).mpr
      ⟨B,T,Y,t.contains_left Z,br,t,tr,ready,root⟩⟩

include ok early bad ar seed ju pres lim wa xy rank xu in
theorem gh_high_rank_forces_coincidence
    (gap : GhIndexedGap Z w R θ I x f g) (orig : GhOriginalSeed (M:=M) R x B T Y) :
    GhExitModelCoincidence Z w R θ x f g := by
  have bp := gh_high_rank_all_presented Z gap.real ar seed ju orig.2.2.1 gap.ad gap.dc gap.theta
    gap.idx ok early bad pres lim wa xy rank xu orig.members.2.2 orig.1 orig.members.1
  exact gh_presented_original_coincidence Z ok bad gap orig bp

#print axioms gh_high_rank_contains_real_sets
#print axioms gh_high_rank_no_new_real_sets
#print axioms gh_high_rank_all_presented
#print axioms gh_presented_original_coincidence
#print axioms gh_high_rank_forces_coincidence
end UltimateL.Intro.RankMarker
