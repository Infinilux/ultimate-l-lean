import UltimateL_WoodinGHPackLimit

/-! Recover the full assignment space at the regular cut from the rank
alone whenever its height is the successor of an infinite limit. -/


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

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D L P W V β f g y u l m d : M.Domain}

include real wk reg seed ju in
set_option maxHeartbeats 1900000 in
theorem gh_pack_successor (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (uy : M.MemberSubset U Y)
    (rank : Vr_d Y α X) (suc : M.SuccessorOf α β) (lim : M.IsLimitOrdinal β)
    (wb : M.MemberSubset w β) (space : GhRelativeAssignments Z Y w X E)
    (xu : M.mem X U) : M.mem E U := by
  have tr := seed.transitive
  have xy := uy X xu
  have tx := rank.transitive_l ty xy
  obtain ⟨b,L,lb,lev,lu,wl,xl⟩ := gh_pack_level Z real wk reg seed ju xu
  have tl := ja_transitive_l S P₀ tr lev.2
  have ly := uy L lu
  have wu := ja_ordinal_subset_l P₀ tr ju.1 ju.2 w wk
  obtain ⟨P,pl,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lb lev) wl xl
  refine gh_pack_bounded_space Z ty ly reg.isLimitOrdinal tr ju wu xu lu space ?_
  intro f fe
  have fy := ty E space.1 f fe
  have ff := (space.2 f fy).mp fe
  obtain ⟨H,hy,code⟩ := gh_pack_graph Z ty ry ly tl wl xl pl prod fy ff
  have hx := gh_pack_limit_code Z ty ry xy rank suc lim wb hy code
  exact gh_pack_unpack Z tx lb tr lev wl xl pl prod ff code (tl X xl H hx)

include real wk reg ar seed ju in
theorem gh_pack_successor_hit (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (uy : M.MemberSubset U Y)
    (frame : GhCutFrame Z Y w q x α X E) (suc : M.SuccessorOf α β)
    (lim : M.IsLimitOrdinal β) (wb : M.MemberSubset w β) (xu : M.mem X U) :
    M.mem E U ∧ M.mem q κ ∧ GhFixedHit (M:=M) U q x := by
  have eu : M.mem E U := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rank,_,_,_,_,space,_⟩ := frame
    exact gh_pack_successor Z real wk reg seed ju ty ry uy rank suc lim wb space xu
  obtain ⟨_,qk,_,hit⟩ := gh_cut_frame_down Z real wk reg ar seed ju ty uy frame xu eu
  exact ⟨eu,qk,hit⟩

#print axioms gh_pack_successor
#print axioms gh_pack_successor_hit
end UltimateL.Intro.RankMarker
