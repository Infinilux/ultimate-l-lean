import UltimateL_WoodinSTConeOrder

/-! Close the cone-quotient comparison in the very same presented
pointclass. This uses real quantifiers only; the independent inputs
are the local comparison and the relative constructibility relation,
not a prewellordering of product length. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ S C P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

def GhSTLocalTest (w R θ P : M.Domain) : Prop :=
  ∀ {i x j y}, GhRealName (M:=M) w i → GhRealName (M:=M) w x →
    GhRealName (M:=M) w j → GhRealName (M:=M) w y →
      GhPointclass Z w R θ (fun u => GhSTLocalLt (M:=M) P (i u) (x u) (j u) (y u))

variable (inner : GhBinaryTest Z w R θ (GhSIn (M:=M) S))
    (rangeTest : GhBinaryTest Z w R θ (fun c x => Rd_entry_d c x C))
    (localTest : GhSTLocalTest Z w R θ P)
    {c i e j t a x : M.Domain → M.Domain}

include real ad dc th inner rangeTest in
theorem gh_st_pool_test (nc : GhRealName (M:=M) w c) (nt : GhRealName (M:=M) w t)
    (nx : GhRealName (M:=M) w x) :
    GhPointclass Z w R θ (fun u => GhSTPool (M:=M) S R C (c u) (t u) (x u)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  apply gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th (inner nt nx) (inner nx nt))
  apply gh_pc_or Z real ad dc th (rangeTest nc nx)
  apply gh_pc_not Z real ad dc th
  apply gh_pc_ex Z real ad dc th co (body:=fun u y =>
    (GhSIn S (t u) y ∧ GhSIn S y (t u)) ∧ Rd_entry_d (c u) y C)
  have nl := gh_real_comp Z real nt co.1
  exact gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th
    (inner nl co.2.1) (inner co.2.1 nl)) (rangeTest (gh_real_comp Z real nc co.1) co.2.1)

include real ad dc th inner rangeTest localTest in
set_option maxHeartbeats 2400000 in
theorem gh_st_lower_test (nc : GhRealName (M:=M) w c) (ni : GhRealName (M:=M) w i)
    (ne : GhRealName (M:=M) w e) (nj : GhRealName (M:=M) w j) (nt : GhRealName (M:=M) w t) :
    GhPointclass Z w R θ (fun u => GhSTLower (M:=M) R S P C (c u) (i u) (e u) (j u) (t u)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  apply gh_pc_ex Z real ad dc th co (body:=fun u x =>
    GhSTPool (M:=M) S R C (c u) (t u) x ∧ ∀ y, M.mem y R →
      GhSTPool (M:=M) S R C (e u) (t u) y → GhSTLocalLt (M:=M) P (i u) x (j u) y)
  have pair := gh_real_comp Z real co.1 co.1
  apply gh_pc_and Z real ad dc th (gh_st_pool_test Z real ad dc th @inner @rangeTest
    (gh_real_comp Z real nc co.1) (gh_real_comp Z real nt co.1) co.2.1)
  apply gh_pc_all Z real ad dc th co (body:=fun u y =>
    GhSTPool (M:=M) S R C (e (l u)) (t (l u)) y →
      GhSTLocalLt (M:=M) P (i (l u)) (r u) (j (l u)) y)
  exact gh_pc_imp Z real ad dc th (gh_st_pool_test Z real ad dc th @inner @rangeTest
    (gh_real_comp Z real ne pair) (gh_real_comp Z real nt pair) co.2.1)
    (localTest (gh_real_comp Z real ni pair) (gh_real_comp Z real co.2.1 co.1)
      (gh_real_comp Z real nj pair) co.2.1)

include real ad dc th inner rangeTest localTest in
set_option maxHeartbeats 2300000 in
theorem gh_st_cone_test (nc : GhRealName (M:=M) w c) (ni : GhRealName (M:=M) w i)
    (ne : GhRealName (M:=M) w e) (nj : GhRealName (M:=M) w j) :
    GhPointclass Z w R θ (fun u => GhSTConeLt (M:=M) R S P C (c u) (i u) (e u) (j u)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  apply gh_pc_ex Z real ad dc th co (body:=fun u s =>
    ∀ v, M.mem v R → GhSIn S v s →
      GhSTLower (M:=M) R S P C (c u) (i u) (e u) (j u) v)
  apply gh_pc_all Z real ad dc th co (body:=fun u v =>
    GhSIn S v (r u) →
      GhSTLower (M:=M) R S P C (c (l u)) (i (l u)) (e (l u)) (j (l u)) v)
  have pair := gh_real_comp Z real co.1 co.1
  exact gh_pc_imp Z real ad dc th (inner co.2.1 (gh_real_comp Z real co.2.1 co.1))
    (gh_st_lower_test Z real ad dc th @inner @rangeTest @localTest (gh_real_comp Z real nc pair)
      (gh_real_comp Z real ni pair) (gh_real_comp Z real ne pair) (gh_real_comp Z real nj pair) co.2.1)

#print axioms gh_st_pool_test
#print axioms gh_st_lower_test
#print axioms gh_st_cone_test
end UltimateL.Intro.RankMarker
