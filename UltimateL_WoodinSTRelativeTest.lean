import UltimateL_WoodinSTBoundedRelative

/-! No membership relation in a variable inner model is postulated:
read the real trace of L[S,x] exactly through one fixed hereditary
carrier and descend its bounded test to the original real parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ f g U η H S ξ P F Y : M.Domain}
   (real : Baire_d J w R) (idx : Kc_index_d J w f g)
   (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
   (card : M.IsCardinal J η) (we : M.mem w η)
   (hh : H_d J η H) (xe : M.mem ξ η) (sub : M.MemberSubset S ξ)

include real card we hh in
theorem gh_st_real_hereditary : M.MemberSubset R H :=
  fun x xr => gh_st_hereditary_graph Z real.1 card we hh we we ((real.2 x).mp xr)

include real ad dc th card we hh xe sub in
set_option maxHeartbeats 2100000 in
theorem gh_st_atlas_inner {π : M.Domain → M.Domain} (atls : GhSTAtlas Z w R θ H Y P F π) :
    GhBinaryTest Z w R θ (GhSIn (M:=M) S) := by
  have lim := gh_st_hereditary_limit Z real.1 card we
  have sh := ZF.h_subsets_l J Z lim hh (ZF.h_ordinal_l J Z lim hh xe) _ sub
  have wh := ZF.h_ordinal_l J Z lim hh we
  have all := gh_st_real_hereditary Z real card we hh
  have present : GhBinaryTest Z w R θ (fun a b => GhSTInTest (M:=M) H S (π a) (π b)) := by
    intro a b na nb
    let φ : Formula 1 5 := ghSTInTest_m (.bound 0) (.bound 1) (.bound 3) (.bound 4)
    have cl : φ.FreeClosed := ghSTInTest_m_freeClosed _ _ _ _ rfl rfl rfl rfl
    have del : φ.IsDelta0 := gh_st_in_test_delta ..
    let v (z : M.Domain) (i : Fin 2) := [a z,b z].get i
    have nv : GhVariables (M:=M) w v := Fin.cases na (Fin.cases nb (fun i => i.elim0))
    apply gh_pc_congr Z (gh_st_delta_parameters Z real ad dc th atls sh wh (n:=2) φ cl del v nv)
    intro z _
    exact ghSTInTest_sat_l Z Z
      (ghSTPinEnv (M:=M) H S w (fun i => π (v z i))) (.bound 0) (.bound 1) (.bound 3) (.bound 4)
  have literal : GhBinaryTest Z w R θ (GhSTInTest (M:=M) H S) := gh_st_literal_binary Z real ad dc th atls.map atls.edge
    (fun x xr => atls.map.transitive _ atls.hull _ (all _ xr)) atls.rows π atls.read
    (GhSTInTest (M:=M) H S) @present
  intro a b na nb
  apply gh_pc_congr Z (literal na nb)
  intro z zf
  exact gh_st_bounded_relative Z real.1 card we hh xe sub
    (fn0_function_l K (na.2.2 _ zf)) (fn0_function_l K (nb.2.2 _ zf))

include real idx ad dc th card we hh xe sub in
theorem gh_st_relative_test (un : GhSCSUniverse Z w R f g U) (hu : M.mem H U) :
    GhBinaryTest Z w R θ (GhSIn (M:=M) S) := by
  obtain ⟨Y,P,F,π,atls⟩ := gh_st_atlas Z real idx ad dc th un hu
  exact gh_st_atlas_inner Z real ad dc th card we hh xe sub atls

#print axioms gh_st_real_hereditary
#print axioms gh_st_atlas_inner
#print axioms gh_st_relative_test
end UltimateL.Intro.RankMarker
