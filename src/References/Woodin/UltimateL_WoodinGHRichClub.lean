import UltimateL_WoodinGHRichPoint

/-! A single formula and a single club suffice in the positive
case. This is the output used in the object-language dichotomy. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ S A x c : M.Domain}
variable (real : Baire_d J w R) (dc : Dc_d J w)
variable (out : BinarySchema 0)

set_option maxHeartbeats 3200000 in
set_predicate GhRichClub / ghRichClub_m (κ S x) in M using Z, Z.1, K :=
  ⟪∃ C, Oc_club_d(κ,C) ∧ ∀ b ∈ C, ∃ U, Relative.ja_value_sat_l(S,b,U) ∧
    Formula.satisfies_isTransitive_iff(U) ∧ S ∈ U ∧ x ∈ U ∧
    binary_pred_anchor_l[ghClubNativeTest] (rowₛ[] , S, U, S) ∧
    binary_pred_anchor_l[out] (rowₛ[] , x, U, x)⟫

include real dc in
set_option maxHeartbeats 2000000 in
theorem gh_rich_club (φ : Kh_form_m 2) (xr : M.mem x R) (oc : M.IsOrdinal c)
    (sc : M.CardinalLessOrEqual J c w) (ar : M.MemberSubset A R)
    (seed : Seed (M:=M) A R S) (hart : M.IsHartogsNumber J κ w)
    (defn : GhHcDefines (M:=M) φ w R c x) :
    GhRichClub (M:=M) (ghHcRootTest (ghHcCompiled φ)) κ S x := by
  obtain ⟨C,club,all⟩ := gh_hc_truth_club Z dc real φ xr oc sc ar seed hart defn
  refine ⟨C,club,fun b bh => ?_⟩
  obtain ⟨U,lev⟩ := ja_value_exists_l S (ZF.models_kpi_l Z) b
  obtain ⟨tu,⟨su,ready⟩,_,root⟩ := all b bh U ⟨hart.1.mem (club.1.1 b bh),lev⟩
  exact ⟨U,lev,tu,su,root.choose,(gh_club_test Z tu su).mpr ready,
    (gh_hc_source_read _ (gh_hc_decode_closed (ghHcCompiled φ)) tu root.choose).mpr root⟩

#print axioms gh_rich_club
end UltimateL.Intro.RankMarker
