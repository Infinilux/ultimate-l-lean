import UltimateL_WoodinGHLevelPreimage

/-! Choose the positive orientation of the first omitted signed degree by pulling a failing union back along the witnessing map. -/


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

include real idx in
theorem gh_signed_switch_source (ar : M.MemberSubset A R) (cm : Cm_d R A B)
    (le : GhSignedReducible Z R I A E) : GhSignedReducible Z R I B E := by
  apply (gh_signed_iff_either_reduces Z real idx (fun x xb => ((cm x).mp xb).1)).mpr
  rcases (gh_signed_iff_either_reduces Z real idx ar).mp le with ⟨f,map,law⟩|⟨f,map,law⟩
  · refine .inr ⟨f,map,fun x xr y yr xy => ?_⟩
    exact (cm x).trans ((and_iff_right xr).trans (not_congr (law x xr y yr xy)))
  refine .inl ⟨f,map,fun x xr y yr xy => ?_⟩
  exact (cm x).trans ((and_iff_right xr).trans ((not_congr (law x xr y yr xy)).trans ⟨Classical.byContradiction,fun h n => n h⟩))

include real ad dc th bad idx mn in
set_option maxHeartbeats 2000000 in
theorem gh_first_omission_by_levels :
    ∃ U, M.MemberSubset U R ∧ ¬ GhPresented Z w R θ U ∧ GhLevelUnion Z w R θ κ U ∧
      ∀ E, M.MemberSubset E R → (GhPresented Z w R θ E ↔ ¬ GhSignedReducible Z R I U E) := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro W each A law
  apply Classical.byContradiction
  intro miss
  have ar : M.MemberSubset A R := fun x xa => ((law x).mp xa).1
  obtain ⟨U,ur,fail,first⟩ := gh_first_omission Z real ad dc th idx mn ar miss
  have le : GhSignedReducible Z R I U A :=
    Classical.byContradiction fun h => miss ((first A ar).mpr h)
  rcases gh_level_signed Z real ad dc th idx ⟨W,each,law⟩ le with levels|⟨C,cm,levels⟩
  · exact no ⟨U,ur,fail,levels,first⟩
  have cr : M.MemberSubset C R := fun x xc => ((cm x).mp xc).1
  have rev : Cm_d R C U := by
    intro x
    constructor
    · exact fun xu => ⟨ur x xu,fun xc => ((cm x).mp xc).2 xu⟩
    exact fun ⟨xr,h⟩ => Classical.byContradiction fun m => h ((cm x).mpr ⟨xr,m⟩)
  refine no ⟨C,cr,fun yes => fail (gh_plain_complement Z real ad dc th yes rev).1,levels,?_⟩
  intro E er
  exact (first E er).trans (not_congr
    ⟨gh_signed_switch_source Z real idx ur cm,gh_signed_switch_source Z real idx cr rev⟩)

include real ad dc th er in
theorem gh_level_obstruction (no : ¬ GhLevelUnion Z w R θ κ E)
    (levels : GhLevelUnion Z w R θ κ A) (cm : Cm_d R A B) :
    Reduces (M := M) w R B E := by
  have ar : M.MemberSubset A R := by
    obtain ⟨_,_,law⟩ := levels
    exact fun x xa => ((law x).mp xa).1
  apply (unary_wadge_semilinearity_of_ad Z real ad A E B ar er cm).resolve_left
  exact fun red => no (gh_level_of_reduction Z real ad dc th levels er red)

#print axioms gh_signed_switch_source
#print axioms gh_first_omission_by_levels
#print axioms gh_level_obstruction
end UltimateL.Intro.RankMarker
