import UltimateL_WoodinGHCofinalJensenAmalgamation
/-! Any *internally countable* relative Jensen index can be reached
from any smaller already presented index with preservation of that fixed
input chart. No well-foundedness of the ambient metamodel is assumed.
This does not assert countability of the least ready Jensen index. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g S a δ : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx in
set_option maxHeartbeats 1350000 in
theorem gh_all_internally_countable_jensen (ord : M.IsOrdinal δ) (count : M.CardinalLessOrEqual J δ w) :
    ∀ a, M.mem a δ → GhJensenReach Z w R θ f g S a δ := by
  let zk := ZF.models_kpi_l Z
  apply ord.inductionWithin (fun b => ∀ a, M.mem a b → GhJensenReach Z w R θ f g S a b)
  · obtainₛ X,xx := ⟪b ∈ δ | ¬ (∀ a ∈ b, GhJensenReach(w,R,θ,f,g,S,a,b))⟫
    exact ⟨X,xx⟩
  · intro b ob le ih a ab
    rcases Structure.IsOrdinal.classify Z.1 ob with emp|⟨c,oc,sc⟩|lim
    · exact (emp a ab).elim
    · intro F ch
      have old : ∃ H, GhIndexedJensenChart Z w R θ f g S c H ∧ GhStageLift Z w R θ f g F H := by
        rcases (sc a).mp ab with ac|eq
        · exact ih c sc.predecessor_mem a ac F ch
        · have ac := Z.1.eq_of_same_members a c eq
          exact ⟨F,Eq.mp (congrArg (fun i => GhIndexedJensenChart Z w R θ f g S i F) ac) ch,gh_stage_lift_id Z real ad dc th idx F⟩
      obtain ⟨H,⟨T,lo,chart⟩,fh⟩ := old
      obtain ⟨U,G,step,uc,hg⟩ := gh_fixed_jensen_succ_lift Z real ad dc th idx chart
      obtain ⟨V,hi⟩ := Relative.ja_value_exists_l S zk b
      have vu := jh_step_unique_l zk (Relative.ja_successor_l S zk oc sc lo hi) step
      exact ⟨G,⟨U,Eq.mp (congrArg (Relative.Ja_value_d S b) vu) hi,uc⟩,gh_stage_lift_comp Z real ad dc th idx fh hg⟩
    · have cb : M.CardinalLessOrEqual J b w := by
        rcases le with rfl|bd
        · exact count
        · obtain ⟨F,fi⟩ := ZF.exists_inclusionInjection Z J (ord.transitive b bd)
          obtain ⟨G,gi⟩ := count
          exact ZF.exists_compositionInjection Z J fi gi
      have cof : M.IsCofinalSubset b b := ⟨lim,fun _ => id,fun x => ⟨lim.2.2 x,fun ⟨y,yb,xy⟩ => ob.transitive y yb x xy⟩⟩
      obtain ⟨Q,fn,sched,first⟩ := ZF.cc_strict_cofinal_from_l J Z real.1 cof cb ab
      exact gh_cofinal_jensen_reach Z real ad dc th idx sched fn first ih

#print axioms gh_all_internally_countable_jensen
end UltimateL.Intro.RankMarker
