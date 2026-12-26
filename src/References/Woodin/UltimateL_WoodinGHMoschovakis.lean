import UltimateL_WoodinGHProgramSteps

/-! The weak coding lemma for an arbitrary partial real norm.
One chart, constructed before the allowed set A is given, selects
a subset of A meeting each fiber of the norm. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F U A : M.Domain} (real : Baire_d J ω R)

variable {P a b t u : M.Domain} (tags : GhTags (M := M) R a b t u)
    (responses : GhResponses (M := M) ω R P)

variable (prog : GhPrograms Z ω R θ F P a b t u U)

variable (ord : M.IsOrdinal θ)
    (fn : ∀ x i j, Rd_entry_d (M := M) x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

include real tags responses ord fn surj in
theorem gh_filtered_ops {keep : M.Domain → M.Domain → Prop}
    (valid : ∀ y j, Rd_entry_d y j F → keep y j)
    (filtered : GhFilteredPrograms Z ω R θ F P a b t u U keep) : GhCoverOps (M := M) ω R θ F U := by
  refine ⟨gh_filtered_add Z real tags filtered,gh_filtered_collect Z real tags responses filtered,?_⟩
  intro f map
  obtain ⟨c,cr,run⟩ := responses f map
  obtainₛ W,w := ⟪θ ∪ R⟫
  obtainₛ B,_br,bx := ⟪i,p ∈ W | GhReply(ω,R,F,P,t,c,i,p)⟫ using J
  have law i p (it : M.mem i θ) (pr : M.mem p R) :
      Rd_entry_d i p B ↔ GhReply Z ω R F P t c i p :=
    ⟨fun h => ((bx i p).mp h).2.2,fun h => (bx i p).mpr ⟨(w i).mpr (.inl it),(w p).mpr (.inr pr),h⟩⟩
  obtain ⟨s,sr,read⟩ := gh_filtered_final Z real tags filtered cr
  refine ⟨keep,valid,B,s,sr,?_,?_,?_⟩
  · intro i it
    obtain ⟨x,xr,xi⟩ := surj i it
    obtain ⟨r,rr,h⟩ := gh_tag_pair Z real tags.tr cr xr
    obtain ⟨p,pr,rp⟩ := map.1.2.1 r rr
    exact ⟨p,pr,(law i p it pr).mpr ⟨x,xr,xi,r,rr,h,(run r p rr pr).mpr rp⟩⟩
  · intro i p it pr ip
    obtain ⟨x,xr,xi,r,rr,h,g⟩ := (law i p it pr).mp ip
    refine ⟨r,rr,(run r p rr pr).mp g,fun y yr =>
      (gh_filtered_before Z real tags filtered fn cr xr it xi rr h y yr).trans ?_⟩
    exact ⟨fun ⟨j,ji,ok,q,qr,m,k⟩ => ⟨j,ji,ok,q,qr,(law j q (ord.transitive i it j ji) qr).mpr m,k⟩,
      fun ⟨j,ji,ok,q,qr,m,k⟩ => ⟨j,ji,ok,q,qr,(law j q (ord.transitive i it j ji) qr).mp m,k⟩⟩
  · intro y yr
    exact (read y yr).trans ⟨fun ⟨i,it,p,pr,m,k⟩ => ⟨i,it,p,pr,(law i p it pr).mpr m,k⟩,
      fun ⟨i,it,p,pr,m,k⟩ => ⟨i,it,p,pr,(law i p it pr).mp m,k⟩⟩

include real tags responses prog ord fn surj in
theorem gh_program_ops : GhCoverOps (M := M) ω R θ F U :=
  gh_filtered_ops Z real tags responses ord fn surj (keep := fun _ _ => True)
    (fun _ _ _ => trivial) (gh_unfiltered Z prog)

include real ord fn surj in
theorem gh_moschovakis (ad : AD_d J) :
    ∃ U, ∀ A, (∀ i, M.mem i θ → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F) →
      GhCoverGoal (M := M) R θ F U A := by
  obtain ⟨P,resp⟩ := gh_responses Z real
  obtain ⟨a,b,t,u,tags⟩ := gh_tags Z real
  obtain ⟨U,prog⟩ := gh_programs Z ω R θ F P a b t u
  have ops := gh_program_ops Z real tags resp prog ord fn surj
  exact ⟨U,fun _ hit => gh_cover_of_ops Z real ord ops hit ad⟩

#print axioms gh_program_ops
#print axioms gh_moschovakis
#print axioms gh_filtered_ops
end UltimateL.Intro.RankMarker
