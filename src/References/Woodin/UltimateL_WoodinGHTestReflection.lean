import UltimateL_WoodinGHGapBounds

/-! At the first gap any total family of real witness requests,
specified from a strictly earlier norm segment, has a common
strict rank bound. The witnesses need not be selected. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F a b t u T H κ : M.Domain} (real : Baire_d J ω R)
    (tags : GhTags (M := M) R a b t u)

variable (seq : M.IsRecursiveSequence J (GhNewLabels Z ω R F a b t T) H θ)
variable (kt : M.mem κ θ) (gap : GhGap (M := M) R H κ)

def GhReflect (R H κ T : M.Domain) : Prop :=
  ∀ j G p, M.mem j κ → GhPrior (M := M) R H j G → M.mem p R →
    (∀ x, M.mem x R → ∃ y, M.mem y R ∧ (∃ i, M.mem i κ ∧ GhAtStage (M := M) H y i) ∧
      GhAsk (M := M) T G j p x y) →
    ∃ l, M.mem l κ ∧ ∀ x, M.mem x R → ∃ y, M.mem y R ∧
      (∃ i, M.mem i l ∧ GhAtStage (M := M) H y i) ∧ GhAsk (M := M) T G j p x y

include real tags seq kt gap in
theorem gh_gap_reflect : GhReflect (M := M) R H κ T := by
  intro j G p jk prior pr total
  have ok := seq.1.1.mem kt
  obtain ⟨s,sr,sj⟩ := gap.2 j jk
  obtain ⟨z,zr,h⟩ := gh_tag_pair Z real tags.br sr pr
  have enable L (cut : M.IsRestrictionOf J L H κ) (_ : M.IsDomainOf J κ L) :
      GhEnabled Z ω R F a b t T L z := by
    refine .inr (.inr ⟨s,sr,p,pr,h,j,(gh_stage_restrict Z cut).mpr ⟨jk,sj⟩,
      G,(gh_prior_cut Z cut (ok.transitive j jk)).mpr prior,?_⟩)
    intro x xr
    obtain ⟨y,yr,⟨i,hi⟩,ask⟩ := total x xr
    exact ⟨y,yr,⟨i,(gh_stage_restrict Z cut).mpr hi⟩,ask⟩
  obtain ⟨l,lk,L,cut,_,early⟩ := gh_gap_earlier Z seq kt gap zr enable
  rcases early with ⟨_,_,g,_⟩ | ⟨_,_,g,_⟩ | ⟨_,_,_,_,g,m,sm,B,read,step⟩
  · exact (gh_tag_ne Z real.1 (Ne.symm tags.ab) h g).elim
  · exact (gh_tag_ne Z real.1 tags.bt h g).elim
  obtain ⟨rfl,rfl⟩ := (gh_tag_pair_eq Z real.1 g h).2
  obtain ⟨ml,hs⟩ := (gh_stage_restrict Z cut).mp sm
  obtain rfl := gh_label_stage_unique Z seq hs sj
  have bg := (gh_prior_cut Z cut ((ok.mem lk).transitive m ml)).mp read
  obtain rfl := Z.1.eq_of_same_members B G fun v => (bg v).trans (prior v).symm
  refine ⟨l,lk,fun x xr => ?_⟩
  obtain ⟨y,yr,⟨i,hi⟩,ask⟩ := step x xr
  exact ⟨y,yr,⟨i,(gh_stage_restrict Z cut).mp hi⟩,ask⟩

#print axioms gh_gap_reflect
end UltimateL.Intro.RankMarker
