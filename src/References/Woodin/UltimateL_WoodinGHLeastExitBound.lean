import UltimateL_WoodinGHExitRowDiagonal

/-! The least degree strictly above every union at the first failure
is attained in every Ready level containing any omitted parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable {T V C : M.Domain}
    (br : M.MemberSubset B R) (seed : Seed (M:=M) A R S)
    (tr : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (miss : ¬ GhPresented Z w R θ B) (bt : M.mem B T)

def GhLeastExitBound (w R θ κ I C : M.Domain) : Prop :=
  M.MemberSubset C R ∧
  (∀ H, GhLevelUnion Z w R θ κ H → WadgeStrict w R H C) ∧
  ∀ D, M.MemberSubset D R → (∀ H, GhLevelUnion Z w R θ κ H → WadgeStrict w R H D) →
    GhSignedReducible Z R I C D

include real ad finite mn in
theorem gh_minimize_exit_bound
    (dr : M.MemberSubset D R) (upper : ∀ H, GhLevelUnion Z w R θ κ H → WadgeStrict w R H D) :
    ∃ C, GhLeastExitBound Z w R θ κ I C := by
  obtainₛ P,pow := ⟪𝒫(R)⟫
  obtainₛ L,law := ⟪X ∈ P | ∀ H, GhLevelUnion(w,R,θ,κ,H) → ¬ GhRed_d(R,I,X,H)⟫ using J
  have mem X : M.mem X L ↔ M.MemberSubset X R ∧
      ∀ H, GhLevelUnion Z w R θ κ H → WadgeStrict w R H X := by
    constructor
    · intro xl
      obtain ⟨xp,no⟩ := (law X).mp xl
      have xr := (pow X).mp xp
      refine ⟨xr,fun H lev => ?_⟩
      have hr : M.MemberSubset H R := by
        obtain ⟨_,_,read⟩ := lev
        exact fun y h => ((read y).mp h).1
      exact gh_wadge_strict_of_not_reverse Z real finite
        (unary_wadge_semilinearity_of_ad Z real ad) hr xr (no H lev)
    rintro ⟨xr,lt⟩
    exact (law X).mpr ⟨(pow X).mpr xr,fun H lev =>
      gh_not_reverse_of_wadge_strict Z real finite xr (lt H lev)⟩
  obtain ⟨C,cl,least⟩ := mn L (fun X xl => ((mem X).mp xl).1) ⟨D,(mem D).mpr ⟨dr,upper⟩⟩
  obtain ⟨cr,lt⟩ := (mem C).mp cl
  exact ⟨C,cr,lt,fun X xr all => least X ((mem X).mpr ⟨xr,all⟩)⟩

include real ad dc th finite mn ok small bad in
theorem gh_least_exit_bound_exists :
    ∃ C, GhLeastExitBound Z w R θ κ I C := by
  obtain ⟨B,br,miss,_⟩ := gh_first_omission_by_levels Z real ad dc th bad finite mn
  obtain ⟨S,s⟩ := seed_exists Z B R
  obtain ⟨_,T,_,_,_,tr,st,ready⟩ := gh_club_ready_at_exit Z real br s ad dc th ok small bad w
    (gh_exit_uncountable Z real ad dc th ok bad)
  have bt : M.mem B T := by
    obtain ⟨p,pr,tc⟩ := s
    exact tr S st B (tc.1 p tc.2.1 B ((pr B).mpr (.inl rfl)))
  obtain ⟨D,dr,_,upper⟩ :=
    gh_exit_strict_bound_in_ready Z real ad dc th finite mn ok small bad br s tr st ready miss bt
  exact gh_minimize_exit_bound Z real ad finite mn dr upper

variable (cut : GhLeastExitBound Z w R θ κ I C)

include real ad finite cut in
theorem gh_below_exit_bound_iff_signed (dr : M.MemberSubset D R) :
    WadgeStrict w R D C ↔
      ∃ H, GhLevelUnion Z w R θ κ H ∧ GhSignedReducible Z R I D H := by
  have semi := unary_wadge_semilinearity_of_ad Z real ad
  constructor
  · intro lt
    apply Classical.byContradiction
    intro no
    apply gh_not_reverse_of_wadge_strict Z real finite cut.1 lt
    apply cut.2.2 D dr
    intro H lev
    have hr : M.MemberSubset H R := by
      obtain ⟨_,_,law⟩ := lev
      exact fun y h => ((law y).mp h).1
    exact gh_wadge_strict_of_not_reverse Z real finite semi hr dr (fun r => no ⟨H,lev,r⟩)
  rintro ⟨H,lev,dh⟩
  apply gh_wadge_strict_of_not_reverse Z real finite semi dr cut.1
  intro cd
  apply gh_not_reverse_of_wadge_strict Z real finite cut.1 (cut.2.1 H lev)
  exact (gh_signed_iff_either_reduces Z real finite cut.1).mpr
    (either_reduces_trans Z real ((gh_signed_iff_either_reduces Z real finite cut.1).mp cd)
      ((gh_signed_iff_either_reduces Z real finite dr).mp dh))

include real ad dc th finite mn ok small bad br seed tr st ready miss bt cut in
theorem gh_least_exit_bound_in_ready : M.mem C T := by
  obtain ⟨D,dr,dt,upper⟩ :=
    gh_exit_strict_bound_in_ready Z real ad dc th finite mn ok small bad br seed tr st ready miss bt
  exact gh_ready_under_signed_map Z real finite seed tr st ready dt cut.1 (cut.2.2 D dr upper)

include real ad dc th finite mn bad cut in
theorem gh_least_exit_bound_omitted : ¬ GhPresented Z w R θ C := by
  obtain ⟨H,hr,no,lev,_⟩ := gh_first_omission_by_levels Z real ad dc th bad finite mn
  intro p
  exact no (gh_presented_down Z real ad dc th finite p
    ((gh_signed_iff_either_reduces Z real finite hr).mpr (.inl (cut.2.1 H lev).1)))

include real ad dc th finite mn ok small bad cut in
theorem gh_least_exit_bound_in_omitted_seed (t : Seed (M:=M) B R T)
    (sub : M.MemberSubset B R) (no : ¬ GhPresented Z w R θ B) : La_d T C := by
  obtain ⟨_,Y,_,_,lev,trans,sy,rdy⟩ := gh_club_ready_at_exit Z real sub t ad dc th ok small bad w
    (gh_exit_uncountable Z real ad dc th ok bad)
  have by' : M.mem B Y := by
    obtain ⟨p,pr,tc⟩ := t
    exact trans T sy B (tc.1 p tc.2.1 B ((pr B).mpr (.inl rfl)))
  exact la_transitive_l T (ZF.models_kpi_l Z) t.transitive
    (la_layer_l T (ZF.models_kpi_l Z) lev)
    (gh_least_exit_bound_in_ready Z real ad dc th finite mn ok small bad sub t trans sy rdy
      no by' cut)

#print axioms gh_minimize_exit_bound
#print axioms gh_least_exit_bound_exists
#print axioms gh_below_exit_bound_iff_signed
#print axioms gh_least_exit_bound_in_ready
#print axioms gh_least_exit_bound_omitted
#print axioms gh_least_exit_bound_in_omitted_seed
end UltimateL.Intro.RankMarker
