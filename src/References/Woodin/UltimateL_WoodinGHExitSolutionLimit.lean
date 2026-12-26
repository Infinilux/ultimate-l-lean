import UltimateL_WoodinGHLeastExitBound

/-! For an omitted principal parameter, every solution misses its
own decoding layer. The least degree missing from that layer is a
limit strictly above the least upper degree of the exit unions. -/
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

include real ad finite mn seed tr st ready in
theorem gh_first_outside_ready (er : M.MemberSubset E R) (out : ¬ M.mem E T) :
    ∃ D, M.MemberSubset D R ∧ ¬ M.mem D T ∧ GhSignedReducible Z R I D E ∧
      (∀ H, M.MemberSubset H R → (M.mem H T ↔ WadgeStrict w R H D)) ∧
      ∀ H, M.MemberSubset H R → WadgeStrict w R H D →
        ∃ U, M.MemberSubset U R ∧ WadgeStrict w R H U ∧ WadgeStrict w R U D := by
  obtainₛ P,pow := ⟪𝒫(R)⟫
  obtainₛ L,law := ⟪X ∈ P | X ∉ T⟫
  have el := (law E).mpr ⟨(pow E).mpr er,out⟩
  obtain ⟨D,dl,least⟩ := mn L (fun X h => (pow X).mp ((law X).mp h).1) ⟨E,el⟩
  obtain ⟨dp,dt⟩ := (law D).mp dl
  have dr := (pow D).mp dp
  have cut H (hr : M.MemberSubset H R) : M.mem H T ↔ WadgeStrict w R H D := by
    constructor
    · intro ht
      exact gh_wadge_strict_of_not_reverse Z real finite
        (unary_wadge_semilinearity_of_ad Z real ad) hr dr fun le =>
          dt (gh_ready_under_signed_map Z real finite seed tr st ready ht dr le)
    intro lt
    exact Classical.byContradiction fun no => gh_not_reverse_of_wadge_strict Z real finite dr lt
      (least H ((law H).mpr ⟨(pow H).mpr hr,no⟩))
  refine ⟨D,dr,dt,least E el,cut,fun H hr lt => ?_⟩
  obtain ⟨U,ur,ut,hu⟩ :=
    gh_ready_internal_strict_jump Z real ad finite hr seed tr st ready ((cut H hr).mpr lt)
  exact ⟨U,ur,hu,(cut U ur).mp ut⟩

variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S)
    (np : ¬ GhPresented Z w R θ A)
    (cut : GhLeastExitBound Z w R θ κ I C)

include gap point np ok small bad cut in
theorem gh_solution_above_interpolated_degree
    (er : M.MemberSubset E R) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    ∃ D, M.MemberSubset D R ∧ WadgeStrict w R C D ∧ GhSignedReducible Z R I D E ∧
      ∀ H, M.MemberSubset H R → WadgeStrict w R H D →
        ∃ U, M.MemberSubset U R ∧ WadgeStrict w R H U ∧ WadgeStrict w R U D := by
  obtain ⟨P,T,F,B,V,wf,read,edge,anchors,br,v,⟨st,rdy⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z gap.real gap.dc gap.idx gap.xr er φ cl).mp yes
  have named := (gh_named_root_iff_named_generator Z gap.real gap.theta v gap.xr φ cl).mpr
    ⟨B,V,T,v.contains_left Z,br,v,wf.transitive,⟨st,rdy⟩,root⟩
  have no : ¬ GhPresented Z w R θ B := fun p => np
    ((gh_principal_presented_iff_good_seed Z gap.real gap.ad gap.dc gap.theta gap.finite point).mpr
      ⟨B,V,p,br,v,φ,cl,named⟩)
  have bt : M.mem B T := by
    obtain ⟨p,pr,tc⟩ := v
    exact wf.transitive V st B (tc.1 p tc.2.1 B ((pr B).mpr (.inl rfl)))
  have ct := gh_least_exit_bound_in_ready Z gap.real gap.ad gap.dc gap.theta gap.finite gap.minimum
    ok small bad br v wf.transitive st rdy no bt cut
  have out := gh_ready_literal_diagonal Z gap.real gap.idx wf read edge anchors v st rdy
  obtain ⟨D,dr,_,de,inside,interp⟩ :=
    gh_first_outside_ready Z gap.real gap.ad gap.finite gap.minimum v wf.transitive st rdy er out
  exact ⟨D,dr,(inside C cut.1).mp ct,de,interp⟩

include gap point np ok small bad cut in
theorem gh_exit_bound_below_every_solution
    (er : M.MemberSubset E R) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    WadgeStrict w R C E := by
  obtain ⟨D,dr,lt,de,_⟩ :=
    gh_solution_above_interpolated_degree Z ok small bad gap point np cut er φ cl yes
  apply gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) cut.1 er
  intro ec
  exact gh_not_reverse_of_wadge_strict Z gap.real gap.finite dr lt
    ((gh_signed_iff_either_reduces Z gap.real gap.finite dr).mpr
      (either_reduces_trans Z gap.real ((gh_signed_iff_either_reduces Z gap.real gap.finite dr).mp de)
        ((gh_signed_iff_either_reduces Z gap.real gap.finite er).mp ec)))

include real finite in
theorem gh_limit_rank_of_interpolation {P α F ρ ε : M.Domain}
    (rw : RankedWadge (D:=M) w R P α F) (rc : Rd_entry_d C ρ F) (re : Rd_entry_d E ε F)
    (dr : M.MemberSubset D R) (cd : WadgeStrict w R C D) (de : GhSignedReducible Z R I D E)
    (interp : ∀ H, M.MemberSubset H R → WadgeStrict w R H D →
      ∃ U, M.MemberSubset U R ∧ WadgeStrict w R H U ∧ WadgeStrict w R U D) :
    ∃ δ, M.IsLimitOrdinal δ ∧ M.mem ρ δ ∧ M.MemberSubset δ ε := by
  obtain ⟨pow,oa,fn,onto,cmp⟩ := rw
  obtain ⟨cp,ra⟩ := fn.bound_l rc
  obtain ⟨ep,ea⟩ := fn.bound_l re
  have dp := (pow D).mpr dr
  obtain ⟨δ,da,rd⟩ := fn.2.1 D dp
  have lt := (cmp C cp D dp ρ ra δ da rc rd).mp cd
  refine ⟨δ,⟨oa.mem da,⟨ρ,lt⟩,?_⟩,lt,?_⟩
  · intro i id'
    have ia := oa.transitive _ da i id'
    obtain ⟨H,hp,rh⟩ := onto i ia
    obtain ⟨U,ur,hu,ud⟩ := interp H ((pow H).mp hp)
      ((cmp H hp D dp i ia δ da rh rd).mpr id')
    have up := (pow U).mpr ur
    obtain ⟨j,ja,rj⟩ := fn.2.1 U up
    exact ⟨j,(cmp U up D dp j ja δ da rj rd).mp ud,(cmp H hp U up i ia j ja rh rj).mp hu⟩
  rcases KP.ordinal_trichotomy_l K (oa.mem da) (oa.mem ea) with eq|le|gt
  · exact eq ▸ fun _ => id
  · exact (oa.mem ea).transitive.memberSubset le
  exact (gh_not_reverse_of_wadge_strict Z real finite dr
    ((cmp E ep D dp ε ea δ da re rd).mpr gt) de).elim

include gap point np ok small bad cut in
theorem gh_solution_rank_clears_limit {P α F ρ ε : M.Domain}
    (rw : RankedWadge (D:=M) w R P α F) (rc : Rd_entry_d C ρ F)
    (er : M.MemberSubset E R) (re : Rd_entry_d E ε F)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    ∃ δ, M.IsLimitOrdinal δ ∧ M.mem ρ δ ∧ M.MemberSubset δ ε := by
  obtain ⟨D,dr,cd,de,interp⟩ :=
    gh_solution_above_interpolated_degree Z ok small bad gap point np cut er φ cl yes
  exact gh_limit_rank_of_interpolation Z gap.real gap.finite rw rc re dr cd de interp

#print axioms gh_first_outside_ready
#print axioms gh_solution_above_interpolated_degree
#print axioms gh_exit_bound_below_every_solution
#print axioms gh_limit_rank_of_interpolation
#print axioms gh_solution_rank_clears_limit
end UltimateL.Intro.RankMarker
