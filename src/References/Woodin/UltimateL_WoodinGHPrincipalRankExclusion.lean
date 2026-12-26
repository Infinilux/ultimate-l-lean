import UltimateL_WoodinGHExitPointInterval

/-! The interval excluded for principal parameters does not require
a missed decoder, a choice of formula, or non-coincidence of models.
It starts immediately above any omitted degree and extends through
the strict bound on exit unions up to the next limit. -/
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

variable {P α F ρ μ ε : M.Domain}
    (cut : GhLeastExitBound Z w R θ κ I C)
    (rw : RankedWadge (D:=M) w R P α F) (rc : Rd_entry_d C ρ F)
    (least : ∀ ν, M.IsLimitOrdinal ν → M.mem ρ ν → M.MemberSubset μ ν)

variable (point : GhPrincipalPoint Z R θ I x A S)

include real ad dc th finite mn ok small bad cut point br miss in
theorem gh_principal_above_omitted_clears_bound
    (lt : WadgeStrict w R B A) : WadgeStrict w R C A := by
  obtain ⟨V,v⟩ := seed_exists Z B R
  have cv := gh_least_exit_bound_in_omitted_seed Z real ad dc th finite mn ok small bad cut v br miss
  apply gh_wadge_strict_of_not_reverse Z real finite
    (unary_wadge_semilinearity_of_ad Z real ad) cut.1 point.1
  intro ac
  obtain ⟨U,u⟩ := seed_exists Z C R
  have au := (point.2.2.2 C U cut.1 u).2.1.mp ac
  exact gh_not_reverse_of_wadge_strict Z real finite point.1 lt
    ((point.2.2.2 B V br v).2.1.mpr (gh_real_seed_monotone_param Z v cv u au))

include real ad dc th finite mn ok small bad cut in
theorem gh_exit_bound_never_principal :
    ¬ GhPrincipalPoint Z R θ I x C S := by
  intro p
  obtain ⟨B,br,no,lev,_⟩ := gh_first_omission_by_levels Z real ad dc th bad finite mn
  have self := gh_principal_above_omitted_clears_bound Z real ad dc th finite mn ok small bad
    br no cut p (cut.2.1 B lev)
  exact self.2 self.1

include real ad dc th finite mn ok small bad cut point br miss rw rc in
theorem gh_principal_above_omitted_clears_limit
    (lt : WadgeStrict w R B A) (ra : Rd_entry_d A ε F) :
    ∃ δ, M.IsLimitOrdinal δ ∧ M.mem ρ δ ∧ M.MemberSubset δ ε := by
  obtain ⟨V,v⟩ := seed_exists Z B R
  obtain ⟨_,Y,_,_,lev,tr,st,rdy⟩ := gh_club_ready_at_exit Z real br v ad dc th ok small bad w
    (gh_exit_uncountable Z real ad dc th ok bad)
  have by' : M.mem B Y := by
    obtain ⟨p,pr,tc⟩ := v
    exact tr V st B (tc.1 p tc.2.1 B ((pr B).mpr (.inl rfl)))
  have cy := gh_least_exit_bound_in_ready Z real ad dc th finite mn ok small bad
    br v tr st rdy miss by' cut
  have out : ¬ M.mem A Y := by
    intro ay
    have av := la_transitive_l V (ZF.models_kpi_l Z) v.transitive
      (la_layer_l V (ZF.models_kpi_l Z) lev) ay
    exact gh_not_reverse_of_wadge_strict Z real finite point.1 lt
      ((point.2.2.2 B V br v).2.1.mpr av)
  obtain ⟨D,dr,_,da,inside,interp⟩ :=
    gh_first_outside_ready Z real ad finite mn v tr st rdy point.1 out
  exact gh_limit_rank_of_interpolation Z real finite rw rc ra dr ((inside C cut.1).mp cy) da interp

include real ad dc th finite mn ok small bad cut point rw rc least in
theorem gh_principal_below_limit_iff
    (lim : M.IsLimitOrdinal μ) (rm : M.mem ρ μ) (ra : Rd_entry_d A ε F) :
    M.mem ε μ ↔ ∀ B, M.MemberSubset B R → ¬ GhPresented Z w R θ B →
      GhSignedReducible Z R I A B := by
  constructor
  · intro low B sub np
    obtain ⟨V,v⟩ := seed_exists Z B R
    exact (point.2.2.2 B V sub v).2.1.mpr
      (gh_exit_rank_segment_in_omitted_seed Z real ad dc th finite mn ok small bad cut rw rc
        least sub v np ra low)
  intro all
  obtain ⟨B,br,np,lev,_⟩ := gh_first_omission_by_levels Z real ad dc th bad finite mn
  have lt := (gh_below_exit_bound_iff_signed Z real ad finite cut point.1).mpr
    ⟨B,lev,all B br np⟩
  obtain ⟨ap,ea⟩ := rw.2.2.1.bound_l ra
  obtain ⟨cp,rp⟩ := rw.2.2.1.bound_l rc
  exact lim.1.transitive _ rm _ ((rw.2.2.2.2 A ap C cp ε ea ρ rp ra rc).mp lt)

#print axioms gh_principal_above_omitted_clears_bound
#print axioms gh_exit_bound_never_principal
#print axioms gh_principal_above_omitted_clears_limit
#print axioms gh_principal_below_limit_iff
end UltimateL.Intro.RankMarker
