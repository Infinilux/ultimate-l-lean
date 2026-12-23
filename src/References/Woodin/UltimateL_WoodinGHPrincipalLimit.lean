import UltimateL_WoodinGHPrincipalCoincidence

/-! A principal parameter is closed from below under passage to arbitrary
real sets of a smaller relative model. Diagonalization inside that model
rules out successor Wadge ranks, including at a coincidence. -/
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

variable {T C P F α δ : M.Domain}

include real ad finite in
theorem gh_ready_internal_strict_jump
    (br : M.MemberSubset B R) (seed : Seed (M:=M) A R S)
    (tr : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (bt : M.mem B T) :
    ∃ C, M.MemberSubset C R ∧ M.mem C T ∧ WadgeStrict w R B C := by
  obtain ⟨P,_,_,pt,_,_,tab⟩ := gh_ready_signed_table Z real seed tr st ready bt
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  obtain ⟨rt,_⟩ := gh_basis_in_actual_ready Z real seed tr st ready
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ rd_entry0_m .newest .newest (.bound 1)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  obtain ⟨D,dt,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev rt φ ρ (fun _ => pt)
  obtain ⟨C,ct,cm⟩ := (plain_jensen_limit_rud Z lim lev).exists_l K .diff rt dt rt
  have cr : M.MemberSubset C R := fun y h => ((cm y).mp h).1
  refine ⟨C,cr,ct,?_⟩
  apply gh_wadge_strict_of_not_reverse Z real finite
    (unary_wadge_semilinearity_of_ad Z real ad) br cr
  intro le
  obtain ⟨c,cR,row⟩ := (tab.1 C).mpr ((gh_signed_iff_either_reduces Z real finite cr).mp le)
  have read : M.mem c D ↔ Rd_entry_d c c P := by
    rw [law,and_iff_right cR]
    simp only [schema_read,φ,rd_entry0_sat_l Z.1]
    rfl
  exact iff_not_self ((read.trans (row c cR)).trans ((cm c).trans (and_iff_right cR)))

include real ad finite in
theorem gh_seed_strict_jump_of_ready
    (br : M.MemberSubset B R) (seed : Seed (M:=M) B R S)
    (tr : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st) :
    ∃ C, M.MemberSubset C R ∧ La_d S C ∧ WadgeStrict w R B C := by
  have bt : M.mem B T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tr S st B (tc.1 p tc.2.1 B ((pr B).mpr (.inl rfl)))
  obtain ⟨C,cr,ct,lt⟩ := gh_ready_internal_strict_jump Z real ad finite br seed tr st ready bt
  obtain ⟨_,_,lev,_,_⟩ := gh_ready_limit Z tr st ready
  exact ⟨C,cr,la_transitive_l S (ZF.models_kpi_l Z) seed.transitive
    (la_layer_l S (ZF.models_kpi_l Z) lev) ct,lt⟩

variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S)

include gap point in
theorem gh_principal_lower_model
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R T) (lt : WadgeStrict w R B A)
    (cr : M.MemberSubset C R) (ct : La_d T C) : WadgeStrict w R C A := by
  apply gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) cr point.1
  intro le
  obtain ⟨V,v⟩ := seed_exists Z C R
  have av := gh_real_set_in_seed_of_signed Z gap.real gap.finite v point.1 le
  exact gh_not_reverse_of_wadge_strict Z gap.real gap.finite point.1 lt
    ((point.2.2.2 B T br t).2.1.mpr (gh_real_seed_monotone_param Z t ct v av))

include gap point ok small bad in
theorem gh_principal_interpolate (br : M.MemberSubset B R) (lt : WadgeStrict w R B A) :
    ∃ C, M.MemberSubset C R ∧ WadgeStrict w R B C ∧ WadgeStrict w R C A := by
  obtain ⟨V,v⟩ := seed_exists Z B R
  obtain ⟨_,_,_,_,_,tr,st,ready⟩ := gh_club_ready_at_exit Z gap.real br v gap.ad gap.dc
    gap.theta ok small bad w (gh_exit_uncountable Z gap.real gap.ad gap.dc gap.theta ok bad)
  obtain ⟨C,cr,cv,bc⟩ := gh_seed_strict_jump_of_ready Z gap.real gap.ad gap.finite br v tr st ready
  exact ⟨C,cr,bc,gh_principal_lower_model Z gap point br v lt cr cv⟩

include gap point ok small bad in
theorem gh_principal_rank_zero_or_limit
    (rw : RankedWadge (D:=M) w R P α F) (rank : Rd_entry_d A δ F) :
    (∀ i, ¬ M.mem i δ) ∨ M.IsLimitOrdinal δ := by
  obtain ⟨pow,oa,fn,onto,cmp⟩ := rw
  obtain ⟨ap,da⟩ := fn.bound_l rank
  by_cases ne : ∃ i, M.mem i δ
  · refine .inr ⟨oa.mem da,ne,?_⟩
    intro i id'
    have ia := oa.transitive _ da i id'
    obtain ⟨B,bp,bi⟩ := onto i ia
    obtain ⟨C,cr,bc,ca⟩ := gh_principal_interpolate Z ok small bad gap point ((pow B).mp bp)
      ((cmp B bp A ap i ia δ da bi rank).mpr id')
    have cp := (pow C).mpr cr
    obtain ⟨j,ja,cj⟩ := fn.2.1 C cp
    exact ⟨j,(cmp C cp A ap j ja δ da cj rank).mp ca,(cmp B bp C cp i ia j ja bi cj).mp bc⟩
  exact .inl (fun i h => ne ⟨i,h⟩)

#print axioms gh_ready_internal_strict_jump
#print axioms gh_seed_strict_jump_of_ready
#print axioms gh_principal_lower_model
#print axioms gh_principal_interpolate
#print axioms gh_principal_rank_zero_or_limit
end UltimateL.Intro.RankMarker
