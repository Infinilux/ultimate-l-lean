import UltimateL_WoodinGHUniformExitLimit

/-! Every omitted seed captures the entire segment below the first
limit above the exit bound at one stage. Hence all omitted parameters
in this segment generate the same model, including the bound itself. -/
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

include real ad finite mn seed tr st ready rw rc least in
theorem gh_ready_captures_before_limit (ct : M.mem C T)
    (re : Rd_entry_d E ε F) (lt : M.mem ε μ) : M.mem E T := by
  have er := (rw.1 E).mp (rw.2.2.1.bound_l re).1
  have cr := (rw.1 C).mp (rw.2.2.1.bound_l rc).1
  apply Classical.byContradiction
  intro out
  obtain ⟨D,dr,_,de,inside,interp⟩ := gh_first_outside_ready Z real ad finite mn seed tr st ready er out
  obtain ⟨δ,lim,rd,le⟩ := gh_limit_rank_of_interpolation Z real finite rw rc re dr
    ((inside C cr).mp ct) de interp
  exact KP.mem_irrefl_d K ε (le ε (least δ lim rd ε lt))

include real ad dc th finite mn ok small bad cut rw rc least in
theorem gh_exit_rank_segment_in_one_stage (sub : M.MemberSubset A R)
    (s : Seed (M:=M) A R S) (no : ¬ GhPresented Z w R θ A) :
    ∃ b T, M.mem b κ ∧ Ja_d (M:=M) S b T ∧ M.TransitiveSet T ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      ∀ E ε, Rd_entry_d E ε F → M.mem ε μ → M.mem E T := by
  obtain ⟨b,T,bk,_,lev,tr,st,ready⟩ := gh_club_ready_at_exit Z real sub s ad dc th ok small bad w
    (gh_exit_uncountable Z real ad dc th ok bad)
  have at' : M.mem A T := by
    obtain ⟨p,pr,tc⟩ := s
    exact tr S st A (tc.1 p tc.2.1 A ((pr A).mpr (.inl rfl)))
  have ct := gh_least_exit_bound_in_ready Z real ad dc th finite mn ok small bad sub s tr st ready
    no at' cut
  exact ⟨b,T,bk,lev,tr,⟨st,ready⟩,fun _ _ re lt =>
    gh_ready_captures_before_limit Z real ad finite mn s tr st ready rw rc least ct re lt⟩

include real ad dc th finite mn ok small bad cut rw rc least in
theorem gh_exit_rank_segment_in_omitted_seed (sub : M.MemberSubset A R)
    (s : Seed (M:=M) A R S) (no : ¬ GhPresented Z w R θ A)
    (re : Rd_entry_d E ε F) (lt : M.mem ε μ) : La_d S E := by
  obtain ⟨_,T,_,lev,_,_,all⟩ :=
    gh_exit_rank_segment_in_one_stage Z real ad dc th finite mn ok small bad cut rw rc least sub s no
  exact la_transitive_l S (ZF.models_kpi_l Z) s.transitive (la_layer_l S (ZF.models_kpi_l Z) lev)
    (all E ε re lt)

include real ad dc th finite mn ok small bad cut rw rc least in
theorem gh_omitted_segment_same_model
    (v : Seed (M:=M) C R V) (s : Seed (M:=M) E R S) (no : ¬ GhPresented Z w R θ E)
    (re : Rd_entry_d E ε F) (lt : M.mem ε μ) : ∀ z, La_d S z ↔ La_d V z := by
  have er := (rw.1 E).mp (rw.2.2.1.bound_l re).1
  have nc := gh_least_exit_bound_omitted Z real ad dc th finite mn bad cut
  have ev := gh_exit_rank_segment_in_omitted_seed Z real ad dc th finite mn ok small bad cut rw rc
    least cut.1 v nc re lt
  have cs := gh_least_exit_bound_in_omitted_seed Z real ad dc th finite mn ok small bad cut s er no
  exact fun _ => ⟨gh_real_seed_monotone_param Z v ev s,gh_real_seed_monotone_param Z s cs v⟩

#print axioms gh_ready_captures_before_limit
#print axioms gh_exit_rank_segment_in_one_stage
#print axioms gh_exit_rank_segment_in_omitted_seed
#print axioms gh_omitted_segment_same_model
end UltimateL.Intro.RankMarker
