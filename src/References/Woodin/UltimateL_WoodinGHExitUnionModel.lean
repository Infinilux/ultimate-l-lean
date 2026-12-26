import UltimateL_WoodinGHLeastOriginalEscape
import UltimateL_WoodinGHPrincipalPoint

/-! All nonpresented sets of reals which are first-exit unions generate
the same relative model. Every nonpresented parameter contains that
model, and one Ready stage below the cut contains all the unions. -/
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

variable {T V : M.Domain}

include real ad dc th finite mn ok small bad in
theorem gh_all_exit_unions_in_one_stage
    (br : M.MemberSubset B R) (seed : Seed (M:=M) B R S)
    (miss : ¬ GhPresented Z w R θ B) :
    ∃ b T, M.mem b κ ∧ Ja_d (M:=M) S b T ∧ M.TransitiveSet T ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      ∀ H, GhLevelUnion Z w R θ κ H → M.mem H T := by
  obtain ⟨b,T,bk,_,jt,tr,st,ready⟩ :=
    gh_club_ready_at_exit Z real br seed ad dc th ok small bad w
      (gh_exit_uncountable Z real ad dc th ok bad)
  have bt : M.mem B T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tr S st B (tc.1 p tc.2.1 B ((pr B).mpr (.inl rfl)))
  refine ⟨b,T,bk,jt,tr,⟨st,ready⟩,?_⟩
  rintro H ⟨W,parts,un⟩
  exact gh_jump_union_inside Z real ad dc th finite mn ok small bad br seed tr st ready
    miss bt parts un

include real ad dc th finite mn ok small bad in
theorem gh_exit_union_in_every_omitted_seed
    (br : M.MemberSubset B R) (seed : Seed (M:=M) B R S)
    (miss : ¬ GhPresented Z w R θ B) (lev : GhLevelUnion Z w R θ κ H) : La_d S H := by
  obtain ⟨_,T,_,jt,_,_,all⟩ :=
    gh_all_exit_unions_in_one_stage Z real ad dc th finite mn ok small bad br seed miss
  exact la_transitive_l S (ZF.models_kpi_l Z) seed.transitive
    (la_layer_l S (ZF.models_kpi_l Z) jt) (all H lev)

include real ad dc th finite mn ok small bad in
theorem gh_bad_unions_same_model
    (t : Seed (M:=M) A R T) (v : Seed (M:=M) B R V)
    (a : GhLevelUnion Z w R θ κ A) (na : ¬ GhPresented Z w R θ A)
    (b : GhLevelUnion Z w R θ κ B) (nb : ¬ GhPresented Z w R θ B) :
    ∀ z, La_d T z ↔ La_d V z := by
  have sub {H} (lev : GhLevelUnion Z w R θ κ H) : M.MemberSubset H R := by
    obtain ⟨_,_,law⟩ := lev
    exact fun y yh => ((law y).mp yh).1
  have av := gh_exit_union_in_every_omitted_seed Z real ad dc th finite mn ok small bad (sub b) v nb a
  have bt := gh_exit_union_in_every_omitted_seed Z real ad dc th finite mn ok small bad (sub a) t na b
  exact fun _ => ⟨gh_real_seed_monotone_param Z v av t,gh_real_seed_monotone_param Z t bt v⟩

include real ad dc th finite mn ok small bad in
theorem gh_closed_iff_omit_one_bad_union
    (lev : GhLevelUnion Z w R θ κ H) (miss : ¬ GhPresented Z w R θ H) :
    GhPresentedSeedClosed Z w R θ ↔
      ∀ B S, GhPresented Z w R θ B → Seed (M:=M) B R S → ¬ La_d S H := by
  constructor
  · intro closed B S pres t named
    obtain ⟨_,_,law⟩ := lev
    exact miss (closed B S pres t H (fun y yh => ((law y).mp yh).1) named)
  intro excludes B S pres t C cr cs
  apply Classical.byContradiction
  intro np
  obtain ⟨V,v⟩ := seed_exists Z C R
  exact excludes B S pres t (gh_real_seed_monotone_param Z t cs v
    (gh_exit_union_in_every_omitted_seed Z real ad dc th finite mn ok small bad cr v np lev))

#print axioms gh_all_exit_unions_in_one_stage
#print axioms gh_exit_union_in_every_omitted_seed
#print axioms gh_bad_unions_same_model
#print axioms gh_closed_iff_omit_one_bad_union
end UltimateL.Intro.RankMarker
