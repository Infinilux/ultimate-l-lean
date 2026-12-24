import UltimateL_WoodinGHNormSelectedAboveOne

/-! The entire flat transitive seed of the true signed cone has one table
of real names in each successor containing it. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 180000
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

theorem gh_norm_successor_signed_seed_names {w R I f g B P S V U : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (br : M.MemberSubset B R) (cone : GhNormSeedDownset Z R I B P)
    (seed : Seed (M:=M) P R S) (tv : M.TransitiveSet V) (level : Jh_step_d V U) (su : M.mem S U) :
    ∃ H, M.mem H U ∧ GhNormPartialNames (M:=M) R S H := by
  have bb := (gh_signed_iff_either_reduces Z real words br (B:=B)).mpr (.inl (reduces_refl Z real))
  have bp := (cone B).mpr ⟨br,bb⟩
  have tr := jh_step_transitive_l K₁ tv level
  have mems : M.mem P S ∧ M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact ⟨tc.1 p tc.2.1 P ((pair P).mpr (.inl rfl)),tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))⟩
  have pu := tr S su P mems.1
  obtain ⟨F,fu,fn,onto⟩ := gh_norm_successor_wadge_listing Z real idx words tv level
    (tr S su R mems.2) (tr P pu B bp) br pu ⟨B,bp⟩ (fun Y yp=>(cone Y).mp yp)
  exact gh_norm_successor_family_seed_names Z real idx tv level su seed (fun Y yp=>((cone Y).mp yp).1)
    fu (gh_norm_partial_names_of_surjection Z fn onto)


#print axioms gh_norm_successor_signed_seed_names
end UltimateL.Intro.RankMarker
