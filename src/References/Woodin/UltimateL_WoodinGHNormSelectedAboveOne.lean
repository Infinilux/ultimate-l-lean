import UltimateL_WoodinGHNormSuccessorFlatSeed
import UltimateL_WoodinGHNormWadgeListing
import UltimateL_WoodinGHNormSelectedPowerset

/-! The first successor is impossible for the actual selected normalized
certificate, not merely stage zero and limits. An internal list of the
true signed cone exists there, and yields a diagonal contradicting its
necessarily internal full family of real subsets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

theorem gh_norm_signed_seed_no_first_powerset {w R I f g B P S U Q : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (br : M.MemberSubset B R) (cone : GhNormSeedDownset Z R I B P)
    (seed : Seed (M:=M) P R S) (level : Jh_step_d S U) (qu : M.mem Q U)
    (power : ∀ Y, M.mem Y Q ↔ M.mem Y U ∧ M.MemberSubset Y R) : False := by
  have bb := (gh_signed_iff_either_reduces Z real words br (B:=B)).mpr (.inl (reduces_refl Z real))
  have bp := (cone B).mpr ⟨br,bb⟩
  have su := (jh_step_spec_l K₁ level).2.2
  have tr := jh_step_transitive_l K₁ seed.transitive level
  have mems : M.mem P S ∧ M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact ⟨tc.1 p tc.2.1 P ((pair P).mpr (.inl rfl)),tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))⟩
  have pu := tr S su P mems.1
  have bu := tr P pu B bp
  have ru := tr S su R mems.2
  obtain ⟨F,fu,fn,onto⟩ := gh_norm_successor_wadge_listing Z real idx words seed.transitive level
    ru bu br pu ⟨B,bp⟩ (fun Y yp=>(cone Y).mp yp)
  obtain ⟨H,hu,hn⟩ := gh_norm_successor_family_seed_names Z real idx seed.transitive level su seed
    (fun Y yp=>((cone Y).mp yp).1) fu (gh_norm_partial_names_of_surjection Z fn onto)
  exact gh_norm_successor_no_full_powerset Z real idx seed.transitive level ru hu hn qu power

theorem gh_norm_selected_predecessor_uncoded {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ α V, Ja_d S α V ∧ M.SuccessorOf β α ∧ (∃ i, M.mem i α) ∧
      ∀ F, M.mem F U → ¬GhNormPartialNames (M:=M) R V F := by
  obtain ⟨α,oa,succ⟩ := gh_norm_selected_stage_successor Z bs dc idx xr sel
  obtain ⟨V,v⟩ := ja_value_exists_l S K₁ α
  have ss := sel.genuine.seed
  have tu := ja_transitive_l S K₁ ss.transitive sel.genuine.level.2
  have tv := ja_transitive_l S K₁ ss.transitive v
  have step := ja_successor_l S K₁ oa succ v sel.genuine.level.2
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := ss
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have ru := ja_seed_l S K₁ sel.genuine.level.2 R rs
  obtain ⟨Q,qu,qq⟩ := gh_norm_selected_native_powerset Z bs dc idx xr sel
  refine ⟨α,V,⟨oa,v⟩,succ,?_,fun F fu h =>
    gh_norm_successor_no_full_powerset Z bs.reals idx tv step ru fu h qu qq⟩
  apply Classical.byContradiction
  intro none
  have ev : V=S := ja_zero_l S K₁ (fun i h=>none ⟨i,h⟩) v
  subst V
  exact gh_norm_signed_seed_no_first_powerset Z bs.reals idx bs.finite sel.genuine.generatorSubset
    sel.genuine.downset ss step qu qq

#print axioms gh_norm_signed_seed_no_first_powerset
#print axioms gh_norm_selected_predecessor_uncoded
end UltimateL.Intro.RankMarker
