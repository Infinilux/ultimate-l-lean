import UltimateL_WoodinGHUBTowerCertificate
import UltimateL_WoodinGHTracedRankSource

/-! A fixed representing tree suffices for the actual scale source
of item 3. The remaining input is an existence claim about specific
trees, not comparison-row Baireness or a determinacy hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

open UltimateL.Intro UltimateL.Sealing.Reduction

def GhUBFixedPresentation (w V B : M.Domain) : Prop :=
  ∃ κ Q F T, GhUBTreeShape Z w κ Q F T ∧
    (∀ x, M.mem x B ↔ Tp_projection_d I w w Q F T x) ∧ GhUBFixedTree C w V κ T

theorem gh_individuallyUBScale_of_fixed_tree (count : ∃ g : Nat → M.Domain, Function.Surjective g)
    {w R V δ B : M.Domain} (real : Baire_d I w R) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (cut : GhTopologicalCut (M:=M) w R V)
    {γ : M.Domain} (ubcut : ∀ A, M.MemberSubset A R → (GhTreeUBAt Z w A γ ↔ UniversalBaire (M:=M) w R A))
    (presentation : GhUBFixedPresentation C w V B) : GhIndividuallyUBScale C w R B := by
  obtain ⟨κ,Q,F,T,sh,proj,fixed⟩ := presentation
  apply gh_individuallyUBScale_of_leftmost_rows C real sh.1 sh.2.1 sh.2.2.1 proj
    (fun A sub => (ubcut A sub).mp)
  intro n nw A row
  exact (ubcut A (fun d da => ((row d).mp da).1)).mpr
    (gh_ub_fixed_tree_rows C count real wd rank cut sh nw row fixed)

def GhUBFixedSource : Prop :=
  ∀ (M : Structure.{0}) (C : M.Models ZFC),
    (∃ g : Nat → M.Domain, Function.Surjective g) → Wd_proper_d (pairs C) →
    ∀ {w R B δ V}, Baire_d (pairs C) w R → M.MemberSubset B R →
      UniversalBaire (M:=M) w R B → Woodin_d (pairs C) δ → V_d (pairs C) δ V →
        GhUBFixedPresentation C w V B

theorem gh_traced_scale_source_of_fixed (source : GhUBFixedSource) : GhTracedScaleSource := by
  intro M C count pc _ w R A S real _ _ _ _ _ ubcut B _ br ub
  obtain ⟨δ,V,wd,rank,cut⟩ := gh_ub_topology_cut C pc w R
  exact .inl (gh_individuallyUBScale_of_fixed_tree C count real wd rank cut ubcut
    (source M C count pc real br ub wd rank))

theorem gh_traced_local_ad_plus_of_fixed (source : GhUBFixedSource) :
    GhTraced fun Z R => GhLocalADPlus Z R :=
  gh_traced_local_ad_plus_of_scales (gh_traced_scale_source_of_fixed source)

#print axioms gh_individuallyUBScale_of_fixed_tree
#print axioms gh_traced_scale_source_of_fixed
#print axioms gh_traced_local_ad_plus_of_fixed
end UltimateL.Intro.RankMarker
