import UltimateL_WoodinGHUBForcingCutoff
import UltimateL_WoodinStationaryPool

/-! A rank bound on the *topologies* witnessing failure of universal
Baireness, uniform on the powerset of the reals. This uses Collection
only; it does not assert a bounded equivalence with tree Baireness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhBadTopology / ghBadTopology_m (w R A T) in M :=
  ⟪∃ X f, Topology(X,T) ∧ Continuous(w,R,X,T,f) ∧
    ¬ ∃ F, BaireCertificate(w,R,A,X,T,f,F)⟫

def GhTopologicalCut (w R V : M.Domain) : Prop :=
  ∀ A, M.MemberSubset A R →
    (∀ X T f, M.mem T V → Topology (M:=M) X T → Continuous (M:=M) w R X T f →
      ∃ F, BaireCertificate (M:=M) w R A X T f F) → UniversalBaire (M:=M) w R A

include C in
theorem gh_ub_topology_cut (pc : Wd_proper_d I) (w R : M.Domain) :
    ∃ δ V, Woodin_d I δ ∧ V_d I δ V ∧ GhTopologicalCut (M:=M) w R V := by
  obtainₛ D,dr := ⟪A ∈ 𝒫(R) | ∃ T, GhBadTopology(w,R,A,T)⟫
  let φ : BinarySchema 2 := ⟨closedₛ ghBadTopology_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [w,R].get i,fun _ => w⟩
  have read A T : φ.denote ρ A T ↔ GhBadTopology (M:=M) w R A T := by
    simp only [φ,schema_eval,ghBadTopology_sat_l Z.1]
    rfl
  obtain ⟨S,collect⟩ := ZF.collection_exists_d Z φ ρ D (by
    intro A ad
    obtain ⟨_,T,fail⟩ := (dr A).mp ad
    exact ⟨T,(read A T).mpr fail⟩)
  obtain ⟨α,W,rW,sw⟩ := ZF.v_cover_l I Z S
  obtain ⟨δ,ad,wd⟩ := pc α (v_ordinal_l I rW)
  have wood := wd
  obtain ⟨_,V,_,_,_,_,rV,_⟩ := wood
  have inside : M.MemberSubset S V :=
    fun T ts => v_transitive_l I rV W (ZF.v_mem_l I Z rW rV ad) T (v_transitive_l I rW S sw T ts)
  refine ⟨δ,V,wd,rV,?_⟩
  intro A ar all X T f top cont
  apply Classical.byContradiction
  intro bad
  obtain ⟨U,us,fail⟩ := collect A ((dr A).mpr ⟨ar,T,X,f,top,cont,bad⟩)
  obtain ⟨Y,g,yt,gc,none⟩ := (read A U).mp fail
  exact none (all Y U g (inside U us) yt gc)

#print axioms gh_ub_topology_cut
end UltimateL.Intro.RankMarker
