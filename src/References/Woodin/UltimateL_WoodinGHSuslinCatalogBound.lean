import UltimateL_WoodinGHSectionCofinal

/-! A cofinality obstruction, not a solution of the local decoder problem.
If ordinary Suslin projections are all sections of a single set of reals,
Cantor diagonalization gives an omitted real set and an actual uniform bound
on the size of well-orderable presented section families.
The existence of a universal relation is an explicit hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open Pmax InnerModel.Relative
variable {w R θ U A S I : M.Domain}

def GhSuslinCatalog (w R θ U : M.Domain) : Prop :=
  ∀ E, M.MemberSubset E R → ∀ P, M.mem P θ → GhOrdinaryProjection Z w P E →
    ∃ a, M.mem a R ∧ GhRealSection Z w R U a E

theorem gh_omitted_of_suslin_catalog (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (catalog : GhSuslinCatalog Z w R θ U) :
    ∃ E, M.MemberSubset E R ∧ ¬ GhPresented Z w R θ E := by
  obtainₛ E,diag := ⟪x ∈ R | ¬ ∃ r ∈ R, GhSplit(w,r,x,x) ∧ r ∈ U⟫
  have sub : M.MemberSubset E R := fun x xe => ((diag x).mp xe).1
  refine ⟨E,sub,?_⟩
  intro pres
  obtain ⟨P,Q,_,G,T,_,_,pt,_,pr,fs,tr,_,_,_,law⟩ :=
    gh_denormalize Z real ad dc th pres
  obtain ⟨a,ar,sec⟩ := catalog E sub P pt ⟨Q,G,T,pr,fs,tr,law⟩
  have p := ((sec a).trans (and_iff_right ar))
  have q := ((diag a).trans (and_iff_right ar))
  exact (fun h => (q.mp h) (p.mp h)) (q.mpr (fun h => (q.mp (p.mpr h)) h))

theorem gh_sections_bounded_of_suslin_catalog (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)
    (idx : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (catalog : GhSuslinCatalog Z w R θ U) :
    ∃ κ, M.mem κ θ ∧ ¬ GhManySections Z w R θ κ := by
  obtain ⟨E,er,miss⟩ := gh_omitted_of_suslin_catalog Z real ad dc th catalog
  obtain ⟨κ,kt,bd⟩ := gh_omission_bounds_sections Z real ad dc th sub seed all idx mn er miss
  exact ⟨κ,kt,fun ⟨Y,B,pres,fam,small,big⟩ => bd Y B pres fam small big⟩

#print axioms gh_omitted_of_suslin_catalog
#print axioms gh_sections_bounded_of_suslin_catalog
end UltimateL.Intro.RankMarker
