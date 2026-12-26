import UltimateL_WoodinHomStarToGamma

/-! The two pointclasses agree as predicates on the actual full extension.
The derived class is represented by one internal set, without choosing
a class of trees externally and assuming it can be collected. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.CoveringInternal UltimateL.Prelim
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z hi) C gen
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ a, Gval_d M P U P G a (e.map a))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include hi gen eg
/-- Identification with the ordinary extension's topological pointclass. -/
theorem hom_star_iff_mem_gamma
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R Γ : E.Domain} (baire : Baire_d J (e.map w) R) (top : TopGamma (M:=E) (e.map w) R Γ)
    (A : E.Domain) : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A ↔ E.mem A Γ := by
  refine ⟨fun h => mem_gamma_of_hom_star C hi gen e eg count pc sc hw wd baire top h,?_⟩
  intro mem
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible C sc
  obtain ⟨sub,ub⟩ := (top A).mp mem
  exact hom_star_of_full_ub hi gen eg count pc hw wd reg sl baire sub ub

/-- An internal set represents the external staging predicate `HomStarWitness`,
and every other such representative is literally equal to it. This does not
assert that all sets of reals of the relative constructible model are in it. -/
theorem exists_unique_hom_star_set
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R : E.Domain} (baire : Baire_d J (e.map w) R) :
    ∃ Γ : E.Domain, TopGamma (M:=E) (e.map w) R Γ ∧
      (∀ A, E.mem A Γ ↔ HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) ∧
      ∀ H : E.Domain, (∀ A, E.mem A H ↔ HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) → H = Γ := by
  obtain ⟨Γ,top⟩ := topGamma_exists ZE (e.map w) R
  have law A := (hom_star_iff_mem_gamma C hi gen e eg count pc sc hw wd baire top A).symm
  exact ⟨Γ,top,law,fun H rep => ZE.1.eq_of_same_members H Γ fun x => (rep x).trans (law x).symm⟩

#print axioms hom_star_iff_mem_gamma
#print axioms exists_unique_hom_star_set
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
