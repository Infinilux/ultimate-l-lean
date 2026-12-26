import UltimateL_WoodinGHGraphTest

/-! Apply the low-basis step at one fixed external formula. In the
replacement code the formula stays fixed, but no index, ordinal, name,
surjection, seed, or carrier is required to stay fixed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
open UltimateL.Intro.WeakCollapse
universe v

/-- Only the graph tests for the required parameter x. The chosen
formula is fixed before asking for a low real-set witness. -/
def GhGraphBasis : Prop := GhForRelative fun Z R =>
  let L := ZFC.models_zf_l (hod_zfc Z)
  ∀ w r f g x : (hod_model_l Z).Domain, Baire_d (kp_pair_l (ZF.modelsKP Z)) w.val R →
    Baire_d (kp_pair_l (ZF.modelsKP L)) w r →
    Kc_index_d (kp_pair_l (ZF.modelsKP L)) w f g → (hod_model_l Z).mem x r →
    ∀ φ : Formula 1 2, φ.FreeClosed →
    (∃ E P, GhGraphTest Z w.val R f.val g.val x.val E P φ) →
    ∃ E P, GhGraphTest Z w.val R f.val g.val x.val E P φ ∧
      GhDelta21 R x.val f.val g.val E

theorem gh_basis_of_graph_basis (basis : GhGraphBasis) : GhCodeBasis := by
  intro V C count pc ω R A S real sub ub t D w r f g x problem
  let L := relativeModel D S
  let B := la_model_zf_l S D t.transitive
  let U := t.real D
  have j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  let i := ghHodIncl B
  let HZ := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨upper,low,idx,xr,E,P,code⟩ := problem
  have eq : ω = e.map w.val := real.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) upper.1)
  have full : Baire_d (pairs C) (e.map w.val) (e.map U) := eq ▸ real
  have choice := gh_choice_of_full_reals B C e upper full
  have up := idx.image_l HZ B i.map i.inj i.full low.1
  obtain ⟨φ,cl,graph⟩ := gh_graph_test_of_code B upper up choice
    (real_image B i.inj i.full HZ low upper xr) code
  obtain ⟨E',P',test,small⟩ := basis V C count pc real sub ub t w r f g x upper low idx xr
    φ cl ⟨E,P,graph⟩
  exact ⟨E',P',gh_code_of_graph_test B C e upper full up cl test,small⟩

theorem gh_graph_separation (minimum : GhUBMinimum) (basis : GhGraphBasis)
    (sections : GhSectionTrees) (columns : GhColumnSystems) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation minimum (gh_basis_of_graph_basis basis) sections columns

theorem gh_graph_strict (minimum : GhUBMinimum) (basis : GhGraphBasis)
    (sections : GhSectionTrees) (columns : GhColumnSystems)
    {V : Structure.{v}} (C : V.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    {w R Γ S : V.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (s : Seed (M := V) Γ R S) :
    (∀ A, V.mem A Γ → V.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, V.MemberSubset A R ∧ La_d S A ∧ ¬ V.mem A Γ ∧
        ¬ UniversalBaire (M := V) w R A :=
  gh_strict minimum (gh_basis_of_graph_basis basis) sections columns C u real good s

#print axioms gh_basis_of_graph_basis
#print axioms gh_graph_separation
#print axioms gh_graph_strict
end UltimateL.Intro.RankMarker
