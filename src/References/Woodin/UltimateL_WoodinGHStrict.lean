import UltimateL_WoodinGHRelativeCode
import UltimateL_WoodinRemark44

/-! # The strict inclusion used in Poveda §§3.8–3.9

A conditional reduction to four descriptive set theoretic inputs.
The minimum principle is used in the reflected cut. The other three
inputs concern just the code problem below in the original L(A,ℝ).
None of the four principles is introduced as an axiom. -/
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

/-- A problem about one real x and one fixed pairing convention in HOD.
Every variable ranges over the actual models, including their internal
natural numbers. -/
def GhCodeProblem (R : M.Domain) (w r f g x : H.Domain) : Prop :=
  Baire_d J w.val R ∧ Baire_d I w r ∧ Kc_index_d I w f g ∧ H.mem x r ∧
    ∃ E P, GhSelectedCode (M := M) w.val R f.val g.val x.val E P

def GhLowSolution (R : M.Domain) (w f g x : H.Domain) (E P : M.Domain) : Prop :=
  GhSelectedCode (M := M) w.val R f.val g.val x.val E P ∧
    GhDelta21 (M := M) R x.val f.val g.val E

/-- Restrict applications to countable ZFC grounds with a proper class
of Woodins and a single universally Baire parameter. -/
def GhForRelative (test : ∀ {L : Structure.{0}}, L.Models ZF → L.Domain → Prop) : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ f : Nat → V.Domain, Function.Surjective f) → Wd_proper_d (pairs C) →
    ∀ {ω R A S}, Baire_d (pairs C) ω R → V.MemberSubset A R →
      UniversalBaire (M := V) ω R A → ∀ t : Seed (M := V) A R S,
        let D := ZFC.models_zf_l C
        test (la_model_zf_l S D t.transitive) (t.real D)

/-- Select a low solution, allowing a new graph and a new seed. -/
def GhCodeBasis : Prop := GhForRelative fun Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x → ∃ E P, GhLowSolution Z R w f g x E P

/-- OD ordinal trees for real names of witnesses to nonempty HC sections. -/
def GhSectionTrees : Prop := GhForRelative fun Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x →
    ∀ E P, GhLowSolution Z R w f g x E P →
    ∀ z, (∀ a, ¬ (hod_model_l Z).mem a z) → (hod_model_l Z).mem z w →
      GhNamedTrees Z w z f g R E

/-- Negative homogeneous systems only for the graph column tests,
at bounds belonging to the reflecting rank cut. -/
def GhColumnSystems : Prop := GhForRelative fun Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x →
    ∀ E P, GhLowSolution Z R w f g x E P →
    let L := ZFC.models_zf_l (hod_zfc Z)
    ∀ d : RankCut L, ∀ k : (d.model L).Models ZFC, Ultimate (ZFC.models_zf_l k) →
      (hod_model_l Z).mem w d.X → (hod_model_l Z).mem r d.X →
      ∀ b, (hod_model_l Z).mem b r →
        GhNegativeSystems Z d w (GhColumnQuery Z w.val R P b.val)

variable (minimum : GhUBMinimum) (basis : GhCodeBasis)
  (sections : GhSectionTrees) (columns : GhColumnSystems)
include minimum basis sections columns

set_option maxHeartbeats 1200000 in
theorem gh_coded_descent : CodedDescent := by
  intro V C count u ω R A S hr sub ub t D HZ d k uk v r real x xr _ out od
  let B := la_model_zf_l S D t.transitive
  let K := hod_model_l B
  have small := gh_count_submodel (V := V) (N := K) count
    (fun a => a.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) real
  obtain ⟨z,hz,zw⟩ := lower.1.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l HZ lower.1
  obtain ⟨upper,choice,existsCode⟩ := gh_relative_code C hr sub t (x := x.val) lower.1 idx out od
  have problem : GhCodeProblem B (t.real D) v.val r.val f g x.val :=
    ⟨upper,lower,idx,xr,existsCode⟩
  obtain ⟨E,P,sol⟩ := basis V C count u.woodins hr sub ub t _ _ _ _ _ problem
  have trees : GhNamedTrees B v.val z f g (t.real D) E :=
    sections V C count u.woodins hr sub ub t _ _ _ _ _ problem E P sol z hz zw
  have systems := columns V C count u.woodins hr sub ub t _ _ _ _ _ problem E P sol
    d k uk v.property r.property
  exact gh_low_code_descent B d k minimum small uk real xr upper hz zw idx choice
    sol.1 sol.2 trees systems

theorem gh_pointwise : Derives ultimateZFC pointwiseSentence :=
  pointwise_of_coded_descent (gh_coded_descent minimum basis sections columns)

theorem gh_separation : Derives ultimateZFC (negative traceSentence) :=
  Remark44.separation_derivation (gh_pointwise minimum basis sections columns)

theorem gh_strict {V : Structure.{v}} (C : V.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    {w R Γ S : V.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (s : Seed (M := V) Γ R S) :
    (∀ A, V.mem A Γ → V.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, V.MemberSubset A R ∧ La_d S A ∧ ¬ V.mem A Γ ∧
        ¬ UniversalBaire (M := V) w R A :=
  Remark44.strict C u real good s (FirstOrderSemantics.sound_l
    (models_ultimateZFC.mpr ⟨C,u⟩) (gh_pointwise minimum basis sections columns))

#print axioms gh_coded_descent
#print axioms gh_pointwise
#print axioms gh_separation
#print axioms gh_strict
end UltimateL.Intro.RankMarker
