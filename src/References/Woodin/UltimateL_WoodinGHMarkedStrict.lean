import UltimateL_WoodinGHMarkedDescent

/-! Strict inclusion via a single marked code. Only that code needs
homogeneous presentations, independently of the chosen lower column. -/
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

def GhMarkedBasis : Prop := GhForRelative fun Z R =>
  let L := ZFC.models_zf_l (hod_zfc Z)
  ∀ w r f g x : (hod_model_l Z).Domain, Baire_d (kp_pair_l (ZF.modelsKP Z)) w.val R →
    Baire_d (kp_pair_l (ZF.modelsKP L)) w r →
    Kc_index_d (kp_pair_l (ZF.modelsKP L)) w f g → (hod_model_l Z).mem x r →
    ∀ φ : Formula 1 2, φ.FreeClosed →
    (∃ E P, GhGraphTest Z w.val R f.val g.val x.val E P φ ∧ GhMarked Z w.val R f.val g.val P) →
    ∃ E P, GhGraphTest Z w.val R f.val g.val x.val E P φ ∧
      GhMarked Z w.val R f.val g.val P ∧
      GhDelta21 R x.val f.val g.val E

def GhCodeSystems : Prop := GhForRelative fun {N} Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x →
    ∀ E P, GhLowSolution Z R w f g x E P →
    GhMarked Z w.val R f.val g.val P →
    let L := ZFC.models_zf_l (hod_zfc Z)
    ∀ d : RankCut L, ∀ k : (d.model L).Models ZFC, Ultimate (ZFC.models_zf_l k) →
      (hod_model_l Z).mem w d.X → (hod_model_l Z).mem r d.X →
      GhNegativeSystems Z d w (fun b => N.mem b E)

theorem gh_marked_selection (basis : GhMarkedBasis) :
    GhForRelative fun Z R => ∀ w r f g x, GhCodeProblem Z R w r f g x →
      ∃ E P, GhLowSolution Z R w f g x E P ∧ GhMarked Z w.val R f.val g.val P := by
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
  obtain ⟨φ,cl,graph⟩ := gh_marked_graph_exists B upper up choice
    (real_image B i.inj i.full HZ low upper xr) code
  obtain ⟨E',P',test,mark,small⟩ := basis V C count pc real sub ub t w r f g x upper low idx xr
    φ cl graph
  exact ⟨E',P',⟨gh_code_of_graph_test B C e upper full up cl test,small⟩,mark⟩

variable (minimum : GhUBMinimum) (basis : GhMarkedBasis)
  (sections : GhSectionTrees) (systems : GhCodeSystems)
include minimum basis sections systems

set_option maxHeartbeats 1200000 in
theorem gh_marked_coded_descent : CodedDescent := by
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
  obtain ⟨E,P,sol,mark⟩ := gh_marked_selection basis V C count u.woodins hr sub ub t _ _ _ _ _ problem
  have trees : GhNamedTrees B v.val z f g (t.real D) E :=
    sections V C count u.woodins hr sub ub t _ _ _ _ _ problem E P sol z hz zw
  have presentations := systems V C count u.woodins hr sub ub t _ _ _ _ _ problem E P sol mark
    d k uk v.property r.property
  exact gh_marked_descent B d k minimum small uk real xr upper hz zw idx choice
    sol mark trees (gh_local_code_of_systems B d k real small presentations)

theorem gh_marked_pointwise : Derives ultimateZFC pointwiseSentence :=
  pointwise_of_coded_descent (gh_marked_coded_descent minimum basis sections systems)

theorem gh_marked_separation : Derives ultimateZFC (negative traceSentence) :=
  Remark44.separation_derivation (gh_marked_pointwise minimum basis sections systems)

theorem gh_marked_strict {V : Structure.{v}} (C : V.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    {w R Γ S : V.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (s : Seed (M := V) Γ R S) :
    (∀ A, V.mem A Γ → V.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, V.MemberSubset A R ∧ La_d S A ∧ ¬ V.mem A Γ ∧
        ¬ UniversalBaire (M := V) w R A :=
  Remark44.strict C u real good s (FirstOrderSemantics.sound_l
    (models_ultimateZFC.mpr ⟨C,u⟩) (gh_marked_pointwise minimum basis sections systems))

#print axioms gh_marked_coded_descent
#print axioms gh_marked_pointwise
#print axioms gh_marked_separation
#print axioms gh_marked_strict
end UltimateL.Intro.RankMarker
