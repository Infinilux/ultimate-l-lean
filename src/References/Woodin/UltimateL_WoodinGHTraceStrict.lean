import UltimateL_WoodinGHFiniteStrict

/-! Separate Γ from the real power set without an independent
Wadge minimum or section-tree hypothesis. Simultaneous reflection
preserves the trace sentence in the very rank segment in which
we need to promote the recovered ordinal definition. -/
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

set_option maxHeartbeats 1500000 in
theorem gh_separation_of_local_descent (descent : GhLocalDescent) :
    Derives ultimateZFC (negative traceSentence) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro A cm
  apply satisfies_negative.mpr
  intro tr
  obtain ⟨V,C,eqV,cnt,w,R,B,S,hr,sub,ub,s,d,eqK⟩ := simultaneous A cm
  let D := ZFC.models_zf_l C
  let HZ := ZFC.models_zf_l (relativeHOD_zfc D s.transitive)
  let K := d.model HZ
  obtain ⟨_,u⟩ := models_ultimateZFC.mp (eqV.transfer C.1 cm)
  obtain ⟨k,uk⟩ := models_ultimateZFC.mp (eqK.transfer (rank_ext HZ d) cm)
  have small := gh_count_submodel (V := V) (N := K) cnt
    (fun a => a.val.val.val) (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  have trace := (eqK traceSentence).mp tr
  have minimum : GhMinimumIn k := gh_minimum_in_of_trace k small uk.woodins trace
  have bad : ¬ K.SatisfiesSentence pointwiseSentence :=
    satisfies_negative.mp (FirstOrderSemantics.sound_l
      (withWoodins_iff.mpr ⟨k,uk.woodins,trace⟩) trace_derives_failure)
  obtain ⟨v,r,g,real,good,x,xr,out,od,miss⟩ := gap_of_failure C s d hr k bad
  apply miss
  apply (capture_iff_od _ real xr).mp
  by_cases con : L_d (M := K) x
  · exact capture_constructible _ good con
  · have code := descent V C cnt u w R B S hr sub ub s d k uk minimum v r real x xr con out od
    exact code.capture _ _ _ real good xr

theorem gh_map_separation (basis : GhFiniteBasis) (covers : GhCodeMapCovers) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_local_descent (gh_finite_descent_of_map_covers basis covers)

theorem gh_trace_separation (basis : GhFiniteBasis) (systems : GhCodeSystems) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_local_descent (gh_finite_local_descent basis systems)

theorem gh_map_strict (basis : GhFiniteBasis) (covers : GhCodeMapCovers)
    {V : Structure.{v}} (C : V.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    {w R Γ S : V.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (s : Seed (M := V) Γ R S) :
    (∀ A, V.mem A Γ → V.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, V.MemberSubset A R ∧ La_d S A ∧ ¬ V.mem A Γ ∧
        ¬ UniversalBaire (M := V) w R A := by
  let D := ZFC.models_zf_l C
  refine ⟨fun A h => ⟨((good A).mp h).1,
    la_transitive_l S (ZF.models_kpi_l D) s.transitive (s.contains_left D) h⟩,?_⟩
  apply Classical.byContradiction
  intro no
  apply satisfies_negative.mp (FirstOrderSemantics.sound_l
    (models_ultimateZFC.mpr ⟨C,u⟩) (gh_map_separation basis covers))
  refine (satisfies_trace D).mpr ⟨w,R,Γ,real,good,?_⟩
  apply (trace_iff_queries D real good s).mpr
  refine (all_iff D real good s (UniversalBaire (M := V) w R)).mpr ?_
  intro A sub la
  exact Classical.byContradiction fun bad =>
    no ⟨A,sub,la,fun h => bad ((good _).mp h).2,bad⟩

#print axioms gh_separation_of_local_descent
theorem gh_trace_strict (basis : GhFiniteBasis) (systems : GhCodeSystems)
    {V : Structure.{v}} (C : V.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    {w R Γ S : V.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (s : Seed (M := V) Γ R S) :
    (∀ A, V.mem A Γ → V.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, V.MemberSubset A R ∧ La_d S A ∧ ¬ V.mem A Γ ∧
        ¬ UniversalBaire (M := V) w R A :=
  gh_map_strict basis (gh_code_map_covers_of_systems systems) C u real good s

#print axioms gh_map_separation
#print axioms gh_map_strict
#print axioms gh_trace_separation
#print axioms gh_trace_strict
end UltimateL.Intro.RankMarker
