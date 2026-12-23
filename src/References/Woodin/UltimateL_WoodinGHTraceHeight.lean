import UltimateL_WoodinGHScottBound
import UltimateL_WoodinGHMartinPartition

/-! Recover determinacy and the HOD height bound for precisely the
relative models supplied by a reflected trace counterexample. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction Pmax
open UltimateL.Intro.Category

def GhTraced (test : ∀ {L : Structure.{0}}, L.Models ZF → L.Domain → Prop) : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ f : Nat → V.Domain, Function.Surjective f) → Wd_proper_d (pairs C) →
    V.SatisfiesSentence traceSentence →
    ∀ {ω R A S}, Baire_d (pairs C) ω R → V.MemberSubset A R →
      UniversalBaire (M := V) ω R A → ∀ t : Seed (M := V) A R S,
        let D := ZFC.models_zf_l C
        test (la_model_zf_l S D t.transitive) (t.real D)

theorem gh_trace_height : GhTraced fun Z R =>
    ∀ w θ, Baire_d (kp_pair_l (ZF.modelsKP Z)) w.val R →
      Theta (kp_pair_l (ZF.modelsKP Z)) R θ → GhHodBound Z w θ := by
  intro V C cnt pc tr ω R A S real sub ub t D w θ native th
  let L := relativeModel D S
  let B := la_model_zf_l S D t.transitive
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨s,hs⟩ := seed_exists B a (t.real D)
  have j := la_inner_l D t.transitive
  have eqs : s.val = S := (hs.image D B j).unique D t
  have all : ∀ y : L.Domain, La_d s y := by
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
    rw [id]
    exact la_model_all_l D t.transitive
  exact gh_hod_bound B (A := a) native (fun y hy => sub y.val hy) hs all
    (gh_relative_dc C real sub t _ native.1) th
    (fun F => gh_minimum_in_of_trace C cnt pc tr real sub ub t w.val F native)

theorem gh_trace_ad : GhTraced fun Z _ => AD_d (kp_pair_l (ZF.modelsKP Z)) := by
  intro V C cnt pc tr ω R B S real sub ub seed D
  let Z := la_model_zf_l S D seed.transitive
  obtain ⟨ω',R',Γ,real',good,trace⟩ := (satisfies_trace D).mp tr
  have eqω : ω' = ω := real'.1.eq_l C.1 real.1
  subst ω'
  have eqR : R' = R := baire_unique_l (pairs C) C.1 real' real
  subst R'
  obtain ⟨p,T,pair,tc,law⟩ := trace
  have t : Seed (M := V) Γ R T := ⟨p,fun x => (pair x).trans or_comm,tc⟩
  have bT := la_transitive_l T (ZF.models_kpi_l D) t.transitive (t.contains_left D)
    ((good B).mpr ⟨sub,ub⟩)
  have closed (a) (ar : V.MemberSubset a R) (sa : La_d S a) : UniversalBaire (M := V) ω R a :=
    ((good a).mp ((law a).mpr ⟨ar,Wadge.subsets D seed t bT a sa⟩)).2
  let U := seed.real D
  let j := la_inner_l D seed.transitive
  exact (ad_axiom_sat_l (ZF.modelsKP Z)).mp (Wadge.inner_ad Z j C cnt pc (r := U) real
    (fun a h => closed a.val ((image_subset_iff_l _ j.inj j.full).mpr h) a.property))

def GhCodesBelow (ω R θ : M.Domain) : Prop :=
  ∀ ν, M.mem ν θ → ∃ κ, M.mem ν κ ∧ M.mem κ θ ∧ M.mem ω κ ∧
    M.IsRegularCardinal J κ ∧ GhReasonable Z ω R κ

theorem gh_weak_of_codes {ω R θ : M.Domain} (real : Baire_d J ω R) (ad : AD_d J)
    (good : GhCodesBelow Z ω R θ) : GhWeakBelow Z ω θ := by
  intro ν h
  obtain ⟨κ,a,b,c,d,f⟩ := good ν h
  exact ⟨κ,a,b,d,gh_martin_weak Z real ad c d f⟩

#print axioms gh_trace_height
#print axioms gh_trace_ad
#print axioms gh_weak_of_codes
end UltimateL.Intro.RankMarker
