import UltimateL_WoodinGHVoteRelation

/-! Partial choice modulo a maximal filter is equivalent to ordinal
definability of some answer, relative to a single parameter and the
current index, on a large set. In the failure case the complement
is large for every parameter separately. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

def GhPartialSelector (U A R W : M.Domain) : Prop :=
  ∃ B h, M.mem B U ∧ M.MemberSubset B A ∧ M.IsSetFunction J h ∧ ∀ d, M.mem d B →
    ∃ y, Rd_entry_d d y h ∧ M.mem y R ∧ Rd_entry_d d y W

def GhLocalAnswer (R W a d : M.Domain) : Prop :=
  ∃ y, M.mem y R ∧ Rd_entry_d d y W ∧ ∃ t, KPair_d M t a d ∧ Ob_d t y

include Z in
theorem gh_local_code {d : M.Domain} :
    GhLocalAnswer (M := M) R W a d ↔ ∃ q, M.IsOrdinal q ∧ GhAdmissible Z W R a d d q := by
  constructor
  · rintro ⟨y,yr,dy,t,at',ob⟩
    obtain ⟨q,v⟩ := (ob_code_l J Z).mp ob
    exact ⟨q,v.elim fun _ h => od_eval_ordinal_l J Z h.1,y,yr,dy,t,at',v⟩
  rintro ⟨q,_,y,yr,dy,t,at',v⟩
  exact ⟨y,yr,dy,t,at',(ob_code_l J Z).mpr ⟨q,v⟩⟩

include Z in
set_option maxHeartbeats 1200000 in
theorem gh_select_local (bu : M.mem B U) (ba : M.MemberSubset B A)
    (good : ∀ d, M.mem d B → GhLocalAnswer (M := M) R W a d) :
    GhPartialSelector Z U A R W := by
  obtainₛ (point) h,fn,spec := ⟪d ∈ B ↦ y ∈ R | GhLeastValue(W,R,a,d,d,y)⟫ using J
  case value =>
    intro d db
    obtain ⟨y,e⟩ := gh_least_value Z ((gh_local_code Z).mp (good d db))
    exact ⟨y,e.1,e,fun _ g => gh_least_value_unique Z e g⟩
  refine ⟨B,h,bu,ba,fn.1,?_⟩
  intro d db
  obtain ⟨y,yr,dy⟩ := fn.2.2 d db
  exact ⟨y,dy,yr,((spec d y).mp dy).2.2.1⟩

theorem gh_partial_selector_iff :
    GhPartialSelector Z U A R W ↔ ∃ a B, M.mem B U ∧ M.MemberSubset B A ∧
      ∀ d, M.mem d B → GhLocalAnswer (M := M) R W a d := by
  constructor
  · rintro ⟨B,h,bu,ba,fn,sel⟩
    refine ⟨h,B,bu,ba,?_⟩
    intro d db
    obtain ⟨y,dy,yr,hit⟩ := sel d db
    obtain ⟨t,pair⟩ := J.total h d
    obtain ⟨oh,od⟩ := ob_pair_components_l Z t (ob_parameter_l Z t) pair
    refine ⟨y,yr,hit,t,pair,?_⟩
    let φ : UnarySchema 2 := ⟨closedₛ rd_entry0_m (.bound 2) .newest (.bound 1)⟩
    let ρ : Env M 2 := ⟨fun i => [h,d].get i,fun _ => d⟩
    apply ob_closed_l Z t φ ρ (Fin.cases oh (Fin.cases od (fun i => i.elim0)))
    intro z
    have law : φ.denote ρ z ↔ Rd_entry_d d z h := by
      simp only [φ,schema_eval,rd_entry0_sat_l Z.1]
      rfl
    exact law.trans ⟨fun dz => fn.2 d z y dz dy,fun e => e.symm ▸ dy⟩
  rintro ⟨_,_,bu,ba,good⟩
  exact gh_select_local Z bu ba good

set_option maxHeartbeats 1200000 in
theorem gh_escape_local (u : Maximal_d (ℳ := M) X U) (au : M.mem A U)
    (fail : ¬ GhPartialSelector Z U A R W) (a : M.Domain) :
    ∃ B, M.mem B U ∧ M.MemberSubset B A ∧
      ∀ d, M.mem d B → ¬ GhLocalAnswer (M := M) R W a d := by
  obtainₛ E,read := ⟪d ∈ A | ∃ q, Formula.satisfies_isOrdinal_iff(q) ∧ GhAdmissible(W,R,a,d,d,q)⟫ using J
  obtainₛ C,cut := ⟪d ∈ X | d ∉ E⟫
  obtainₛ T,pow := ⟪𝒫(X)⟫
  have ea : M.MemberSubset E A := fun d de => ((read d).mp de).1
  have ex : M.MemberSubset E X := fun d de => u.1.1 A au d (ea d de)
  have cu := (maximal_decides_d K pow u ex cut).resolve_left (by
    intro eu
    exact fail (gh_select_local Z eu ea (a := a) fun d de =>
      (gh_local_code Z).mpr ((read d).mp de).2))
  obtain ⟨B,bu,ba,bc⟩ := u.1.2.2.2 A C au cu
  exact ⟨B,bu,ba,fun d db h => ((cut d).mp (bc d db)).2
    ((read d).mpr ⟨ba d db,(gh_local_code Z).mp h⟩)⟩

#print axioms gh_local_code
#print axioms gh_select_local
#print axioms gh_partial_selector_iff
#print axioms gh_escape_local
end UltimateL.Intro.RankMarker
