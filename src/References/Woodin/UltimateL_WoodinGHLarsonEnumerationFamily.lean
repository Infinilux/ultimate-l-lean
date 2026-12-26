import UltimateL_WoodinGHLarsonGroupedAddresses
import UltimateL_WoodinGHSConstructibleDegrees
import YesMetaZFC.SetTheory.InnerModel.Relative.SingletonOrdinal

/-! The actual family of canonical bounded enumerations of a local
set. Every member is chosen by the same least definition-code formula
from a generator and the fixed ordinal-set parameter, before applying
Replacement. No choice of a degree representative is part of the output. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The graph enumerates the entire local set from an initial segment
of δ; the segment is allowed to equal δ. -/
set_predicate GhLarsonLegalEnumeration_d / ghLarsonLegalEnumeration_m (δ X e) in M using Z.1,K,J :=
  ⟪∃ a, KP.ord0_sat_l(a) ∧ a ⊆ δ ∧ Formula.satisfies_isFunctionFromTo_iff(e,a,X) ∧
    Formula.satisfies_isSurjectiveOnto_iff(e,a,X)⟫

set_predicate GhLarsonNativeGenerator / ghLarsonNativeGenerator_m (S y) in M using Z.1,K :=
  ⟪∀ t, GhSIn(S,y,t)⟫

set_predicate GhLarsonGeneratorSet / ghLarsonGeneratorSet_m (S R Y) in M using Z :=
  ⟪∀ y, y ∈ Y ↔ y ∈ R ∧ GhLarsonNativeGenerator(S,y)⟫

include Z in
theorem gh_larson_generator_set_exists (S R : M.Domain) :
    ∃ Y, GhLarsonGeneratorSet S R Y := by
  obtainₛ Y,read := ⟪y ∈ R | GhLarsonNativeGenerator(S,y)⟫
  exact ⟨Y,read⟩

include Z in
theorem gh_larson_generator_set_unique {S R Y Y' : M.Domain}
    (y : GhLarsonGeneratorSet S R Y) (y' : GhLarsonGeneratorSet S R Y') : Y=Y' :=
  Z.1.eq_of_same_members Y Y' (fun a => (y a).trans (y' a).symm)

noncomputable def ghLarsonEnumSchema : UnarySchema 2 :=
  ⟨closedₛ ghLarsonLegalEnumeration_m (.bound 1) (.bound 2) .newest⟩

private def ghLarsonEnumEnv (δ X : M.Domain) : Env M 2 :=
  ⟨Fin.cases δ (fun _ => X),fun _ => X⟩

private theorem gh_larson_enum_schema_iff (ρ : Env M 2) (e : M.Domain) :
    ghLarsonEnumSchema.denote ρ e ↔ GhLarsonLegalEnumeration_d Z (ρ.bound 0) (ρ.bound 1) e := by
  simp only [ghLarsonEnumSchema, schema_read]
  exact ghLarsonLegalEnumeration_sat_l Z _ _ _ _

private theorem gh_larson_enum_pick_read {d : Nat} (ρ : Env M d) (δ X b e : Term d) :
    Formula.satisfies ρ (ja_ob_pick_m ghLarsonEnumSchema (Fin.cases δ (fun _ => X)) b e) ↔
      Ja_ob_pick_d J ghLarsonEnumSchema (ghLarsonEnumEnv (δ.eval ρ) (X.eval ρ)) (b.eval ρ) (e.eval ρ) := by
  rw [ja_ob_pick_sat_l J ghLarsonEnumSchema Z.1]
  simp only [Ja_ob_pick_d, Ja_ob_search_d, gh_larson_enum_schema_iff Z]
  rfl

set_predicate_rule ghLarsonEnumPick := gh_larson_enum_pick_read

@[simp] private theorem gh_larson_enum_pick_closed {d : Nat} (δ X b e : Term d)
    (hδ : δ.freeSupport=[]) (hX : X.freeSupport=[]) (hb : b.freeSupport=[]) (he : e.freeSupport=[]) :
    (ja_ob_pick_m ghLarsonEnumSchema (Fin.cases δ (fun _ => X)) b e).FreeClosed :=
  ja_ob_pick_m_freeClosed ghLarsonEnumSchema _ _ _ (Fin.cases hδ (fun _ => hX)) hb he

/-- This selector is evaluated in the same local model as the given
generator set and the enumerated set. `b` is the *ordered* coding
parameter (S,y), distinct from the transitive seed of {S,y}. -/
set_predicate GhLarsonEnumerationSelect / ghLarsonEnumerationSelect_m (S δ X y e) in M using Z,Z.1 :=
  ⟪∃ b, kpair0_sat_l(b,S,y) ∧ ghLarsonEnumPick(δ,X,b,e)⟫

private theorem gh_larson_enum_select_iff {S δ X y e : M.Domain} :
    GhLarsonEnumerationSelect Z S δ X y e ↔ ∃ b, KPair_d M b S y ∧
      Ja_ob_pick_d J ghLarsonEnumSchema (ghLarsonEnumEnv δ X) b e := by
  rfl

theorem gh_larson_enum_select_legal {S δ X y e : M.Domain}
    (selected : GhLarsonEnumerationSelect Z S δ X y e) : GhLarsonLegalEnumeration_d Z δ X e := by
  obtain ⟨_,_,picked⟩ := (gh_larson_enum_select_iff Z).mp selected
  exact (gh_larson_enum_schema_iff Z (ghLarsonEnumEnv δ X) e).mp picked.1

theorem gh_larson_enum_select_exists_unique {S δ X y : M.Domain}
    (hasDefinable : ∀ b, KPair_d M b S y →
      ∃ e, Ob_d b e ∧ GhLarsonLegalEnumeration_d Z δ X e) :
    ∃ e, GhLarsonEnumerationSelect Z S δ X y e ∧
      ∀ e', GhLarsonEnumerationSelect Z S δ X y e' → e'=e := by
  obtain ⟨b,pair⟩ := J.total S y
  obtain ⟨e,h₁,h₂⟩ := hasDefinable b pair
  obtain ⟨v,_,vUnique⟩ := ja_ob_pick_l Z (B:=b) ghLarsonEnumSchema (ghLarsonEnumEnv δ X)
    ⟨e,h₁,(gh_larson_enum_schema_iff Z (ghLarsonEnumEnv δ X) e).mpr h₂⟩
  refine ⟨v,(gh_larson_enum_select_iff Z).mpr ⟨b,pair,(vUnique v).mpr rfl⟩,?_⟩
  intro v' sel
  obtain ⟨b',pair',picked⟩ := (gh_larson_enum_select_iff Z).mp sel
  exact (vUnique v').mp (J.unique pair' pair ▸ picked)

set_predicate GhLarsonSelectedEnumerationSet / ghLarsonSelectedEnumerationSet_m (S Y δ X Es) in M using Z :=
  ⟪∀ e, e ∈ Es ↔ ∃ y ∈ Y, GhLarsonEnumerationSelect(S,δ,X,y,e)⟫

theorem gh_larson_selected_family_exists {S δ X Y : M.Domain}
    (hasGenerator : ∃ y, M.mem y Y)
    (hasDefinable : ∀ y, M.mem y Y → ∀ b, KPair_d M b S y →
      ∃ e, Ob_d b e ∧ GhLarsonLegalEnumeration_d Z δ X e) :
    ∃ Es F, GhLarsonSelectedEnumerationSet Z S Y δ X Es ∧ GhLarsonEnumerationFamily Z Es X δ ∧
      M.IsSetFunctionFromTo J F Y Es ∧ M.IsSetSurjectiveOnto J F Y Es ∧
      ∀ y e, Rd_entry_d y e F ↔ M.mem y Y ∧ GhLarsonEnumerationSelect Z S δ X y e := by
  have one y (yY : M.mem y Y) := gh_larson_enum_select_exists_unique Z (hasDefinable y yY)
  obtainₛ Es,EsRead := ⟪y ∈ Y ↦ e | GhLarsonEnumerationSelect(S,δ,X,y,e)⟫
  case unique =>
    intro y yY e f es fs
    obtain ⟨v,_,vUnique⟩ := one y yY
    exact (vUnique e es).trans (vUnique f fs).symm
  obtainₛ (point) F,Fn,read := ⟪y ∈ Y ↦ e ∈ Es | GhLarsonEnumerationSelect(S,δ,X,y,e)⟫ using J
  case unique =>
    intro y yY e e' he he'
    obtain ⟨v,_,vUnique⟩ := one y yY
    exact (vUnique e he).trans (vUnique e' he').symm
  case bound => exact fun y e yY he => (EsRead e).mpr ⟨y,yY,he⟩
  have edges y e : Rd_entry_d y e F ↔ M.mem y Y ∧ GhLarsonEnumerationSelect Z S δ X y e := read y e
  refine ⟨Es,F,EsRead,⟨?_,?_⟩,Fn,?_,edges⟩
  · intro e ee
    obtain ⟨y,_,sel⟩ := (EsRead e).mp ee
    obtain ⟨_,_,_,fe,_⟩ := gh_larson_enum_select_legal Z sel
    exact fe.1
  · intro x xx
    obtain ⟨y,yY⟩ := hasGenerator
    obtain ⟨e,sel,_⟩ := one y yY
    obtain ⟨a,_,aδ,_,onto⟩ := gh_larson_enum_select_legal Z sel
    obtain ⟨i,ia,hit⟩ := onto x xx
    exact ⟨i,aδ i ia,e,(EsRead e).mpr ⟨y,yY,sel⟩,hit⟩
  · intro e ee
    obtain ⟨y,yY,sel⟩ := (EsRead e).mp ee
    exact ⟨y,yY,(edges y e).mpr ⟨yY,sel⟩⟩

#print axioms gh_larson_generator_set_exists
#print axioms gh_larson_generator_set_unique
#print axioms gh_larson_enum_select_exists_unique
#print axioms gh_larson_selected_family_exists
end UltimateL.Intro.RankMarker
