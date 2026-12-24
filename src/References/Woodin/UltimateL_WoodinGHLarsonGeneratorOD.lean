import UltimateL_WoodinGHLarsonEnumerationFamily

/-! Constructible over the same set of ordinals and real implies
ordinal-definable from their ordered pair, *inside the model in which
the selector is executed*. The three constituents of the transitive
seed are covered by an ordinal, the singleton-real transitive hull,
and finitely many definable objects. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
include Z

private theorem gh_larson_ob_upair {b p a c : M.Domain}
    (obA : Ob_d b a) (obC : Ob_d b c) (hp : Pair_d M p a c) : Ob_d b p := by
  let φ : UnarySchema 2 := ⟨closedₛ pair0_m .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => c),fun _ => a⟩
  refine ob_closed_l Z b φ ρ (Fin.cases obA (fun _ => obC)) (fun q => ?_)
  apply (UnarySchema.read_open _ _ ρ q).trans
  exact (pair0_sat_l Z.1 (ρ.push q) .newest (.bound 1) (.bound 2)).trans
    ⟨fun g => Z.1.eq_of_same_members q p (fun t => (g t).trans (hp t).symm),fun eq => eq.symm ▸ hp⟩

private theorem gh_larson_ob_tc {b p T : M.Domain}
    (obP : Ob_d b p) (tcP : Tc_d p T) : Ob_d b T := by
  let φ : UnarySchema 1 := ⟨closedₛ tc_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => p,fun _ => p⟩
  refine ob_closed_l Z b φ ρ (fun _ => obP) (fun q => ?_)
  apply (UnarySchema.read_open _ _ ρ q).trans
  exact (tc_sat_l (ρ.push q) (.bound 1) .newest).trans
    ⟨fun g => tc_unique_l Z.1 g tcP,fun eq => eq.symm ▸ tcP⟩

theorem gh_larson_seed_od {w κ S y b T : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (Sκ : M.MemberSubset S κ)
    (real : Fn0_d w w y) (pair : KPair_d M b S y) (seed : Seed (M:=M) S y T) :
    Ob_d b T ∧ ∀ a, M.mem a T → Ob_d b a := by
  obtain ⟨p,hp,tcP⟩ := seed
  obtain ⟨obS,obY⟩ := ob_pair_components_l Z b (ob_parameter_l Z b) pair
  have obP := gh_larson_ob_upair Z obS obY hp
  obtainₛ sy,hsy := ⟪{y,y}⟫
  obtain ⟨Q,tcQ⟩ := ZF.tc_exists_l J Z sy
  have yQ := tcQ.1 sy tcQ.2.1 y ((hsy y).mpr (.inl rfl))
  have obSy := gh_larson_ob_upair Z obY obY hsy
  let φ : UnarySchema 1 := ⟨.mem 0 1⟩
  let ρ : Env M 1 := ⟨fun _ => sy,fun _ => sy⟩
  have ySy : Ob_d sy y := ob_closed_l Z sy φ ρ (fun _ => ob_parameter_l Z sy)
    (fun a => (hsy a).trans or_self_iff)
  have allY : ∀ a, M.mem a sy → Fn0_d w w a :=
    fun a ha => ((hsy a).mp ha).elim (fun e => e.symm ▸ real) (fun e => e.symm ▸ real)
  have syY : ∀ a, M.mem a sy → Oa_d false sy a :=
    fun a ha => (oa_bracket_l).mpr (((hsy a).mp ha).elim (fun e => e.symm ▸ ySy) (fun e => e.symm ▸ ySy))
  have inQ : ∀ a, M.mem a Q → Ob_d b a := fun a ha =>
    ob_trans_l Z obSy (oa_bracket_l.mp ((tc_real_oa_l Z false ow allY tcQ syY).2 a ha))
  obtainₛ H,hH := ⟪{p,S}⟫
  obtainₛ W,hW := ⟪κ ∪ Q⟫
  obtainₛ V,hV := ⟪W ∪ H⟫
  have readV (a : M.Domain) : M.mem a V ↔ (M.mem a κ ∨ M.mem a Q) ∨ (a=p ∨ a=S) :=
    (hV a).trans (or_congr (hW a) (hH a))
  have transV : M.TransitiveSet V := by
    intro a av t ta
    apply (readV t).mpr
    rcases (readV a).mp av with (aκ|aQ)|(rfl|rfl)
    · exact .inl (.inl (oκ.transitive a aκ t ta))
    · exact .inl (.inr (tcQ.1 a aQ t ta))
    · exact ((hp t).mp ta).elim (fun e => .inr (.inr e))
        (fun e => .inl (.inr (e.symm ▸ yQ)))
    · exact .inl (.inl (Sκ t ta))
  have pV : M.mem p V := (readV p).mpr (.inr (.inl rfl))
  refine ⟨gh_larson_ob_tc Z obP tcP,fun a ha => ?_⟩
  rcases (readV a).mp (tcP.2.2 V transV pV a ha) with (aκ|aQ)|(rfl|rfl)
  · exact ob_ordinal_l Z b (oκ.mem aκ)
  · exact inQ a aQ
  · exact obP
  · exact obS

theorem gh_larson_s_constructible_od {w κ S y b a : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (Sκ : M.MemberSubset S κ)
    (real : Fn0_d w w y) (pair : KPair_d M b S y) (constructible : GhSIn S y a) : Ob_d b a := by
  obtain ⟨T,seed⟩ := seed_exists Z S y
  obtain ⟨hT,all⟩ := gh_larson_seed_od Z ow oκ Sκ real pair seed
  obtain ⟨α,U,⟨oα,lev⟩,au⟩ := (gh_s_in_iff Z seed).mp constructible
  exact oa_bracket_l.mp (ja_oa_l Z false oα (oa_bracket_l.mpr hT)
    (fun x hx => oa_bracket_l.mpr (all x hx)) lev a au)

theorem gh_larson_native_generator_zfc {w κ S y : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (Sκ : M.MemberSubset S κ)
    (real : Fn0_d w w y) (gen : GhLarsonNativeGenerator (M:=M) S y) : M.Models ZFC := by
  obtain ⟨b,pair⟩ := J.total S y
  exact ja_ob_zfc_l Z b (fun a => gh_larson_s_constructible_od Z ow oκ Sκ real pair (gen a))

/-- Run in the local model. A single legal enumeration suffices;
all generator-real choices and the true family are obtained internally. -/
theorem gh_larson_native_selected_family_exists {w κ S R Y δ X : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (Sκ : M.MemberSubset S κ)
    (real : ∀ y, M.mem y R → Fn0_d w w y)
    (generators : GhLarsonGeneratorSet (M:=M) S R Y) (nonempty : ∃ y, M.mem y Y)
    (enum : ∃ e, GhLarsonLegalEnumeration_d Z δ X e) :
    ∃ Es F, GhLarsonSelectedEnumerationSet Z S Y δ X Es ∧ GhLarsonEnumerationFamily Z Es X δ ∧
      M.IsSetFunctionFromTo J F Y Es ∧ M.IsSetSurjectiveOnto J F Y Es ∧
      ∀ y e, Rd_entry_d y e F ↔ M.mem y Y ∧ GhLarsonEnumerationSelect Z S δ X y e := by
  apply gh_larson_selected_family_exists Z nonempty
  intro y yY b pair
  obtain ⟨e,enumE⟩ := enum
  obtain ⟨yr,gen⟩ := (generators y).mp yY
  exact ⟨e,gh_larson_s_constructible_od Z ow oκ Sκ (real y yr) pair (gen e),enumE⟩

#print axioms gh_larson_seed_od
#print axioms gh_larson_s_constructible_od
#print axioms gh_larson_native_generator_zfc
#print axioms gh_larson_native_selected_family_exists
end UltimateL.Intro.RankMarker
