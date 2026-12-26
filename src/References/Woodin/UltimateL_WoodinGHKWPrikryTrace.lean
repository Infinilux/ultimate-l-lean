import UltimateL_WoodinGHKWPrikryGround
import UltimateL_WoodinGHMeasuredDescent

/-! Complete instantiation of the exterior forcing and its definable ground
for the principal traced model. Even the forcing parameter and the generic
are produced rather than presupposed. This does not assert the Woodin
sequence or a derived-model identification. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_kw_hod_ordinal_seed {τ Y : M.Domain} (o : M.IsOrdinal τ)
    (s : M.MemberSubset Y τ) : Hb_d Y Y :=
  ha_of_members_l Z (oa_bracket_l.mpr (ob_parameter_l Z Y))
    (fun a ay => ha_ordinal_l Z false Y (o.mem (s a ay)))

structure GhKWExterior (w R A Y D U S E P O : M.Domain) (G : M.Domain → Prop) : Prop where
  degrees : GhKWDegrees Y R D
  cones : GhKWMartin Y R D U
  frame : GhKWFrame Z w D U S E P O
  cc : Cc_d w D U
  generic : Generic_d M P O P G
  ground :
    let V := extension_l M Z P O P G
    let W := preserves_zf_l frame.preorder Z generic
    ∃ e : FullMap M V, (∀ a, Gval_d M P O P G a (e.map a)) ∧
      (∀ v, V.IsOrdinal v ↔ ∃ a, M.IsOrdinal a ∧ e.map a=v) ∧
      Baire_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map R) ∧
      GhKWDecoded (e.map Y) (e.map R) (e.map A) ∧ Hb_d (e.map Y) (e.map Y) ∧
      ∀ x, GhKWGround W (e.map Y) x ↔ ∃ a : M.Domain, e.map a=x

/-- The very same ordinal code Y from the principal original model controls
the cone ultrafilter, belongs to both parameter HODs, and gives the entire
old universe as a pure first-order class in its genuine forcing extension. -/
theorem gh_kw_traced_exterior {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ f : Nat → V.Domain, Function.Surjective f)
    (pc : Wd_proper_d (pairs C)) (tr : V.SatisfiesSentence traceSentence)
    {w R A S : V.Domain} (real : Baire_d (pairs C) w R) (sub : V.MemberSubset A R)
    (ub : UniversalBaire (M:=V) w R A) (seed : Seed (M:=V) A R S) :
    let D := ZFC.models_zf_l C
    let L := relativeModel D S
    let W := la_model_zf_l S D seed.transitive
    let r := seed.real D
    let a : L.Domain := ⟨A,seed.contains_left D⟩
    ∃ v θ τ Y T Dg U F E P O : L.Domain,
      Baire_d (kp_pair_l (ZF.modelsKP W)) v r ∧ Theta (kp_pair_l (ZF.modelsKP W)) r θ ∧
      L.mem τ θ ∧ L.IsOrdinal τ ∧ L.MemberSubset Y τ ∧ Hb_d Y Y ∧
      GhKWDecoded Y r a ∧ Seed (M:=L) Y r T ∧ (∀ z, La_d T z) ∧
      (∃ p,L.mem p P) ∧ ∀ p, L.mem p P → ∃ G, G p ∧ GhKWExterior W v r a Y Dg U F E P O G := by
  intro D L W r a
  obtain ⟨det,_,v,θ,nr,th,dc,_⟩ := gh_traced_local_ad_plus_checked V C count pc tr real sub ub seed
  obtain ⟨τ,Y,T,tt,ot,ys,read,sc,all⟩ := gh_kw_traced_ordinal_seed C count pc tr real sub ub seed θ th
  obtain ⟨Dg,U,F,E,P,O,dom,cones,filt,cc,words,upper,cond,order,pre,ne,hasGen⟩ :=
    gh_kw_prikry_forcing W nr det dc Y
  let f : GhKWFrame W v Dg U F E P O := ⟨nr.1,filt,words,upper,cond,order,pre⟩
  obtain ⟨n,surj⟩ := gh_count_submodel (V:=V) (N:=L) count Subtype.val (fun _ _ h => Subtype.ext h)
  refine ⟨v,θ,τ,Y,T,Dg,U,F,E,P,O,nr,th,tt,ot,ys,gh_kw_hod_ordinal_seed W ot ys,
    read,sc,all,ne,fun p pp => ?_⟩
  obtain ⟨G,gen,hit⟩ := hasGen n surj p pp
  obtain ⟨e,old,ords,same,rd,ground⟩ := gh_kw_prikry_ground W f cc nr read sc all gen
  let X := extension_l L W P O P G
  let ZE := preserves_zf_l pre W gen
  have yτ : X.MemberSubset (e.map Y) (e.map τ) :=
    (image_subset_iff_l e.map e.inj e.full).mpr ys
  exact ⟨G,hit,dom,cones,f,cc,gen,e,old,ords,same,rd,
    gh_kw_hod_ordinal_seed ZE ((ords _).mpr ⟨τ,ot,rfl⟩) yτ,ground⟩

#print axioms gh_kw_hod_ordinal_seed
#print axioms gh_kw_traced_exterior
end UltimateL.Intro.RankMarker
