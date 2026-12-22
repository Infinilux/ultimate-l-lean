import UltimateL_WoodinGHLowDefinition
import UltimateL_WoodinGHFullReals
import UltimateL_WoodinOuterJensen

/-! Start in the actual UB-generated relative model. It contains all
ambient reals. Supply the coding functions from its HOD, then produce
a seed, a code and countable choice of reals in the relative model. -/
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

theorem gh_relative_code {V : Structure.{0}} (C : V.Models ZFC)
    {ω R A S : V.Domain} (real : Baire_d (pairs C) ω R)
    (sub : V.MemberSubset A R) (t : Seed (M := V) A R S) :
    let D := ZFC.models_zf_l C
    let L := relativeModel D S
    let B := la_model_zf_l S D t.transitive
    let K := hod_model_l B
    let HZ := ZFC.models_zf_l (hod_zfc B)
    let U := t.real D
    ∀ {w f g x : K.Domain}, K.IsOmega w → Kc_index_d (kp_pair_l (ZF.modelsKP HZ)) w f g →
      V.mem x.val.val R → Od_d (M := L) x.val →
      Baire_d (kp_pair_l (ZF.modelsKP B)) w.val U ∧ Rcc_d (kp_pair_l (ZF.modelsKP B)) w.val U ∧
      ∃ E P, GhSelectedCode (M := L) w.val U f.val g.val x.val E P := by
  intro D L B K HZ U w f g x hw idx out od
  have j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨u,hu⟩ := Wadge.reflect_reals D B j (r := U) real
  let i := ghHodIncl B
  obtain rfl : u = w.val := hu.1.eq_l B.1 (image_omega_kp_l i.map i.inj i.full HZ (ZF.modelsKP B) hw)
  have eq : ω = e.map w.val := real.1.eq_l D.1 (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) hu.1)
  have full : Baire_d (pairs C) (e.map w.val) (e.map U) := eq ▸ real
  obtain ⟨s,hs⟩ := seed_exists B a U
  have eqs : s.val = S := (hs.image D B j).unique D t
  have all : ∀ y : L.Domain, La_d s y := by
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
    rw [id]
    exact la_model_all_l D t.transitive
  exact ⟨hu,gh_choice_of_full_reals B C e hu full,
    gh_selected_code_exists B (A := a) (x := x.val) hu (idx.image_l HZ B i.map i.inj i.full hw)
      (fun y hy => sub y.val hy) hs all out od⟩

variable (d : RankCut W)
local_alias "K" => d.model W
variable (k : K.Models ZFC)
local_alias "D" => ZFC.models_zf_l k

set_option maxHeartbeats 1000000 in
theorem gh_low_code_descent (minimum : GhUBMinimum)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f) (ult : Ultimate D)
    {w r x : K.Domain} (real : Baire_d (pairs k) w r) (xr : K.mem x r)
    {R E P : M.Domain} {z f g : H.Domain} (upper : Baire_d J w.val.val R)
    (hz : ∀ a, ¬ H.mem a z) (zw : H.mem z w.val)
    (idx : Kc_index_d I w.val f g) (choice : Rcc_d J w.val.val R)
    (code : GhSelectedCode (M := M) w.val.val R f.val g.val x.val.val E P)
    (low : GhDelta21 (M := M) R x.val.val f.val g.val E)
    (trees : GhNamedTrees Z w.val z f g R E)
    (systems : ∀ b, H.mem b r.val → GhNegativeSystems Z d w.val
      (GhColumnQuery Z w.val.val R P b.val)) :
    CodedWitness W d D w r x := by
  obtain ⟨sub,read,Y,F,A,S,wf,edge,sa,seed,law,sy,ready⟩ := code
  have lower := cut_baire_up W d D real
  let e := ghHodIncl Z
  have idx' := idx.image_l W Z e.map e.inj e.full lower.1
  have od := gh_od_of_sigma21 Z upper (hod_od_l x.val.property) (hod_od_l f.property)
    (hod_od_l g.property) sub low.1
  obtain ⟨B,elem⟩ := gh_named_hc_truth Z lower upper hz zw idx od trees
  obtain ⟨Q,_,read'⟩ := hc_name_edges W (R := r.val) (ω := w.val) (f := f) (g := g) (E := B)
  let p := ghCountedQuery W lower idx read'
  let q := ghCountedQuery Z upper idx' read
  have c : GhHcComparison p q e := ⟨rfl,rfl,rfl,fun φ v hv => elem φ v hv⟩
  exact gh_measured_descent Z d k minimum count ult real xr c (fun _ => id) idx
    choice wf edge sa seed sy ready law systems

#print axioms gh_relative_code
#print axioms gh_low_code_descent
end UltimateL.Intro.RankMarker
