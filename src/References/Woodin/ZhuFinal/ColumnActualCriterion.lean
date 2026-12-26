import ColumnExactCriterion
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource UltimateL.RouteOrdGame
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "ZV" => ZFC.models_zf_l C

theorem actual_fixed_iff_some_positive_alphabet_below_theta {w R Γ A S T : V.Domain}
    (count : ∃ f : Nat → V.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=V) w R Γ) (tr : Trace (M:=V) R Γ)
    (ag : V.mem A Γ) (s : Seed (M:=V) A R S) (big : Seed (M:=V) Γ R T) :
    let L := relativeModel ZV S
    let D := relativeModel ZV T
    let W₀ := la_model_zf_l S ZV s.transitive
    let Z₀ := la_model_zf_l T ZV big.transitive
    ∃ j : FullMap L D, (∀ y,(j.map y).val=y.val) ∧ j.map (s.real ZV)=big.real ZV ∧
    ∀ v θ x f g : L.Domain, Baire_d (kp_pair_l (ZF.modelsKP W₀)) v (s.real ZV) →
      Kc_index_d (kp_pair_l (ZF.modelsKP W₀)) v f g → Theta (kp_pair_l (ZF.modelsKP W₀)) (s.real ZV) θ →
      ((∃ E, GhFixedGoal (M:=L) x f g E (s.real ZV) ∧ GhTwoSuslin W₀ v (s.real ZV) E) ↔
       ∃ (α : L.Domain) (H : D.Domain), L.mem α θ ∧
          GhMarkedCapsule (M:=D) H (j.map (s.real ZV)) (j.map x) (j.map f) (j.map g) ∧
          PositiveCarrierAt Z₀ (j.map v) (j.map (s.real ZV)) (j.map f) (j.map g) H (j.map α)) := by
  intro L D W₀ Z₀
  obtain ⟨sub,ub⟩ := (top A).mp ag
  obtain ⟨dAD,j,cj,sr,cover⟩ := gh_trace_common_ad_scale_cover_l C count pc real top tr sub ub s big
  refine ⟨j,cj,sr,?_⟩
  intro v θ x f g nr idx nt
  have aD := (ad_axiom_sat_l (ZF.modelsKP Z₀)).mp dAD
  have aL := gh_trace_ad V C count pc ((satisfies_trace ZV).mpr ⟨w,R,Γ,real,top,tr⟩) real sub ub s
  have dL := gh_relative_dc C real sub s v nr.1
  let l := la_inner_l ZV big.transitive
  let m : FullMap D V := ⟨Subtype.val,l.inj,l.full⟩
  obtain ⟨v',rv⟩ := Wadge.reflect_reals ZV Z₀ l (r:=big.real ZV) real
  obtain rfl : v'=j.map v := rv.1.eq_l Z₀.1 (image_omega_kp_l j.map j.inj j.full W₀ (ZF.modelsKP Z₀) nr.1)
  have same := sr.symm ▸ rv
  have ww : w=m.map (j.map v) := real.1.eq_l ZV.1 (image_omega_kp_l m.map m.inj m.full Z₀ (ZF.modelsKP ZV) rv.1)
  have full : Baire_d (pairs C) (m.map (j.map v)) (m.map (big.real ZV)) := ww ▸ real
  exact fixed_scs_iff_outer_small_capsule Z₀ W₀ j nr same aL dL aD
    (sr.symm ▸ gh_choice_of_full_reals Z₀ C m rv full) idx nt
#print axioms actual_fixed_iff_some_positive_alphabet_below_theta
end UltimateL.RouteCol
