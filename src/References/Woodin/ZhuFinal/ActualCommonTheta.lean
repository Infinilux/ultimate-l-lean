import FixedCommonTheta
import UBScaleGhTraceComplete
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.HODSeat.UBScaleSource
open UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- No marked minimum is needed to get strict Theta: positive and negative
trees of an arbitrary successful test in the common model are sufficient. -/
theorem strict_theta_of_gap_and_common_trees {w R θ I x f g : N.Domain} {η : M.Domain}
    (gap : GhIndexedGap W w R θ I x f g) (same : Baire_d J (e.map w) (e.map R))
    (ad : AD_d J) (big : Theta J (e.map R) η)
    (source : ∀ B,N.MemberSubset B R → ∃ Ω,M.IsOrdinal Ω ∧ GhOrdinaryProjection Z (e.map w) Ω (e.map B)) :
    M.mem (e.map θ) η := by
  apply Classical.byContradiction
  intro hn
  have all {B} (br : N.MemberSubset B R) : ∃ γ,N.IsOrdinal γ ∧ GhOrdinaryProjection W w γ B := by
    obtain ⟨Ω,oo,pt⟩ := source B br
    apply Classical.byContradiction
    intro h
    exact hn (external_only_tree_theta_cut Z W e gap.real same ad gap.theta big (fun a oa tr=>h ⟨a,oa,tr⟩) oo pt).1
  obtain ⟨B,br,success⟩ := gap.start
  obtainₛ D,neg := ⟪z ∈ R | z ∉ B⟫
  obtain ⟨p,op,pp⟩ := all br
  obtain ⟨q,oq,qp⟩ := all (B:=D) (fun z hz=>((neg z).mp hz).1)
  exact gap.miss ⟨decode,decode_closed,B,success,
    (gh_martin_two_suslin W gap.real gap.ad gap.dc gap.theta ⟨br,D,p,q,neg,op,pp,oq,qp⟩).1⟩

section
variable (C : M.Models ZFC)
local_alias "B" => ZFC.models_zf_l C
local_alias "P" => kp_pair_l (ZF.modelsKP B)

/-- Native trace variant: the common trees, D's AD, inclusion and agreement on reals
are all supplied by the concrete universally Baire coordinate-scale theorem.
A purported indexed gap in this same principal seed forces θ_N < θ_D. -/
theorem actual_trace_gap_strict_common_theta {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain,Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d P w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T) :
    let L := relativeModel B S
    let D := relativeModel B T
    let W := la_model_zf_l S B small.transitive
    let Z := la_model_zf_l T B big.transitive
    ∀ (v θ I x f g : L.Domain) (η : D.Domain),
    GhIndexedGap W v (small.real B) θ I x f g →
    Theta (kp_pair_l (ZF.modelsKP Z)) (big.real B) η → M.mem θ.val η.val := by
  intro L D W Z v θ I x f g η gap th
  obtain ⟨ad,e,inc,rr,trees⟩ := gh_trace_common_ad_scale_cover_l C count pc real top tr sub ub small big
  have hw := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) gap.real.1
  obtain ⟨h,rv⟩ := Wadge.reflect_reals B Z (la_inner_l B big.transitive) (r:=big.real B) real
  obtain rfl : h=e.map v := rv.1.eq_l Z.1 hw
  have upper : Baire_d (kp_pair_l (ZF.modelsKP Z)) (e.map v) (e.map (small.real B)) := rr.symm ▸ rv
  have lt : D.mem (e.map θ) η := strict_theta_of_gap_and_common_trees Z W e gap upper
    ((ad_axiom_sat_l (ZF.modelsKP Z)).mp ad) (rr.symm ▸ th) (by
      intro E er
      obtain ⟨v',α,Q,F,U,ba,oa,q,ff,t,eq⟩ := trees E er
      obtain rfl := ba.1.eq_l Z.1 hw
      exact ⟨α,oa,Q,F,U,q,ff,t,fun y _=>eq y⟩)
  change M.mem (e.map θ).val η.val at lt
  exact inc θ ▸ lt
end

#print axioms strict_theta_of_gap_and_common_trees
#print axioms actual_trace_gap_strict_common_theta
end UltimateL.RouteOrdGame
