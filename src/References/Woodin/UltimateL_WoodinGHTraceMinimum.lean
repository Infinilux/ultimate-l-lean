import UltimateL_WoodinGHMinimumOfClosure

/-! A trace countermodel supplies all the determinacy and regularity
needed for its own Wadge minima. We only make this argument inside
that model. No global closure assertion on UB sets is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
open UltimateL.Intro.Category UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

def GhMinimumIn {V : Structure.{0}} (C : V.Models ZFC) : Prop :=
  ∀ {ω R B S}, Baire_d (pairs C) ω R → V.MemberSubset B R →
    UniversalBaire (M := V) ω R B → ∀ seed : Seed (M := V) B R S,
    let D := ZFC.models_zf_l C
    let L := la_model_zf_l S D seed.transitive
    ∀ v F, Baire_d (kp_pair_l (ZF.modelsKP L)) v (seed.real D) →
      Fseq_space_d (kp_pair_l (ZF.modelsKP L)) v v F → GhDegreeMinimum L (seed.real D) F

set_option maxHeartbeats 1000000 in
theorem gh_minimum_in_of_trace {V : Structure.{0}} (C : V.Models ZFC)
    (cnt : ∃ f : Nat → V.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (tr : V.SatisfiesSentence traceSentence) : GhMinimumIn C := by
  intro ω R B S real sub ub seed D Z w F native finite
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
  let N := relativeModel D S
  let U := seed.real D
  let j := la_inner_l D seed.transitive
  let e : FullMap N V := ⟨Subtype.val,j.inj,j.full⟩
  have ad := Wadge.inner_ad Z j C cnt pc (r := U) real
    (fun a h => closed a.val ((image_subset_iff_l _ j.inj j.full).mpr h) a.property)
  have eq : ω = e.map w := real.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP D) native.1)
  have full : Baire_d (pairs C) (e.map w) (e.map U) := eq ▸ real
  have dc : DcOnRealSubsets Z w U := fun _ _ _ => gh_dc_of_full_reals Z C e native full
  have semi := unary_wadge_semilinearity_of_ad_sentence Z native ad
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z U
  apply (gh_degree_minimum_iff_no_wadge_descent Z native finite semi power dc).mpr
  intro Q chain
  have cc := gh_choice_of_full_reals Z C e native full
  obtain ⟨d,_,dw⟩ := native.1.1.1
  obtain ⟨Head,small,flips⟩ := gh_actual_descent_color Z native
    ((ad_axiom_sat_l (ZF.modelsKP Z)).mp ad) cc chain (d := d)
  have bad := gh_native_color_not_ground_ub Z C e native full dw flips
  have baire := closed Head.val ((image_subset_iff_l e.map e.inj e.full).mpr small) Head.property
  exact bad (eq ▸ baire)

#print axioms gh_minimum_in_of_trace
end UltimateL.Intro.RankMarker
