import UltimateL_WoodinGHUnionFullSample

/-! Under trace, a single countable set in the outside model contains every real captured by any UB seed. Use the actual top model, whose seed is a pointclass. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}


variable {V₁ : Structure.{0}} (C₁ : V₁.Models ZFC)
    (cnt : ∃ h : Nat → V₁.Domain, Function.Surjective h)
local_alias "D₁" => ZFC.models_zf_l C₁
local_alias "J₁" => pairs C₁
variable (pc : Wd_proper_d J₁) {w₁ R₁ Γ₁ A₁ S₁ P₁ : V₁.Domain}
    (rv : Baire_d J₁ w₁ R₁) (good : TopGamma (M:=V₁) w₁ R₁ Γ₁)
    (trace₁ : Trace (M:=V₁) R₁ Γ₁)
    (tr₁ : V₁.SatisfiesSentence traceSentence)

include cnt pc rv good trace₁ in
set_option maxHeartbeats 2800000 in
theorem gh_union_capture_sample :
    ∃ S, V₁.MemberSubset S R₁ ∧ V₁.CardinalLessOrEqual J₁ S w₁ ∧
      ∀ x, V₁.mem x R₁ → RealCapture D₁ R₁ Γ₁ x → V₁.mem x S := by
  have sep : ThetaSeparates D₁ R₁ Γ₁ := Wadge.trace_theta C₁ cnt pc rv good trace₁
  obtain ⟨p,T,pair,tc,law⟩ := trace₁
  have t : Seed (M:=V₁) Γ₁ R₁ T := ⟨p,fun x => (pair x).trans or_comm,tc⟩
  let W := la_model_zf_l T D₁ t.transitive
  let L := relativeModel D₁ T
  let k := ZF.modelsKP W
  let r := t.real D₁
  let G : L.Domain := ⟨Γ₁,t.contains_left D₁⟩
  let h := la_inner_l D₁ t.transitive
  let e : FullMap L V₁ := ⟨Subtype.val,h.inj,h.full⟩
  have det := (ad_axiom_sat_l k).mp
    (Wadge.trace_ad C₁ cnt pc rv good ⟨p,T,pair,tc,law⟩ t)
  obtain ⟨v,lo⟩ := Wadge.reflect_reals D₁ W h (r:=r) rv
  have ev := KP.kp_omega_image_eq_l k (ZF.modelsKP D₁) e.map e.inj e.full lo.1 rv.1
  have high : Baire_d J₁ (e.map v) (e.map r) := ev.symm ▸ rv
  have rcc := gh_choice_of_full_reals W C₁ e lo high
  obtain ⟨S,sr,⟨F,ff,onto⟩,all⟩ := gh_union_od_sample W lo det rcc
  obtain ⟨H,inj,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W (kp_pair_l k)
    (lo.1.isOrdinal k) (fn0_function_l k ff) onto
  have small : V₁.CardinalLessOrEqual J₁ (e.map S) (e.map v) :=
    ⟨e.map H,image_injection_l e.map e.inj e.full inj⟩
  rw [ev] at small
  have pow : L.IsPowerSetOf G r := by
    intro B
    exact (law B.val).trans (Iff.trans (and_iff_left B.property)
      (show V₁.MemberSubset (e.map B) (e.map r) ↔ L.MemberSubset B r from
        image_subset_iff_l e.map e.inj e.full))
  have ro := gh_baire_od W lo
  have go := gh_power_od W ro pow
  obtain ⟨q,hq⟩ := (kp_pair_l k).total r G
  have qo := ob_pair_l W v (ob_of_od_l W v ro) (ob_of_od_l W v go) hq
  refine ⟨e.map S,(image_subset_iff_l e.map e.inj e.full).mpr sr,small,?_⟩
  intro x xr cap
  obtain ⟨y,yr,ey⟩ := (e.full r x).mp xr
  have cy : RealCapture D₁ (e.map r) (e.map G) (e.map y) := ey.symm ▸ cap
  have ob := RelativeCode.ob_of_capture D₁ W h hq yr sep cy
  have od := (ob_ordinal_parameter_l W (lo.1.isOrdinal k)).mp (ob_trans_l W qo ob)
  exact (e.full S x).mpr ⟨y,all y yr od,ey⟩

include cnt pc rv tr₁ in
theorem gh_union_pass_sample :
    ∃ S, V₁.MemberSubset S R₁ ∧ V₁.CardinalLessOrEqual J₁ S w₁ ∧
      ∀ x, V₁.mem x R₁ → GhFixedPass C₁ w₁ R₁ x → V₁.mem x S := by
  obtain ⟨a,R,Γ,av,g,trace⟩ := (satisfies_trace D₁).mp tr₁
  have aw := av.1.eq_l C₁.1 rv.1
  subst a
  have eq := baire_unique_l J₁ C₁.1 av rv
  subst R
  obtain ⟨S,sr,sm,hit⟩ := gh_union_capture_sample C₁ cnt pc rv g trace
  exact ⟨S,sr,sm,fun x xr h => hit x xr ((gh_ambient_pass_iff C₁ cnt pc rv g trace xr).mp h)⟩

#print axioms gh_union_capture_sample
#print axioms gh_union_pass_sample
end UltimateL.Intro.RankMarker
