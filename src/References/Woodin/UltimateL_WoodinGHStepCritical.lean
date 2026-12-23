import UltimateL_WoodinGHStepSmall

/-! Foundation inside the ambient model gives a membership-minimal
moved object. Its image gains a point outside the entire map range. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

set_option maxHeartbeats 3600000 in
set_predicate GhStepCritical / ghStepCritical_m (C T f z p p') in M using Z.1, J :=
  ⟪(∃ U, tc_sat_l(z,U) ∧ p ∈ U) ∧ p ∈ C ∧ p' ∈ T ∧ rd_entry0_sat_l(p,p',f) ∧
    (∀ a ∈ p, rd_entry0_sat_l(a,a,f)) ∧ p ⊆ p' ∧
    (∃ b ∈ p', ¬ b ∈ p ∧ ∀ a ∈ C, ¬ rd_entry0_sat_l(a,b,f)) ∧
    ∀ A, rd_entry0_sat_l(A,A,f) → (∀ i ∈ A, rd_entry0_sat_l(i,i,f)) →
      ∀ e ∈ C, ¬ Formula.satisfies_isInjectionFromTo_iff(e,p,A)⟫

include hw map tt in
set_option maxHeartbeats 3400000 in
theorem gh_step_critical (zz : Rd_entry_d z z' f) (ne : z ≠ z') :
    ∃ p p', GhStepCritical Z C T f z p p' := by
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  obtain ⟨U,tc⟩ := ZF.tc_exists_l J Z z
  obtainₛ G,read := ⟪a ∈ U | ¬ rd_entry0_sat_l(a,a,f)⟫
  have zc := emb.1.1.input_mem_of_pairMember zz
  obtain ⟨p,pg,minimal⟩ := KP.mem_minimal_exists_d K
    ⟨z,(read z).mpr ⟨tc.2.1,fun h => ne (emb.1.1.1.2 z z z' h zz)⟩⟩
  obtain ⟨pu,moved⟩ := (read p).mp pg
  have pc := tc.2.2 C map.1 zc p pu
  obtain ⟨p',pt,pp⟩ := emb.1.1.2.2 p pc
  have point a (ap : M.mem a p) : Rd_entry_d a a f :=
    Classical.byContradiction fun h => minimal a ((read a).mpr ⟨tc.1 p pu a ap,h⟩) ap
  have sub : M.MemberSubset p p' :=
    fun a ap => (emb.member_l J Z hw mc mt (point a ap) pp).mp ap
  have gain : ∃ b, M.mem b p' ∧ ¬ M.mem b p := by
    apply Classical.byContradiction
    intro no
    have eq := Z.1.eq_of_same_members p p' (fun b =>
      ⟨sub b,fun bp => Classical.byContradiction fun h => no ⟨b,bp,h⟩⟩)
    subst p'
    exact moved pp
  obtain ⟨b,bp,missing⟩ := gain
  have outside a (_ : M.mem a C) (ab : Rd_entry_d a b f) : False := by
    have ap := (emb.member_l J Z hw mc mt ab pp).mpr bp
    have eq := emb.1.1.1.2 a a b (point a ap) ab
    exact missing (eq ▸ ap)
  refine ⟨p,p',⟨U,tc,pu⟩,pc,pt,pp,point,sub,⟨b,bp,missing,outside⟩,?_⟩
  intro A aa fixed e ec inj
  obtain ⟨a,ap,ab⟩ := gh_step_onto Z hw map tt pp aa fixed ec inj b bp
  exact outside a (map.1 p pc a ap) ab

#print axioms gh_step_critical
end UltimateL.Intro.RankMarker
