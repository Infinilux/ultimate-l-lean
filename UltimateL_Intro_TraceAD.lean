import UltimateL_Intro_UBDeterminacy

/-!
# Transporting real games and the AD consequence of the trace hypothesis

A strategy on finite natural histories can be encoded by a real.
YesMetaZFC's bounded game certificates therefore make determinacy
absolute for two models with the same reals, for payoffs in both.
In the intended application the ambient model has Choice, and
determinacy is asserted only of the smaller model.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


open LargeCardinal
variable (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e)
    {r t a v : N.Domain} {w R Γ T : M.Domain}

include inner in
theorem det_absolute (small : Baire_d (kp_pair_l (ZF.modelsKP ZN)) v r)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP ZN)) v v t)
    (big : Baire_d (kp_pair_l (ZF.modelsKP Z)) (e v) (e r)) (a : N.Domain) :
    Det_d (kp_pair_l (ZF.modelsKP ZN)) v r t a ↔
      Det_d (kp_pair_l (ZF.modelsKP Z)) (e v) (e r) (e t) (e a) := by
  let J := kp_pair_l (ZF.modelsKP ZN)
  obtain ⟨D,index⟩ := gs_number_exists_l J ZN small.1 finite
  obtainₛ V,ev := ⟪n ∈ v | Gm_even_d(v,n)⟫ using J
  have parity (i) (hi : N.mem i v) := (ev i).trans (and_iff_right hi)
  let ρ : Env N 6 := ⟨fun i => [v,r,t,D,V,a].get i,fun _ => a⟩
  let η := image_env_l e ρ
  have base : Gs_base_d (e v) (e r) (e t) (e D) (e V) := by
    apply (gs_base_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    apply (delta0_image_l e inner.inj inner.full (gs_base_delta_l ..) ρ).mp
    exact (gs_base_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr
      ((gs_base_iff_l ZN small).mpr ⟨finite,index.function,parity⟩)
  obtain ⟨finite',index',parity'⟩ := (gs_base_iff_l Z big).mp base
  rw [gs_det_iff_l ZN small finite index.function parity,
      gs_det_iff_l Z big finite' index' parity']
  exact (gs_det_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((delta0_image_l e inner.inj inner.full (gs_det_delta_l ..) ρ).trans
      (gs_det_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)))

variable (C : M.Models ZFC)
local_alias "K" => ZFC.models_zf_l C

include inner ZN in
theorem inner_ad (cnt : ∃ f : Nat → M.Domain, Function.Surjective f)
    (pc : Wd_proper_d (pairs C)) (reals : Baire_d (pairs C) w (e r))
    (ub : ∀ a, N.MemberSubset a r → UniversalBaire (M := M) w (e r) (e a)) :
    N.SatisfiesSentence Axioms.ad_axiom := by
  let J := kp_pair_l (ZF.modelsKP ZN)
  obtain ⟨v,hv⟩ := reflect_reals K ZN inner reals
  obtain rfl := reals.1.eq_l C.1
    (image_omega_kp_l e inner.inj inner.full ZN (ZF.modelsKP K) hv.1)
  obtain ⟨b,hb⟩ := basis_exists ZN hv
  have h := hb.map K ZN inner reals
  have eq := hb.reals.1.eq_l ZN.1 hv.1
  obtain rfl := eq
  apply (ad_axiom_sat_l (ZF.modelsKP ZN)).mpr
  apply (ad_iff_l J ZN.1 hb.reals hb.finite).mpr
  intro a sub
  apply (det_absolute K ZN inner hb.reals hb.finite reals a).mpr
  exact ub_determined C cnt pc h.reals h.finite ((image_subset_iff_l e inner.inj inner.full).mpr sub)
    (ub a sub)

theorem trace_ad (cnt : ∃ f : Nat → M.Domain, Function.Surjective f)
    (pc : Wd_proper_d (pairs C)) (reals : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ) (trace : Trace (M := M) R Γ)
    (s : Seed (M := M) Γ R T) :
    (relativeModel K T).SatisfiesSentence Axioms.ad_axiom := by
  obtain ⟨p,U,hp,tc,law⟩ := trace
  have t : Seed (M := M) Γ R U := ⟨p,fun x => (hp x).trans or_comm,tc⟩
  obtain rfl := t.unique K s
  let L := la_model_zf_l U K s.transitive
  have j := la_inner_l K s.transitive
  apply inner_ad L j C cnt pc (r := s.real K) reals
  intro a sub
  exact ((good a.val).mp ((law a.val).mpr
    ⟨(image_subset_iff_l _ j.inj j.full).mpr sub,a.property⟩)).2

end UltimateL.Intro.Wadge
