import UltimateL_WoodinWilsonLiftedCover
import UltimateL_WoodinProductDescent

/-! # Coverage in the actual two-step probe

Use forced coverage on the combined product, with the same actual
generic. The product descent isomorphism identifies checked ground
symbols and transports actual branch witnesses. Thus the lifted pair
covers the actual tail-then-probe extension; no preservation of the
source pair's smaller covering bound through the tail is assumed. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Consume product coverage in the same two-stage extension recovered
from the given actual product filter. All five tree parameters are
the checked values of the original ground objects. -/
theorem actual_wilson_product_cover
    {P R Q S B D p q : M.Domain} (prod : Prod_d Z P R Q S B D)
    (O : Cond_order_d M P R P) (U : Cond_order_d M Q S Q)
    (OP : Cond_order_d M B D B)
    (hp : M.mem p P) (top : ∀ x, M.mem x P → Entry_d M x p R)
    (hq : M.mem q Q) (topQ : ∀ x, M.mem x Q → Entry_d M x q S)
    {G : M.Domain → Prop} (gen : Generic_d M B D B G)
    {ω H Y F T S₀ : M.Domain} (letters : M.IsCartesianProduct I Y ω H)
    (cover : Cr_force_cover_d (M := M) B D ω Y F T S₀) :
    ∃ g₀ : M.Domain → Prop, ∃ h₀ : Generic_d M P R P g₀,
      let A := extension_l M Z P R P g₀
      let ZA := preserves_zf_l O Z h₀
      ∃ (j : FullMap M A) (K : A.Domain → Prop),
        (∀ x, Gval_d M P R P g₀ x (j.map x)) ∧
        ∃ hK : Generic_d A (j.map Q) (j.map S) (j.map Q) K,
          G = Prod_generic_d Z B j.map K ∧
          let E := extension_l A ZA (j.map Q) (j.map S) (j.map Q) K
          let OQ := image_cond_order_l (ZF.modelsKP Z) ZA.1 j.map j.inj j.full U
          let ZE := preserves_zf_l OQ ZA hK
          ∃ k : FullMap A E, (∀ x, Gval_d A (j.map Q) (j.map S) (j.map Q) K x (k.map x)) ∧
            ∀ x, Fn0_d (k.map (j.map ω)) (k.map (j.map ω)) x →
              Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (k.map (j.map ω)) (k.map (j.map ω))
                (k.map (j.map Y)) (k.map (j.map F)) (k.map (j.map T)) x ∨
              Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (k.map (j.map ω)) (k.map (j.map ω))
                (k.map (j.map Y)) (k.map (j.map F)) (k.map (j.map S₀)) x := by
  obtain ⟨g₀,h₀,j,K,gj,hK,eq,iso⟩ := actual_product_descent Z prod O U OP hp top hq topQ gen
  let A := extension_l M Z P R P g₀
  let ZA := preserves_zf_l O Z h₀
  let E := extension_l A ZA (j.map Q) (j.map S) (j.map Q) K
  let OQ := image_cond_order_l (ZF.modelsKP Z) ZA.1 j.map j.inj j.full U
  let ZE := preserves_zf_l OQ ZA hK
  let V := extension_l M Z B D B G
  let ZV := preserves_zf_l OP Z gen
  obtain ⟨t,ht⟩ := gen.inhabited
  obtain ⟨v,vc,vf,vi⟩ := check_map_l OP Z gen ht
  have vg y := (gval_check_map_l OP Z gen ht v vc y (v y)).mpr rfl
  obtain ⟨a,ha⟩ := hK.inhabited
  obtain ⟨l,lc,lf,li⟩ := check_map_l OQ ZA hK ha
  let k : FullMap A E := ⟨l,li,lf⟩
  have kg y := (gval_check_map_l OQ ZA hK ha l lc y (l y)).mpr rfl
  obtain ⟨f,mem,inj,onto,over⟩ := iso
  let m : FullMap V E := ⟨f,inj,fun y z => ⟨fun yz => by
    obtain ⟨x,rfl⟩ := onto z
    exact ⟨x,(mem x y).mpr yz,rfl⟩,fun ⟨x,hx,eq⟩ => eq ▸ (mem x y).mp hx⟩⟩
  have eqCheck y : m.map (v y) = k.map (j.map y) :=
    ((kg (j.map y)).unique_l OQ ZA hK ((over y (v y)).mp (vg y))).symm
  have total := cover.truth_l C OP gen v vg
  have alphabet := image_product_l (hEN := ZV.1) (hPN := KP.exists_pair (ZF.modelsKP ZV)) v vi vf letters
  refine ⟨g₀,h₀,j,K,gj,hK,eq,k,kg,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := onto x
  have ry : Fn0_d (v ω) (v ω) y :=
    (image_fn0_weak_iff_l (ZF.modelsKP ZV) ZE.1 m.map m.inj m.full).mpr
      (by simpa only [eqCheck] using hx)
  have push {t} (branch : Tp_projection_d (kp_pair_l (ZF.modelsKP ZV))
      (v ω) (v ω) (v Y) (v F) (v t) y) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (k.map (j.map ω)) (k.map (j.map ω))
        (k.map (j.map Y)) (k.map (j.map F)) (k.map (j.map t)) (f y) := by
    simpa only [eqCheck] using Tp_projection_d.image_l ZV ZE m.map m.inj m.full alphabet branch
  exact (total y ry).imp (push (t := T)) (push (t := S₀))

#print axioms actual_wilson_product_cover

end UltimateL.Intro.WeakCollapse
