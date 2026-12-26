import ColumnZhuRpNonzero

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N : Structure.{0}} (NC : N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l NC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 3700000

/-- The specified bad-generic factor and the original common
collapse have exactly the same symmetric R*, including the
zero-prefix names. All old checked parameters commute. -/
theorem zhu_fixed_full_symmetric_factor
    {ω η o n W P R Q T J U b C₁ S₁ A B a Γ : N.Domain}
    (hw : N.IsOmega ω) (empty : ∀x,¬N.mem x o)
    (hn : N.mem n ω) (succ : N.SuccessorOf n o)
    (heights : N.IsSetFunctionFromTo I η ω W)
    (O : Cond_order_d N Q T Q) (hb : N.mem b Q) (top : ∀ q,N.mem q Q→Entry_d N q b T)
    (product : Fp_product_d Z ω η P R) (joint : Prod_d Z Q T P R J U) (OJ : Cond_order_d N J U J)
    (first : Fp_prefix_d Z ω η n C₁ S₁) (small : Prod_d Z Q T C₁ S₁ A B) (OA : Cond_order_d N A B A)
    {G F₁ Gbad K₁ : N.Domain→Prop} (g : Generic_d N P R P G)
    (g₁ : Generic_d N A B A F₁) (bad : Generic_d N Q T Q Gbad)
    (ha : F₁ a) (map : Dmap_at_d C₁ S₁ C₁ A B A Γ a)
    (firstEq : (fun p=>N.mem p C₁∧G p)=Pull_generic_d N Γ F₁)
    (rows : ∀ c,F₁ c↔∃ p s,KPair_d N c p s∧Gbad p∧K₁ s)
    (inh : ∃ s,N.mem s C₁∧K₁ s) :
    let E := ext N Z Q T Q Gbad
    let EZ := preserves_zf_l O Z bad
    ∃ j : FullMap N E,(∀ a,Gval_d N Q T Q Gbad a (j.map a))∧
      ∃ K : E.Domain→Prop,Generic_d E (j.map P) (j.map R) (j.map P) K∧
      let X := ext N Z P R P G
      let Y := ext E EZ (j.map P) (j.map R) (j.map P) K
      ∃ f : X.Domain→Y.Domain,(∀ a b,X.mem a b↔Y.mem (f a) (f b))∧
        Function.Injective f∧Function.Surjective f∧
        (∀ a x,Gval_d N P R P G a x↔Gval_d E (j.map P) (j.map R) (j.map P) K (j.map a) (f x))∧
        ∀ x,Rp_value_d Z ω η P R G x↔Rp_value_d EZ (j.map ω) (j.map η) (j.map P) (j.map R) K (f x) := by
  dsimp only
  obtain ⟨j,jg,K,kg,f,fm,fi,fo,fg,real⟩ := zhu_fixed_symmetric_factor NC hw empty hn succ heights O hb top
    product joint OJ first small OA g g₁ bad ha map firstEq rows inh
  let E := ext N Z Q T Q Gbad
  let EZ := preserves_zf_l O Z bad
  have hw' := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP EZ) hw
  have e0 : ∀x,¬E.mem x (j.map o) := fun x hx=>by
    obtain ⟨a,ao,_⟩ := (j.full o x).mp hx
    exact empty a ao
  have nw' := (image_member_l j.map j.inj j.full).mpr hn
  let ρ : Env N 2 := ⟨fun i=>[n,o].get i,fun _=>o⟩
  have sc' : E.SuccessorOf (j.map n) (j.map o) :=
    (KP.succ0_sat_l EZ.1 (image_env_l j.map ρ) (.bound (0:Fin 2)) (.bound 1)).mp
      ((delta0_image_l j.map j.inj j.full (KP.succ0_delta_l ..) ρ).mp
        ((KP.succ0_sat_l Z.1 ρ (.bound (0:Fin 2)) (.bound 1)).mpr succ))
  have h' := image_function_l (hEN:=EZ.1) (hPN:=KP.exists_pair (ZF.modelsKP EZ)) j.map j.inj j.full heights
  have p' := product.ground_image_l Z EZ j.map j.inj j.full hw hw' heights
  exact ⟨j,jg,K,kg,f,fm,fi,fo,fg,fun x=>
    (zhu_Rp_nonzero_iff Z hw empty hn succ heights product g).trans ((real x).trans
      (zhu_Rp_nonzero_iff EZ hw' e0 nw' sc' h' p' kg).symm)⟩

#print axioms zhu_fixed_full_symmetric_factor
end UltimateL.RouteCol
