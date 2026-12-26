import ColumnZhuRpNonzeroTransfer

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N : Structure.{0}} (NC : N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l NC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 5200000

/-- Refactor the actual common full old generic through precisely the
bad-filter first extension. Every old check and every symmetric
nonempty-prefix real is preserved by this exact factor, with no
replacement of the initially chosen generic. -/
theorem zhu_fixed_symmetric_factor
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
        ∀ x,ZhuRpNonzero Z o ω η P R G x↔ZhuRpNonzero EZ (j.map o) (j.map ω) (j.map η) (j.map P) (j.map R) K (f x) := by
  dsimp only
  obtain ⟨F,gen,firstTarget,f₁,f₁m,f₁i,f₁o,f₁g,coh₁⟩ := zhu_fixed_first_coherent NC hw empty hn succ heights
    O hb top product joint OJ first small OA g g₁ ha map firstEq
  obtain ⟨j,checks,gb,K,kg,Feq⟩ := zhu_fixed_joint_factor Z joint O (product.order_l Z) OJ hb top small gen bad
    firstTarget rows inh
  subst F
  obtain ⟨gen',f₂,f₂m,f₂i,f₂o,f₂g,coh₂⟩ := joint.step_prefix_l Z hw heights O top product OJ
    bad gb j.map j.inj j.full checks kg
  let E := ext N Z Q T Q Gbad
  let EZ := preserves_zf_l O Z bad
  have fullGround a : Gval_d N Q T Q Gbad a (j.map a) := by
    obtain ⟨s,ss,_,_⟩ := zf_check_l N Z hb a
    exact ⟨b,s,gb,ss,checks a s ss⟩
  let f := f₂ ∘ f₁
  have same a b :(ext N Z P R P G).mem a b↔(ext E EZ (j.map P) (j.map R) (j.map P) K).mem (f a) (f b) :=
    (f₁m a b).trans (f₂m (f₁ a) (f₁ b))
  have coh n C S b (nw : N.mem n ω) (ne : n≠o) (stage : Fp_stage_d Z ω η n C S b) :=
    coh₁ n C S b nw ne stage
  refine ⟨j,fullGround,K,kg,f,same,f₂i.comp f₁i,f₂o.comp f₁o,fun a x=>(f₁g a x).trans (f₂g a (f₁ x)),?_⟩
  apply zhu_coherent_nonzero_transfer Z EZ j hw heights product g kg f
  intro m C S t mw me stage
  obtain ⟨D,V,short,OD,h,k,e₁,e₁m,e₁i,e₁o,e₁g,ec₁⟩ := coh m C S t mw me stage
  obtain ⟨e₂,e₂m,e₂i,e₂o,e₂g,ec₂⟩ := coh₂ m C S D V mw stage.stage short OD
  exact ⟨e₂∘e₁,fun a b=>(e₁m a b).trans (e₂m (e₁ a) (e₁ b)),e₂i.comp e₁i,e₂o.comp e₁o,
    fun a x=>(e₁g a x).trans (e₂g a (e₁ x)),fun x y=>(ec₁ x y).trans (ec₂ (e₁ x) (f₁ y))⟩

#print axioms zhu_fixed_symmetric_factor
end UltimateL.RouteCol
