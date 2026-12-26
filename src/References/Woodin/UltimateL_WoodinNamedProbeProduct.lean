import UltimateL_WoodinRealizedProbeBudget
import UltimateL_PrelimAligned

/-! # Pull back the *specified* tail/probe product along a realized prefix

A fixed finite tuple of actual prefix names includes the two posets, their
literal product presentation, and two size injections.  A single map on
the prefix extension recovers all eight values and hence the product with
the same factors and budget.  No new product is selected by cardinality.
The subsequent residual generic is not constructed by this lemma. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim

universe u v
variable {B : Structure.{u}} {D : Structure.{v}}

private theorem exact_product_pull (ZB : B.Models ZF) (ZD : D.Models ZF) (i : FullMap B D)
    {P R Q S J V : B.Domain} (prod : Prod_d ZD (i.map P) (i.map R) (i.map Q)
      (i.map S) (i.map J) (i.map V)) : Prod_d ZB P R Q S J V := by
  let K := ZF.modelsKP ZB
  have ent := image_entry_iff_l i.map i.inj i.full (KP.exists_pair K) ZD.1
  constructor
  · intro c
    constructor
    · intro hc
      obtain ⟨a,ha,b,hb,pair⟩ := (prod.pair (i.map c)).mp (i.mem.mpr hc)
      obtain ⟨x,hx,rfl⟩ := (i.full P a).mp ha
      obtain ⟨y,hy,rfl⟩ := (i.full Q b).mp hb
      exact ⟨x,hx,y,hy,(image_kpair_iff_l K ZD.1 i.map i.inj i.full).mpr pair⟩
    · rintro ⟨x,hx,y,hy,xy⟩
      exact i.mem.mp ((prod.pair (i.map c)).mpr ⟨i.map x,i.mem.mpr hx,i.map y,i.mem.mpr hy,
        image_kpair_l i.map i.full xy⟩)
  · intro c d
    constructor
    · intro cd
      obtain ⟨hc,hd,a,b,x,y,cp,dp,ax,by'⟩ :=
        (prod.order (i.map c) (i.map d)).mp ((ent _ _ _).mp cd)
      obtain ⟨a',b',cp',rfl,rfl⟩ := image_kpair_pull_l K ZD.1 i.map i.inj i.full cp
      obtain ⟨x',y',dp',rfl,rfl⟩ := image_kpair_pull_l K ZD.1 i.map i.inj i.full dp
      exact ⟨i.mem.mp hc,i.mem.mp hd,a',b',x',y',cp',dp',(ent _ _ _).mpr ax,(ent _ _ _).mpr by'⟩
    · rintro ⟨hc,hd,a,b,x,y,cp,dp,ax,by'⟩
      exact (ent _ _ _).mpr ((prod.order (i.map c) (i.map d)).mpr
        ⟨i.mem.mpr hc,i.mem.mpr hd,i.map a,i.map b,i.map x,i.map y,
          image_kpair_l i.map i.full cp,image_kpair_l i.map i.full dp,
          (ent _ _ _).mp ax,(ent _ _ _).mp by'⟩)

/-- Instantiate the name-hitting conclusion of the realized common prefix
map simultaneously on the exact tail, next probe, product, orders and size
injections.  The cardinal bounds are reflected from their *actual named*
injections; they are not an extra assumption about the native model. -/
theorem exact_named_tail_probe_product {M : Structure.{u}} (ZM : M.Models ZF)
    {P R z T : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M P R z) (g : Generic_d M P R z G)
    {A : Structure.{v}} (CA : A.Models ZFC) (i : FullMap A (extension_l M ZM P R z G))
    (hit : ∀ τ, M.mem τ T → ∀ x, Qval_d M P R z G τ x → ∃ y, i.map y = x)
    (τ : Fin 8 → M.Domain) (v : Fin 8 → (extension_l M ZM P R z G).Domain)
    (names : ∀ n, M.mem (τ n) T ∧ Qval_d M P R z G (τ n) (v n))
    {b : A.Domain}
    (first : Cond_order_d _ (v 0) (v 1) (v 0)) (second : Cond_order_d _ (v 2) (v 3) (v 2))
    (prod : Prod_d (preserves_zf_l O ZM g) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
    (both : Cond_order_d _ (v 4) (v 5) (v 4))
    (sizeP : (extension_l M ZM P R z G).IsSetInjectionFromTo
      (kp_pair_l (ZF.modelsKP (preserves_zf_l O ZM g))) (v 6) (v 0) (i.map b))
    (sizeQ : (extension_l M ZM P R z G).IsSetInjectionFromTo
      (kp_pair_l (ZF.modelsKP (preserves_zf_l O ZM g))) (v 7) (v 2) (i.map b)) :
    ∃ u : Fin 8 → A.Domain, (∀ n, i.map (u n) = v n) ∧
      Prod_d (ZFC.models_zf_l CA) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) ∧
      Cond_order_d _ (u 0) (u 1) (u 0) ∧ Cond_order_d _ (u 2) (u 3) (u 2) ∧
      Cond_order_d _ (u 4) (u 5) (u 4) ∧
      A.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) (u 6) (u 0) b ∧
      A.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) (u 7) (u 2) b := by
  let ZA := ZFC.models_zf_l CA
  let ZE := preserves_zf_l O ZM g
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun n => hit (τ n) (names n).1 (v n) (names n).2)
  refine ⟨u,hu,exact_product_pull ZA ZE i ?_,?_,?_,?_,?_,?_⟩
  · simpa only [hu] using prod
  · apply image_cond_order_reflect_l (ZF.modelsKP ZA) ZE.1 i.map i.inj i.full
    simpa only [hu] using first
  · apply image_cond_order_reflect_l (ZF.modelsKP ZA) ZE.1 i.map i.inj i.full
    simpa only [hu] using second
  · apply image_cond_order_reflect_l (ZF.modelsKP ZA) ZE.1 i.map i.inj i.full
    simpa only [hu] using both
  · apply (image_injection_iff CA ZE i.map i.inj i.full).mpr
    simpa only [hu] using sizeP
  · apply (image_injection_iff CA ZE i.map i.inj i.full).mpr
    simpa only [hu] using sizeQ

#print axioms exact_named_tail_probe_product
end UltimateL.Intro.WeakCollapse
