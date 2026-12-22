import UltimateL_WoodinSeedCutForcing
import YesMetaZFC.Model.Forcing.TwoStep.ProductExtension
import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension

/-! # Read the actual tail generic from the given whole product filter

The ordinary finite-graph collapse factors by a ground dense graph.
For its ground product we run the constant two-step comparison *from*
the given generic. The result is the exact projected bounded filter,
a genuine generic for the checked tail over its extension, and a
ground-preserving isomorphism with the given whole extension.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem actual_product_descent {P R Q S J V p q : M.Domain} (prod : Prod_d Z P R Q S J V)
    (O : Cond_order_d M P R P) (T : Cond_order_d M Q S Q) (OP : Cond_order_d M J V J)
    (hp : M.mem p P) (top : ∀ x, M.mem x P → Entry_d M x p R)
    (hq : M.mem q Q) (topQ : ∀ x, M.mem x Q → Entry_d M x q S)
    {G : M.Domain → Prop} (gen : Generic_d M J V J G) :
    ∃ H : M.Domain → Prop, ∃ h : Generic_d M P R P H,
    let E := extension_l M Z P R P H
    let ZE := preserves_zf_l O Z h
    ∃ (j : FullMap M E) (K : E.Domain → Prop),
      (∀ d, Gval_d M P R P H d (j.map d)) ∧
      Generic_d E (j.map Q) (j.map S) (j.map Q) K ∧ G = Prod_generic_d Z J j.map K ∧
      Miso_over_d (extension_l M Z J V J G) (extension_l E ZE (j.map Q) (j.map S) (j.map Q) K)
        (Gval_d M J V J G) (fun x => Gval_d E (j.map Q) (j.map S) (j.map Q) K (j.map x)) := by
  have nz {x A : M.Domain} (h : M.mem x A) : x ≠ A := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) A (eq ▸ h)
  obtain ⟨A,name,na,_⟩ := zf_check_l M Z hp Q
  obtain ⟨ν,relation,nν,_⟩ := zf_check_l M Z hp S
  have pre := check_preord_force_l O Z hp name relation ⟨T.refl,T.trans⟩ (below_refl_l O hp (nz hp))
  obtain ⟨W,C,D,_,step,OD⟩ := two_step_l O Z na nν hp pre
  obtain ⟨F,_,graph,map⟩ := prod.step_map_l Z O T hp top name relation step OD
  obtain ⟨v,cp⟩ := I.total p q
  obtain ⟨hv,topJ⟩ := prod.top_l Z hp hq top topQ cp
  obtain ⟨a,va⟩ := map.total v hv (nz hv)
  have reg := map.regular_l OD
  have cone : Dmap_at_d J V J C D C F a :=
    ⟨reg,map.functional,fun x y xy => ⟨(map.domain x y xy).2.1,(map.domain x y xy).2.2,
      map.mono x v y a xy va (topJ x (map.domain x y xy).1.1)⟩,
      fun x xa => map.dense x xa.1 xa.2.1⟩
  let U := Push_generic_d C D F G
  have pushed := cone.push_generic_l Z OD (map.domain v a va).2.1 gen
  let H := First_generic_d M P R U
  obtain ⟨h,atp,B,T',J',vb,vt,clean,_,g,j,checks,full,inj,_⟩ := two_step_factors_over_l O Z step OD nν pre pushed
  have eb : j Q = B := qval_unique_l (checks Q A name) vb
  have et : j S = T' := qval_unique_l (checks S ν relation) vt
  subst B T'
  let K := Second_generic_d M Z P R P H U (j Q) (j S)
  have rel x y (hx : (extension_l M Z P R P H).mem x (j Q)) (hy : (extension_l M Z P R P H).mem y (j Q)) :
      Entry_d (extension_l M Z P R P H) x y (j S) ↔ Entry_d (extension_l M Z P R P H) x y J' :=
    ⟨fun xy => (clean x y).mpr ⟨hx,hy,xy⟩,fun xy => ((clean x y).mp xy).2.2⟩
  have gK := (generic_order_l rel K).mpr g
  have OQ := image_cond_order_l (ZF.modelsKP Z) (preserves_zf_l O Z h).1 j inj full T
  have recover x := two_step_recover_l O Z step OD pushed vb vt x
  have eqProd : G = Prod_generic_d Z J j K := by
    apply (map.pull_push_l Z OP OD gen).symm.trans
    funext x
    apply propext
    constructor
    · rintro ⟨t,xt,ht⟩
      obtain ⟨hx,u,r,s,xc,ck,tc⟩ := (graph x t).mp xt
      obtain ⟨_,u',s',w,tc',hu,wv,kw⟩ := (recover t).mp ht
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tc' tc
      exact ⟨hx,u',r,xc,hu,(qval_unique_l (checks r s' ck) wv).symm ▸ kw⟩
    · rintro ⟨hx,u,r,xc,hu,kr⟩
      obtain ⟨t,xt⟩ := map.total x hx (nz hx)
      obtain ⟨_,u',r',s,xc',ck,tc⟩ := (graph x t).mp xt
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M xc' xc
      exact ⟨t,xt,(recover t).mpr ⟨(map.domain x t xt).2.1,u',s,j r',tc,hu,checks r' s ck,kr⟩⟩
  obtain ⟨_,iso⟩ := prod.extension_l Z O T OP top h atp j checks (fun _ _ _ _ => Iff.rfl) OQ gK
  refine ⟨H,h,⟨j,inj,full⟩,K,fun d => ?_,gK,eqProd,?_⟩
  · exact (gval_check_map_l O Z h atp j checks d (j d)).mpr rfl
  · let target (V₀ : M.Domain → Prop) :=
      Miso_over_d (extension_l M Z J V J V₀) (extension_l (extension_l M Z P R P H)
        (preserves_zf_l O Z h) (j Q) (j S) (j Q) K) (Gval_d M J V J V₀)
        (fun x => Gval_d (extension_l M Z P R P H) (j Q) (j S) (j Q) K (j x))
    exact (congrArg target eqProd).mpr iso

/-- Apply to a ground comparison from the product into the actual whole
forcing, for example the join-of-finite-graphs map. The first filter is
identified pointwise by the first coordinates of accepted pairs.
The second filter is genuinely generic over precisely this first extension. -/
theorem actual_factor_descent {P R Q S J V B D F p q : M.Domain}
    (prod : Prod_d Z P R Q S J V)
    (O : Cond_order_d M P R P) (T : Cond_order_d M Q S Q) (OP : Cond_order_d M J V J)
    (big : Cond_order_d M B D B) (map : Dmap_d J V J B D B F)
    (hp : M.mem p P) (top : ∀ x, M.mem x P → Entry_d M x p R)
    (hq : M.mem q Q) (topQ : ∀ x, M.mem x Q → Entry_d M x q S)
    {G : M.Domain → Prop} (gen : Generic_d M B D B G) :
    ∃ H : M.Domain → Prop, ∃ h : Generic_d M P R P H,
    let E := extension_l M Z P R P H
    let ZE := preserves_zf_l O Z h
    ∃ (j : FullMap M E) (K : E.Domain → Prop),
      (∀ d, Gval_d M P R P H d (j.map d)) ∧
      Generic_d E (j.map Q) (j.map S) (j.map Q) K ∧
      (∀ x, H x ↔ ∃ d t y, KPair_d M d x t ∧ Entry_d M d y F ∧ G y) ∧
      Pull_generic_d M F G = Prod_generic_d Z J j.map K ∧
      Miso_over_d (extension_l M Z B D B G) (extension_l E ZE (j.map Q) (j.map S) (j.map Q) K)
        (Gval_d M B D B G) (fun x => Gval_d E (j.map Q) (j.map S) (j.map Q) K (j.map x)) := by
  obtain ⟨t,gt⟩ := gen.inhabited
  have reg := map.regular_l big
  have pull := reg_generic_l OP big Z reg gen
    (reg.dense_hit_l Z big gen gt (fun x hx => map.dense x hx.1 hx.2.1))
  obtain ⟨H,h,j,K,cj,gK,eq,iso⟩ := actual_product_descent Z prod O T OP hp top hq topQ pull
  have first x : H x ↔ ∃ d r y, KPair_d M d x r ∧ Entry_d M d y F ∧ G y := by
    constructor
    · intro hx
      obtain ⟨u,ku⟩ := gK.inhabited
      obtain ⟨r,hr,rfl⟩ := (j.full Q u).mp (gK.proper u ku).1
      obtain ⟨d,dr⟩ := I.total x r
      have hd := (prod.pair d).mpr ⟨x,(h.proper x hx).1,r,hr,dr⟩
      have dp : Prod_generic_d Z J j.map K d := ⟨hd,x,r,dr,hx,ku⟩
      obtain ⟨y,dy,gy⟩ := (congrFun eq d).mpr dp
      exact ⟨d,r,y,dr,dy,gy⟩
    · rintro ⟨d,r,y,dr,dy,gy⟩
      obtain ⟨_,x',r',dr',hx',_⟩ := (congrFun eq d).mp (show Pull_generic_d M F G d from ⟨y,dy,gy⟩)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M dr dr'
      exact hx'
  exact ⟨H,h,j,K,cj,gK,first,eq,(map.ground_l Z OP big gen).symm_l.trans_l iso⟩

#print axioms actual_factor_descent
#print axioms actual_product_descent
end UltimateL.Intro.WeakCollapse
