import UBDerivedBirthCardinals
import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.WeakCollapse UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
set_option maxHeartbeats 1000000

include Z in
/-- The globally dense checked-product map needs no separate top-name
calculation. This is used for the literal fixed original tail factor. -/
theorem vp_birth_dense_push_global {P R z Q S w F:M.Domain}
    (h:Dmap_d P R z Q S w F)(L:Cond_order_d M Q S w)
    {G:M.Domain→Prop}(generic:Generic_d M P R z G):
    Generic_d M Q S w (Push_generic_d Q S F G):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro q ⟨hq,p,x,_,px,xq⟩
    exact ⟨hq,fun eq => (h.domain p x px).2.2 (L.zero x (h.domain p x px).2.1 (eq ▸ xq))⟩
  · obtain ⟨p,hp⟩ := generic.inhabited
    obtain ⟨x,px⟩ := h.total p (generic.proper p hp).1 (generic.proper p hp).2
    exact ⟨x,(h.domain p x px).2.1,p,x,hp,px,L.refl x (h.domain p x px).2.1⟩
  · rintro q r ⟨hq,p,x,hp,px,xq⟩ hr qr
    exact ⟨hr,p,x,hp,px,L.trans x q r (h.domain p x px).2.1 hq hr xq qr⟩
  · rintro q r ⟨hq,p,x,hp,px,xq⟩ ⟨hr,t,y,ht,ty,yr⟩
    obtain ⟨s,hs,sp,st⟩ := generic.directed p t hp ht
    obtain ⟨v,sv⟩ := h.total s (generic.proper s hs).1 (generic.proper s hs).2
    have hv := (h.domain s v sv).2.1
    exact ⟨v,⟨hv,s,v,hs,sv,L.refl v hv⟩,
      L.trans v x q hv (h.domain p x px).2.1 hq (h.mono s p v x sv px sp) xq,
      L.trans v y r hv (h.domain t y ty).2.1 hr (h.mono s t v y sv ty st) yr⟩
  · rintro q ⟨hq,p,x,hp,px,xq⟩ D dense
    let ρ : Env M 4 := ⟨fun i => [F,D,S,Q].get i,fun _ => D⟩
    let φ : UnarySchema 4 := { code := closedₛ .existsE (.existsE (.conj
      (entry_m (.bound 2) (.bound 1) (.bound 3)) (.conj (.mem .newest (.bound 6))
        (.conj (.mem .newest (.bound 4)) (entry_m (.bound 1) .newest (.bound 5)))))) }
    have sat r : φ.denote ρ r ↔ ∃ y t, Entry_d M r y F ∧ M.mem t Q ∧ M.mem t D ∧ Entry_d M y t S := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        entry_sat_l M Z.1,Formula.satisfies_mem_iff]; rfl
    obtain ⟨r,hr,y,t,ry,ht,td,yt⟩ := generic_pick_l Z generic ⟨4,φ,ρ,sat⟩ hp (by
      intro r rp
      obtain ⟨s,rs⟩ := h.total r rp.1 rp.2.1
      have hs := (h.domain r s rs).2
      have sq := L.trans s x q hs.1 (h.domain p x px).2.1 hq (h.mono r p s x rs px rp.2.2) xq
      obtain ⟨t,ts,td⟩ := dense s ⟨hs.1,hs.2,sq⟩
      obtain ⟨v,y,vr,vy,yt⟩ := h.lower_l L rs ts
      exact ⟨v,vr,y,t,vy,ts.1,td,yt.2.2⟩)
    exact ⟨t,⟨ht,r,y,hr,ry,yt⟩,td⟩

#print axioms vp_birth_dense_push_global
end UltimateL.HODSeat.RelativeDegree.Vopenka
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.WeakCollapse UltimateL.RouteCol
variable {W:Structure.{0}} (Z:W.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 1600000

include Z in
/-- Factor the actual existing product filter, preserving all its
condition pairs and ground values. Checked tail conditions are kept
literally, not replaced by unrelated generic filters. -/
theorem vp_birth_actual_product_factor {Q T P U C R b:W.Domain}
    (prod:Prod_d Z Q T P U C R) (O:Cond_order_d W Q T Q) (L:Cond_order_d W P U P)
    (OC:Cond_order_d W C R C) (hb:W.mem b Q) (top:∀q,W.mem q Q→Entry_d W q b T)
    {G:W.Domain→Prop} (gen:Generic_d W C R C G):
    ∃ g:W.Domain→Prop,∃ gg:Generic_d W Q T Q g,
      let S:=extension_l W Z Q T Q g
      let ZS:=preserves_zf_l O Z gg
      ∃ k:FullMap W S,(∀a t,Check_d W b a t→Qval_d W Q T Q g t (k.map a))∧g b∧
        ∃ V:S.Domain,∃ h:S.Domain→Prop,
          Cond_order_d S (k.map P) V (k.map P)∧Generic_d S (k.map P) V (k.map P) h∧
          (∀p q,S.mem p (k.map P)→S.mem q (k.map P)→
            (Entry_d S p q (k.map U)↔Entry_d S p q V))∧
          (∀v,G v↔W.mem v C∧∃ q p,KPair_d W v q p∧g q∧h (k.map p))∧
          Miso_over_d (extension_l W Z C R C G) (extension_l S ZS (k.map P) V (k.map P) h)
            (Gval_d W C R C G) (fun a=>Gval_d S (k.map P) V (k.map P) h (k.map a)):=by
  obtain ⟨A,name,na,_⟩:=zf_check_l W Z hb P
  obtain ⟨ν,relation,nν,_⟩:=zf_check_l W Z hb U
  have bne:b≠Q:=fun e=>KP.mem_irrefl_d K Q (e ▸ hb)
  have pre:=check_preord_force_l O Z hb name relation ⟨L.refl,L.trans⟩ (below_refl_l O hb bne)
  obtain ⟨B,D,E,_,step,OD⟩:=two_step_l O Z na nν hb pre
  obtain ⟨F,_,graph,map⟩:=prod.step_map_l Z O L hb top name relation step OD
  let J:=Push_generic_d D E F G
  have gj:Generic_d W D E D J:=vp_birth_dense_push_global Z map OD gen
  have same:Pull_generic_d W F J=G:=map.pull_push_l Z OC OD gen
  have is:=map.ground_l Z OC OD gj
  rw [same] at is
  let g:=First_generic_d W Q T J
  let S:=extension_l W Z Q T Q g
  obtain ⟨gg,gb,P0,U0,V,PV,UV,vr,OH,hg,k0,checks,kfull,ki,iso⟩:=two_step_factors_over_l O Z step OD nν pre gj
  let k:FullMap W S:=⟨k0,ki,kfull⟩
  have ep:P0=k.map P:=qval_unique_l PV (checks P A name)
  have eu:U0=k.map U:=qval_unique_l UV (checks U ν relation)
  subst P0
  subst U0
  let h:=Second_generic_d W Z Q T Q g J (k.map P) (k.map U)
  have hrec x:J x↔Compose_generic_d W Q T Q D g h x:=two_step_recover_l O Z step OD gj PV UV x
  have filter v:G v↔W.mem v C∧∃q p,KPair_d W v q p∧g q∧h (k.map p):=by
    rw [←same]
    constructor
    · rintro ⟨t,vt,tJ⟩
      obtain ⟨hv,q',p,s',out,ck,pair'⟩:=(graph v t).mp vt
      obtain ⟨_,q,s,x,pair,gq,sx,hx⟩:=(hrec t).mp tJ
      obtain ⟨rfl,rfl⟩:=kpair_injective_l W pair pair'
      have eq:=qval_unique_l (checks p s ck) sx
      exact ⟨hv,q,p,out,gq,(show h (k0 p) from eq.symm ▸ hx)⟩
    · rintro ⟨hv,q,p,pair,gq,hp⟩
      obtain ⟨t,vt⟩:=map.total v hv (fun e=>KP.mem_irrefl_d K C (e ▸ hv))
      obtain ⟨_,q',p',s,pair',ck,out⟩:=(graph v t).mp vt
      obtain ⟨rfl,rfl⟩:=kpair_injective_l W pair pair'
      exact ⟨t,vt,(hrec t).mpr ⟨(map.domain v t vt).2.1,q,s,k.map p,out,gq,checks p s ck,hp⟩⟩
  refine ⟨g,gg,k,checks,gb,V,h,OH,hg,?_,filter,?_⟩
  · intro p q hp hq
    exact ⟨fun h=>(vr p q).mpr ⟨hp,hq,h⟩,fun h=>((vr p q).mp h).2.2⟩
  · exact is.trans_l iso

#print axioms vp_birth_actual_product_factor
end UltimateL.HODSeat.RelativeDegree.Vopenka
