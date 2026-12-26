import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4500000
include Z in
/-- Global dense source map with no separately given target maximum. -/
theorem zhu_dense_push_global {P R Q S F : M.Domain}
    (d : Dmap_d P R P Q S Q F)
    (_O : Cond_order_d M P R P) (L : Cond_order_d M Q S Q)
    {G : M.Domain→Prop} (g : Generic_d M P R P G) :
    Generic_d M Q S Q (Push_generic_d Q S F G) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro q ⟨hq,p,x,_,px,xq⟩
    exact ⟨hq,fun eq=>(d.domain p x px).2.2 (L.zero x (d.domain p x px).2.1 (eq ▸ xq))⟩
  · obtain ⟨p,hp⟩ := g.inhabited
    obtain ⟨x,px⟩ := d.total p (g.proper p hp).1 (g.proper p hp).2
    exact ⟨x,(d.domain p x px).2.1,p,x,hp,px,L.refl x (d.domain p x px).2.1⟩
  · rintro q r ⟨hq,p,x,hp,px,xq⟩ hr qr
    exact ⟨hr,p,x,hp,px,L.trans x q r (d.domain p x px).2.1 hq hr xq qr⟩
  · rintro q r ⟨hq,p,x,hp,px,xq⟩ ⟨hr,t,y,ht,ty,yr⟩
    obtain ⟨s,hs,sp,st⟩ := g.directed p t hp ht
    obtain ⟨v,sv⟩ := d.total s (g.proper s hs).1 (g.proper s hs).2
    have hv := (d.domain s v sv).2.1
    exact ⟨v,⟨hv,s,v,hs,sv,L.refl v hv⟩,
      L.trans v x q hv (d.domain p x px).2.1 hq (d.mono s p v x sv px sp) xq,
      L.trans v y r hv (d.domain t y ty).2.1 hr (d.mono s t v y sv ty st) yr⟩
  · rintro q ⟨hq,p,x,hp,px,xq⟩ D dense
    let ρ : Env M 4 := ⟨fun i => [F,D,S,Q].get i,fun _ => D⟩
    let φ : UnarySchema 4 := { code := closedₛ .existsE (.existsE (.conj
      (entry_m (.bound 2) (.bound 1) (.bound 3)) (.conj (.mem .newest (.bound 6))
        (.conj (.mem .newest (.bound 4)) (entry_m (.bound 1) .newest (.bound 5)))))) }
    have sat r : φ.denote ρ r ↔ ∃ y t, Entry_d M r y F ∧ M.mem t Q ∧ M.mem t D ∧ Entry_d M y t S := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        entry_sat_l M Z.1,Formula.satisfies_mem_iff]; rfl
    obtain ⟨r,hr,y,t,ry,ht,td,yt⟩ := generic_pick_l Z g ⟨4,φ,ρ,sat⟩ hp (by
      intro r rp
      obtain ⟨s,rs⟩ := d.total r rp.1 rp.2.1
      have hs := (d.domain r s rs).2
      have sq := L.trans s x q hs.1 (d.domain p x px).2.1 hq (d.mono r p s x rs px rp.2.2) xq
      obtain ⟨t,ts,td⟩ := dense s ⟨hs.1,hs.2,sq⟩
      obtain ⟨v,y,vy,yt⟩ := d.dense t ts.1 ts.2.1
      have ys := L.trans y t s (d.domain v y vy).2.1 ts.1 hs.1 yt ts.2.2
      have cc : Cmp_d M Q S Q y s := ⟨y,⟨(d.domain v y vy).2.1,(d.domain v y vy).2.2,L.refl y (d.domain v y vy).2.1⟩,ys⟩
      obtain ⟨u,uv,ur⟩ := d.compat v r y s vy rs cc
      obtain ⟨z,uz⟩ := d.total u uv.1 uv.2.1
      have zt := L.trans z y t (d.domain u z uz).2.1 (d.domain v y vy).2.1 ts.1
        (d.mono u v z y uz vy uv.2.2) yt
      exact ⟨u,⟨uv.1,uv.2.1,ur⟩,z,t,uz,ts.1,td,zt⟩)
    exact ⟨t,⟨ht,r,y,hr,ry,yt⟩,td⟩

#print axioms zhu_dense_push_global
end UltimateL.RouteCol
