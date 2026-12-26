import ColumnZhuSameLiteralRstar
import YesMetaZFC.Model.Forcing.Collapse.FirstBlockCoherence

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {N : Structure.{0}} (NZ : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP NZ)
set_option maxHeartbeats 3500000

include NZ in
/-- The original cone-local dense map is retained when pushing the
given source generic. Pull after push recovers this VERY generic. -/
theorem zhu_dmap_local_pull_push {P R z Q S w F a : N.Domain}
    (map : Dmap_at_d P R z Q S w F a)
    (O : Cond_order_d N P R z) (L : Cond_order_d N Q S w)
    {G : N.Domain→Prop} (generic : Generic_d N P R z G) :
    Pull_generic_d N F (Push_generic_d Q S F G)=G := by
  funext p
  apply propext
  constructor
  · rintro ⟨x,px,hx,q,y,gq,qy,yx⟩
    apply (generic.mem_iff_compatible_l NZ O (map.domain p x px).1).mpr
    intro r gr
    obtain ⟨s,gs,sr,sq⟩ := generic.directed r q gr gq
    obtain ⟨t,st⟩ := map.total s (generic.proper s gs).1 (generic.proper s gs).2
    obtain ⟨v,rv⟩ := map.total r (generic.proper r gr).1 (generic.proper r gr).2
    have ht := (map.domain s t st).2.2
    exact map.compat r p v x rv px ⟨t,⟨ht.1,ht.2,map.mono s r t v st rv sr⟩,
      L.trans t y x ht.1 (map.domain q y qy).2.2.1 hx (map.mono s q t y st qy sq) yx⟩
  · intro gp
    obtain ⟨x,px⟩ := map.total p (generic.proper p gp).1 (generic.proper p gp).2
    have hx := (map.domain p x px).2.2.1
    exact ⟨x,px,hx,p,x,gp,px,L.refl x hx⟩

/-- An actual positive cone-local dense map transports full generic
name values, fixing every literal checked old parameter. -/
theorem zhu_local_push_values {P R z Q S w F a : N.Domain}
    (map : Dmap_at_d P R z Q S w F a)
    (O : Cond_order_d N P R z) (L : Cond_order_d N Q S w)
    (ha : N.mem a Q) {G : N.Domain→Prop} (generic : Generic_d N P R z G) :
    let H := Push_generic_d Q S F G
    let X := extension_l N NZ P R z G
    let Y := extension_l N NZ Q S w H
    Generic_d N Q S w H ∧
    H a ∧ ∃ f : X.Domain→Y.Domain,
      (∀ x s t,Qval_d N P R z G s x→Nmap_d N F s t→Qval_d N Q S w H t (f x))∧
      (∀ x y,X.mem x y↔Y.mem (f x) (f y)) ∧ Function.Injective f∧Function.Surjective f∧
      ∀ x y,Gval_d N P R z G x y↔Gval_d N Q S w H x (f y) := by
  dsimp only
  let H := Push_generic_d Q S F G
  have hg := map.push_generic_l NZ L ha generic
  obtain ⟨p,pG⟩ := generic.inhabited
  obtain ⟨q,pq⟩ := map.total p (generic.proper p pG).1 (generic.proper p pG).2
  have haH : H a := ⟨ha,p,q,pG,pq,(map.range p q pq).2.2⟩
  have equality := zhu_dmap_local_pull_push NZ map O L generic
  have iso := map.toReg_map_d.dense_ground_values_l NZ O L map.functional hg haH map.dense
  rw [equality] at iso
  exact ⟨hg,haH,iso⟩

#print axioms zhu_dmap_local_pull_push
#print axioms zhu_local_push_values
end UltimateL.RouteCol
