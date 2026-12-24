import YesMetaZFC.Model.Forcing.Boolean.NameQuotient
import YesMetaZFC.Model.Forcing.Boolean.QuotientBasisMap
import YesMetaZFC.Model.Forcing.Boolean.DenseGround

/-! # Small, pointed, actual quotient for an arbitrary Boolean ground forcing

A regular-open cone in a Boolean algebra is its ordinary positive interval
(separativity). Thus the accepted original condition provides a literal top
for the bounded dense quotient in the first extension. Its generic consists
of precisely the old large-generic conditions in that interval, even for a
large forcing that is *not* itself a Levy collapse. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal BooleanZF
variable {N : Structure.{0}} (W : N.Models ZF)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K

theorem principal_below {B R z p C q : N.Domain} (ba : Boolean_d I B R z)
    (h : Rpr_d B R z p C) (qc : N.mem q C) : Entry_d N q p R := by
  have ord := cond_order_l N W.1 (KP.exists_pair K) ba
  have pb := (h.1.1 p h.2.1).1
  have qb := (h.1.1 q qc).1
  obtain ⟨n,neg⟩ := ba.imp p z pb ba.bot_mem
  obtain ⟨t,meet⟩ := ba.meet q n qb neg.1
  apply (ba.neg_test_l I qb pb neg meet).mpr
  apply Classical.byContradiction
  intro nz
  have bounds := meet_bounds_d I ba.order meet
  obtain ⟨r,rt,rp⟩ := (h.dense_l W ord qc) t ⟨meet.1,nz,bounds.1⟩
  exact rt.2.1 (ba.disjoint_l I pb rt.1 neg rp (ba.order.trans r t n rt.1 meet.1 neg.1 rt.2.2 bounds.2))

include W in
theorem principal_hit {B R z q X : N.Domain} (ord : Cond_order_d N B R z)
    (h : Rpr_d B R z q X) {G : N.Domain → Prop} (gen : Generic_d N B R z G) :
    (∃ r, G r ∧ N.mem r X) ↔ G q := by
  constructor
  · rintro ⟨r,gr,rx⟩
    obtainₛ D,read := ⟪s ∈ B | Below_d(B,R,z,s,q)⟫
    obtain ⟨s,gs,sd⟩ := gen.meets r gr D (fun t ht =>
      ((h.dense_l W ord rx) t ht).imp fun s hs => ⟨hs.1,(read s).mpr ⟨hs.1.1,hs.1.1,hs.1.2.1,hs.2⟩⟩)
    exact gen.upward s q gs (h.1.1 q h.2.1).1 ((read s).mp sd).2.2.2
  · intro gq
    exact ⟨q,gq,h.2.1⟩

/-- The source filter after the quotient is the same one specified by the
input name. Its small quotient has size at most the original Boolean
carrier's size, a condition accepted by the quotient generic is a literal
top, and the generic's members are identified as a subset of the original G. -/
theorem small_factor_basis {B R z b p Q T v D τ A S e C L V d F κ : N.Domain} {G : N.Domain → Prop}
    (ba : Boolean_d I B R z) (gen : Generic_d N B R z G) (hp : G p)
    (h : Nh_d W B R z b p Q T v D τ A S e C L V d F)
    (size : N.CardinalLessOrEqual I B κ) :
    ∃ H : N.Domain → Prop, ∃ small : Generic_d N Q T v H,
      (∀ q, H q ↔ ∃ a, Check_d N b q a ∧ ∃ r, G r ∧ Mem_force_d N B R z r a τ) ∧
      let E := extension_l N W Q T v H
      let Z := preserves_zf_l h.small W small
      ∃ (c : N.Domain) (j : N.Domain → E.Domain), H c ∧ Function.Injective j ∧
        (∀ a y, E.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x=y) ∧
        (∀ a t, Check_d N c a t → Qval_d N Q T v H t (j a)) ∧
        ∃ (Y J : E.Domain) (U : E.Domain → Prop), Cond_order_d E Y J Y ∧
          E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Y (j κ) ∧
          Generic_d E Y J Y U ∧ (∀ y, U y ↔ ∃ q, N.mem q C ∧ G q ∧ j q=y) ∧
          U (j p) ∧ (∀ y, E.mem y Y → Entry_d E y (j p) J) ∧
          Miso_over_d (extension_l N W B R z G) (extension_l E Z Y J Y U)
            (Gval_d N B R z G) (fun x => Gval_d E Y J Y U (j x)) := by
  obtain ⟨H,small,original,A',J',_,_,_,_,_,_,P,_,_,c,hc,j,ji,full,checks,D',quotient,_,_,_,Γ,basis,graph,trace,
    ξ,ν,_,_,_,b',WW,C',S',J₀,_,_,_,edges,OJ,genericJ,_,_,f,_,_,_,_,iso⟩ := h.quotient_l W gen hp
  let E := extension_l N W Q T v H
  let Z := preserves_zf_l h.small W small
  have pre : Preord_d N C R := ⟨fun q hq => h.big.refl q (h.cone.1 q hq).1,fun q r s hq hr hs =>
    h.big.trans q r s (h.cone.1 q hq).1 (h.cone.1 r hr).1 (h.cone.1 s hs).1⟩
  obtain ⟨Y,J,Φ,k,OB,fn⟩ := quotient_basis_l W Z j ji full pre basis D'
  have old X (hX : E.mem X D') : ∃ Y, N.mem Y L ∧ j Y=X := by
    obtain ⟨y,yl,_,eq,_⟩ := (quotient X).mp hX
    exact ⟨y,yl,eq⟩
  have map := k.map_l W Z ji full h.big h.cone h.localFamily h.localOrder basis graph old edges fn trace
  have bound := k.size_l W Z ji full (fun q hq => (h.cone.1 q hq).1) size
  obtain ⟨a,ga⟩ := genericJ.inhabited
  have reg := map.regular_l OJ
  have inhab := reg.dense_hit_l Z OJ genericJ ga (fun q hq => map.dense q hq.1 hq.2.1)
  have Ugen := reg_generic_l OB OJ Z reg genericJ inhab
  have iso' := (map.ground_l Z OB OJ genericJ).comp_l j
  have ent := image_entry_iff_l j ji full (KP.exists_pair K) Z.1
  let U := Pull_generic_d E Φ (Qgeneric_d j (fun X => N.mem X L ∧ ∃ q, G q ∧ N.mem q X))
  have read (y : E.Domain) : U y ↔ ∃ q, N.mem q C ∧ G q ∧ j q=y := by
    constructor
    · rintro ⟨t,yt,X,⟨_,hit⟩,rfl⟩
      obtain ⟨q,qc,rfl,_⟩ := (k.carrier y).mp ((k.graph _ _).mp yt).1
      have qX := (ent _ _ _).mpr ((k.graph _ _).mp yt).2
      exact ⟨q,qc,(principal_hit W h.big (graph _ _ qX) gen).mp hit,rfl⟩
    · rintro ⟨q,qc,gq,rfl⟩
      obtain ⟨X,XL,qX⟩ := basis.2.2 q qc
      have accepted := (principal_hit W h.big (graph _ _ qX) gen).mpr gq
      have tagged : Qgeneric_d j (fun X => N.mem X L ∧ ∃ t, G t ∧ N.mem t X) (j X) := ⟨X,⟨XL,accepted⟩,rfl⟩
      have qY := (k.old_l ji q).mpr ⟨qc,X,qX,(genericJ.proper _ tagged).1⟩
      exact ⟨j X,(k.graph _ _).mpr ⟨qY,(ent _ _ _).mp qX⟩,tagged⟩
  have top := (read (j p)).mpr ⟨p,h.point,hp,rfl⟩
  refine ⟨H,small,original,c,j,hc,ji,full,checks,Y,J,U,OB,bound,Ugen,read,top,?_,iso.trans_l iso'.symm_l⟩
  intro y yY
  obtain ⟨q,qc,rfl,_⟩ := (k.carrier y).mp yY
  exact (k.order _ _).mpr ⟨yY,(Ugen.proper _ top).1,(ent _ _ _).mp (principal_below W ba ⟨h.cone,h.point,h.minimal⟩ qc)⟩

#print axioms small_factor_basis
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
