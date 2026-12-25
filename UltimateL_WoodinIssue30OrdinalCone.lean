import UltimateL_WoodinIssue30AbsorbOrdinary
/-!
# Normalize an arbitrary given small forcing over the original ground

This step needs no top condition in the given forcing. Restrict to
one cone through the prescribed actual filter, and give the cone an
ordinal carrier. The isomorphism fixes the values of *all* checks.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric
variable {X T b μ A S U v : M.Domain} {g : M.Domain → Prop}
local_alias "L" => extension_l M Z X T X g

structure Presentation (M : Structure.{0}) (X T b A S U v : M.Domain) : Prop where
  order : Cond_order_d M A S A
  unit : M.mem v A
  top : ∀ a, M.mem a A → Entry_d M a v S
  relation : ∀ r, M.mem r S → ∃ a c, M.mem a A ∧ M.mem c A ∧ KPair_d M r a c
  translation : ∀ p u, Entry_d M p u U → M.mem p A ∧ M.mem u X ∧ Entry_d M u b T
  total : ∀ p, M.mem p A → ∃ u, Entry_d M p u U
  onto : ∀ u, M.mem u X → Entry_d M u b T → ∃ p, Entry_d M p u U
  unique : ∀ p u t, Entry_d M p u U → Entry_d M p t U → u = t
  preserves : ∀ p q u v, Entry_d M p u U → Entry_d M q v U →
    (Entry_d M p q S ↔ Entry_d M u v T)
  hit : Entry_d M v b U

variable (O : Cond_order_d M X T X)
include C O in
set_option maxHeartbeats 1800000 in
theorem presentation (size : M.CardinalLessOrEqual I X μ) (hb : M.mem b X) :
    ∃ A S U v, M.MemberSubset A μ ∧ Presentation M X T b A S U v := by
  obtain ⟨i,fn,inj⟩ := size
  obtainₛ A,carrier := ⟪p ∈ μ | ∃ u ∈ X, entry_sat_l(u,b,T) ∧ entry_sat_l(u,p,i)⟫
  obtainₛ Y,either := ⟪A ∪ X⟫
  letₛ F := ⟪p, u ∈ Y | p ∈ A ∧ u ∈ X ∧ entry_sat_l(u,b,T) ∧ entry_sat_l(u,p,i)⟫ using I with _fr, fr
  have map p u : Entry_d M p u F ↔ M.mem p A ∧ M.mem u X ∧ Entry_d M u b T ∧ Entry_d M u p i :=
    (fr p u).trans ⟨fun h => h.2.2,fun h => ⟨(either p).mpr (.inl h.1),
      (either u).mpr (.inr h.2.1),h⟩⟩
  letₛ S := ⟪p, q ∈ A | ∃ u ∈ X, ∃ y ∈ X, entry_sat_l(p,u,F) ∧
      entry_sat_l(q,y,F) ∧ entry_sat_l(u,y,T)⟫ using I with rel, order
  have total p (hp : M.mem p A) : ∃ u, Entry_d M p u F := by
    obtain ⟨_,u,hu,ub,up⟩ := (carrier p).mp hp
    exact ⟨u,(map p u).mpr ⟨hp,hu,ub,up⟩⟩
  have onto u (hu : M.mem u X) (ub : Entry_d M u b T) : ∃ p, Entry_d M p u F := by
    obtain ⟨p,hp,up⟩ := fn.2.2 _ hu
    exact ⟨p,(map p u).mpr ⟨(carrier p).mpr ⟨hp,u,hu,ub,up⟩,hu,ub,up⟩⟩
  have functional p u y (a : Entry_d M p u F) (c : Entry_d M p y F) : u = y :=
    inj _ _ _ ((map _ _).mp a).2.2.2 ((map _ _).mp c).2.2.2
  have pre p q u y (pu : Entry_d M p u F) (qy : Entry_d M q y F) :
      Entry_d M p q S ↔ Entry_d M u y T := by
    apply (order _ _).trans
    constructor
    · rintro ⟨_,_,u',_,y',_,pu',qy',h⟩
      rwa [functional p u u' pu pu',functional q y y' qy qy']
    · intro h
      obtain ⟨hp,hu,_⟩ := (map p u).mp pu
      obtain ⟨hq,hy,_⟩ := (map q y).mp qy
      exact ⟨hp,hq,u,hu,y,hy,pu,qy,h⟩
  obtain ⟨v,vb⟩ := onto b hb (O.refl _ hb)
  refine ⟨A,S,F,v,fun p hp => ((carrier p).mp hp).1,⟨?_,?_,?_⟩,
    ((map v b).mp vb).1,?_,?_,?_,total,onto,functional,pre,vb⟩
  · intro p hp
    obtain ⟨u,pu⟩ := total p hp
    exact (pre p p u u pu pu).mpr (O.refl _ ((map _ _).mp pu).2.1)
  · intro p q r hp hq hr pq qr
    obtain ⟨u,pu⟩ := total p hp
    obtain ⟨y,qy⟩ := total q hq
    obtain ⟨z,rz⟩ := total r hr
    exact (pre p r u z pu rz).mpr (O.trans _ _ _ ((map _ _).mp pu).2.1
      ((map _ _).mp qy).2.1 ((map _ _).mp rz).2.1 ((pre _ _ _ _ pu qy).mp pq)
        ((pre _ _ _ _ qy rz).mp qr))
  · exact fun p _ h => (KP.mem_irrefl_d k A ((order p A).mp h).2.1).elim
  · intro p hp
    obtain ⟨u,pu⟩ := total p hp
    exact (pre p v _ _ pu vb).mpr ((map _ _).mp pu).2.2.1
  · intro r hr
    obtain ⟨a,c,pair⟩ := rel.1 r hr
    obtain ⟨ha,hc,_⟩ := (order a c).mp ⟨r,pair,hr⟩
    exact ⟨a,c,ha,hc,pair⟩
  · intro p u h
    obtain ⟨hp,hu,ub,_⟩ := (map _ _).mp h
    exact ⟨hp,hu,ub⟩

variable (r : Presentation M X T b A S U v)

include C O in
theorem Presentation.regular (r : Presentation M X T b A S U v) :
    Reg_map_d M A S A X T X U := by
  have ne {p P : M.Domain} (hp : M.mem p P) : p ≠ P :=
    fun e => KP.mem_irrefl_d k P (e ▸ hp)
  refine ⟨fun p hp _ => r.total p hp,?_,fun p q x y px qy =>
    (r.preserves p q x y px qy).mp,?_,?_⟩
  · intro p x px
    obtain ⟨hp,hx,_⟩ := r.translation p x px
    exact ⟨hp,ne hp,hx,ne hx⟩
  · rintro p q x y px qy ⟨a,⟨ha,_,ax⟩,ay⟩
    obtain ⟨_,hx,xb⟩ := r.translation p x px
    obtain ⟨u,ua⟩ := r.onto a ha (O.trans _ _ _ ha hx (r.translation _ _ r.hit).2.1 ax xb)
    have hu := (r.translation _ _ ua).1
    exact ⟨u,⟨hu,ne hu,(r.preserves _ _ _ _ ua px).mpr ax⟩,(r.preserves _ _ _ _ ua qy).mpr ay⟩
  · intro x hx _ p y py xy
    obtain ⟨_,hy,yb⟩ := r.translation p y py
    obtain ⟨u,ux⟩ := r.onto x hx (O.trans _ _ _ hx hy (r.translation _ _ r.hit).2.1 xy yb)
    have hu := (r.translation _ _ ux).1
    refine ⟨u,hu,ne hu,?_⟩
    intro q z qz qu
    have hz := (r.translation _ _ qz).2.1
    exact ⟨z,⟨hz,ne hz,(r.preserves _ _ _ _ qz ux).mp qu⟩,O.refl _ hz⟩

include C O in
theorem normalized (gen : Generic_d M X T X g) (size : M.CardinalLessOrEqual I X μ) :
    ∃ A S v h, M.MemberSubset A μ ∧
      (∀ r, M.mem r S → ∃ a c, M.mem a A ∧ M.mem c A ∧ KPair_d M r a c) ∧
      Cond_order_d M A S A ∧ Generic_d M A S A h ∧ h v ∧ (∀ a, M.mem a A → Entry_d M a v S) ∧
      Miso_over_d (extension_l M Z A S A h) L (Gval_d M A S A h) (Gval_d M X T X g) := by
  obtain ⟨b,gb⟩ := gen.inhabited
  obtain ⟨A,S,U,v,sub,z⟩ := presentation C O size (gen.proper _ gb).1
  have reg := z.regular C O
  have hit : Pull_generic_d M U g v := ⟨b,z.hit,gb⟩
  refine ⟨A,S,v,_,sub,z.relation,z.order,
    reg_generic_l z.order O Z reg gen ⟨v,hit⟩,hit,z.top,?_⟩
  apply reg.dense_ground_l Z z.order O z.unique gen gb
  intro a h
  obtain ⟨p,pa⟩ := z.onto a h.1 h.2.2
  exact ⟨p,a,pa,O.refl a h.1⟩

#print axioms presentation
#print axioms normalized
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
