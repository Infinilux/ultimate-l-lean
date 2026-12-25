import UltimateL_WoodinIssue30RealizedTail
/-! # The product and ordinary graph join retain their true old realizations. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
open OrdinaryTailProof UltimateL.Sealing.Levy
variable {O : Structure.{v}} {i : FullMap M O} {J₀' : O.Models ZF}
  {Q S F : M.Domain} {g₀ g₁ : M.Domain → Prop}

variable {α β κ Ka Pa Ua Kb Pb Ub : M.Domain}
variable (base : Levy Z w α Ka Pa Ua) (high : Levy Z w β Kb Pb Ub)
    (gen : Generic_d M Pa Ua Pa g₀)
local_alias "L₀" => extension_l M Z Pa Ua Pa g₀
local_alias "z₀" => preserves_zf_l (Levy.poset Z base) Z gen
variable (j : FullMap M L₀)


theorem paired_filter (zo : O.Models ZF) (front : Realized i g₀)
    (back : Realized i g₁) (J : M.Domain) :
    Realized i (Prod_generic_d Z J j.map (Em_generic_d j.map g₁)) := by
  have eq : (fun p => M.mem p J ∧ ∃ a b, KPair_d M p a b ∧ g₀ a ∧ g₁ b) =
       Prod_generic_d Z J j.map (Em_generic_d j.map g₁) := by
    funext p
    apply propext
    constructor
    · rintro ⟨hp,a,b,pair,ha,hb⟩
      exact ⟨hp,a,b,pair,ha,b,hb,rfl⟩
    · rintro ⟨hp,a,b,pair,ha,c,hc,cb⟩
      exact ⟨hp,a,b,pair,ha,j.inj cb ▸ hc⟩
  rw [← eq]
  exact front.product (C:=C) zo back J

include high base gen in
theorem realized_join_at (zo : O.Models ZF) (hw : M.IsOmega w)
    (oa : M.IsOrdinal α) (ab : M.MemberSubset α β)
    (jg : ∀ x, Gval_d M Pa Ua Pa g₀ x (j.map x))
    (tail : OrdinaryTail Ka Pb B S)
    (genT : Generic_d L₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map g₁))
    (front : Realized i g₀) (back : Realized i g₁) :
    ∃ G : M.Domain → Prop, Realized i G ∧ Generic_d M Pb Ub Pb G ∧
      (∀ p, g₀ p ↔ M.mem p Pa ∧ G p) ∧
      (∀ p t r, g₀ p → g₁ t → JoinGraphs p t r → G r) ∧
      Miso_over_d (extension_l M Z Pb Ub Pb G)
        (extension_l L₀ z₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map g₁))
        (Gval_d M Pb Ub Pb G)
        (fun x => Gval_d L₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map g₁) (j.map x)) := by
  obtain ⟨J,V,F,prod,OP,d,graph,_⟩ := ordinary_tail_factor C base high tail oa ab hw
  obtain ⟨b,hb,top⟩ := Levy.top Z hw base
  obtain ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward _ _ hp hb (top _ (gen.proper _ hp).1)
  obtain ⟨l,check,_,_⟩ := check_map_l (Levy.poset Z base) Z gen gb
  have same : l = j.map := funext fun x =>
    (gval_check_map_l (Levy.poset Z base) Z gen gb l check x _).mp (jg x)
  subst l
  have OT := image_cond_order_l k z₀.1 j.map j.inj j.full (tail.poset C)
  obtain ⟨pg,iso⟩ := prod.extension_l Z (Levy.poset Z base) (tail.poset C) OP top
    gen gb j.map check (fun _ _ _ _ => Iff.rfl) OT genT
  obtain ⟨a,ha,top'⟩ := Levy.top Z hw high
  obtain ⟨gg,iso'⟩ := d.push_extension_l Z OP (Levy.poset Z high) ha top' pg
  have real := (paired_filter (C:=C) j zo front back J).push (C:=C) zo d
  have exact_union (p t r : M.Domain) (hp : g₀ p) (ht : g₁ t) (join : JoinGraphs p t r) :
      Push_generic_d Pb Ub F (Prod_generic_d Z J j.map (Em_generic_d j.map g₁)) r := by
    obtain ⟨z,pair⟩ := I.total p t
    have bt : Em_generic_d j.map g₁ (j.map t) := ⟨t,ht,rfl⟩
    have ht' := j.mem.mp (genT.proper _ bt).1
    have hz := (prod.pair z).mpr ⟨p,(gen.proper p hp).1,t,ht',pair⟩
    have zr := (graph z r).mpr ⟨hz,p,t,pair,join⟩
    have hr := (d.domain _ _ zr).2.1
    exact ⟨hr,z,r,⟨hz,p,t,pair,hp,bt⟩,zr,(Levy.poset Z high).refl r hr⟩
  refine ⟨_,real,gg,?_,exact_union,iso'.symm_l.trans_l iso⟩
  intro p
  constructor
  · intro h
    have hp := (gen.proper _ h).1
    obtain ⟨x,hx⟩ := genT.inhabited
    obtain ⟨t,ht,rfl⟩ := (j.full B x).mp (genT.proper _ hx).1
    obtain ⟨z,pair⟩ := I.total p t
    have hz := (prod.pair z).mpr ⟨p,hp,t,ht,pair⟩
    obtain ⟨r,hr,join⟩ := ordinary_join C base high tail ab hw hp ht
    obtain ⟨_,reg,entry⟩ := CheckedRows.initial_embedding C base high oa ab hw
    have inc := (reg.domain p p ((entry p p).mpr ⟨hp,rfl⟩)).2.2.1
    exact ⟨hp,inc,z,r,⟨hz,p,t,pair,h,hx⟩,(graph _ _).mpr ⟨hz,p,t,pair,join⟩,
      (high.order _ _).mpr ⟨hr,inc,fun _ e => (join _).mpr (.inl e)⟩⟩
  · rintro ⟨hp,_,z,r,⟨hz,q,t,pair,hq,_⟩,zr,rp⟩
    obtain ⟨_,q',t',pair',join⟩ := (graph _ _).mp zr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    have ht := (prod.components_l Z hz pair).2
    apply gen.upward q p hq hp
    refine (base.order _ _).mpr ⟨(gen.proper _ hq).1,hp,?_⟩
    intro a ha
    exact (join_front tail ht join (old_front C base hp ha)).mp (((high.order _ _).mp rp).2.2 a ha)

include high base gen in
theorem realized_join (zo : O.Models ZF) (hw : M.IsOmega w)
    (oa : M.IsOrdinal α) (ab : M.MemberSubset α β)
    (jg : ∀ x, Gval_d M Pa Ua Pa g₀ x (j.map x))
    (tail : OrdinaryTail Ka Pb B S)
    (genT : Generic_d L₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map g₁))
    (front : Realized i g₀) (back : Realized i g₁) :
    ∃ G : M.Domain → Prop, Realized i G ∧ Generic_d M Pb Ub Pb G ∧
      (∀ p, g₀ p ↔ M.mem p Pa ∧ G p) ∧
      Miso_over_d (extension_l M Z Pb Ub Pb G)
        (extension_l L₀ z₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map g₁))
        (Gval_d M Pb Ub Pb G)
        (fun x => Gval_d L₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map g₁) (j.map x)) := by
  obtain ⟨G,live,gg,cut,_,iso⟩ := realized_join_at (C:=C) base high gen j zo hw oa ab jg tail genT front back
  exact ⟨G,live,gg,cut,iso⟩

#print axioms realized_join_at
#print axioms realized_join
end UltimateL.Intro.WeakCollapse.Steel66
