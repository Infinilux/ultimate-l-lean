import UltimateL_LevyReadReals
import YesMetaZFC.Model.Forcing.TwoStep.ComposeExtension

/-! # A common ambient model from a genuine further stage forcing

A sequence of visible prefixes indexed externally need not be a set of the
tower extension. If an actual further forcing over the tower selects the
prefixes, its own generic set codes the union in the second extension.
Flatten the iteration over the original ground before taking the Boolean
quotient. No external well-foundedness or mutual genericity is assumed.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
    {P U Q S : M.Domain} {G H : M.Domain → Prop}
    (big : Cond_order_d M P U P) (small : Cond_order_d M Q S Q)
    (g : Generic_d M P U P G) (h : Generic_d M Q S Q H)
local_alias "A" => extension_l M Z P U P G
local_alias "B" => extension_l M Z Q S Q H
local_alias "ZA" => preserves_zf_l big Z g
variable (e : FullMap M A) (eg : ∀ x, Gval_d M P U P G x (e.map x))
    {T V z : A.Domain} {K : A.Domain → Prop}
    (ord : Cond_order_d A T V z) (gen : Generic_d A T V z K)
local_alias "D" => extension_l A ZA T V z K
local_alias "ZD" => preserves_zf_l ord ZA gen
variable (j : FullMap A D) (jg : ∀ x, Gval_d A T V z K x (j.map x))

include big small g h eg ord gen jg in
/-- Exact criterion for the collapse extension to embed over the ground
into this particular further extension of the tower: its *whole* generic
filter must be an actual set there, read on all old conditions. -/
theorem iterated_visible_filter_iff :
    (∃ Y : D.Domain, ∀ y, D.mem y Y ↔ ∃ p, H p ∧ j.map (e.map p) = y) ↔
      ∃ k : FullMap M B, (∀ x, Gval_d M Q S Q H x (k.map x)) ∧
        ∃ f : FullMap B D, ∀ x, f.map (k.map x) = j.map (e.map x) := by
  constructor
  · rintro ⟨Y,read⟩
    obtain ⟨b,gb⟩ := g.inhabited
    obtain ⟨e',checks,_,_⟩ := check_map_l big Z g gb
    have same : e' = e.map := funext fun x =>
      (gval_check_map_l big Z g gb e' checks x _).mp (eg x)
    subst e'
    obtain ⟨C,R,F,oc,gc,miso⟩ := two_step_extension_over_l Z big g gb e.map checks ord gen
    obtain ⟨s,sg⟩ := check_map Z oc gc
    obtain ⟨m,mem,mi,onto,over⟩ := miso
    let f₀ : FullMap (extension_l M Z C R C F) D := ⟨m,mi,fun x y => by
      obtain ⟨v,rfl⟩ := onto y
      exact ⟨fun hy => ⟨v,(mem v x).mpr hy,rfl⟩,
        fun ⟨a,ha,eq⟩ => eq ▸ (mem a x).mp ha⟩⟩
    have eq (x : M.Domain) : f₀.map (s.map x) = j.map (e.map x) :=
      ((over x _).mp (sg x)).unique_l ord ZA gen (jg (e.map x))
    obtain ⟨Y₀,rfl⟩ := onto Y
    have reads y : (extension_l M Z C R C F).mem y Y₀ ↔ ∃ p, H p ∧ s.map p = y := by
      rw [mem,read]
      exact ⟨fun ⟨p,hp,py⟩ => ⟨p,hp,mi ((eq p).trans py)⟩,
        fun ⟨p,hp,py⟩ => ⟨p,hp,(eq p).symm.trans (congrArg m py)⟩⟩
    obtain ⟨k,kg,i,align⟩ := visible_generic_full_map Z oc small gc h s sg reads
    exact ⟨k,kg,i.composed f₀,fun x => (congrArg f₀.map (align x)).trans (eq x)⟩
  · rintro ⟨k,kg,f,align⟩
    obtain ⟨Y,read,_⟩ := h.value_set_l Z small k.map kg
    refine ⟨f.map Y,fun y => ?_⟩
    rw [f.full]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (read b).mp hb
      exact ⟨p,hp,(align p).symm⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨k.map p,(read _).mpr ⟨p,hp,rfl⟩,align p⟩

include big small g h eg ord gen jg in
/-- Select prefixes by an actual further generic K. If their literal union
reads the given ground-generic H, both extensions embed fully into the
actual two-step extension, aligned on *all* ground sets. This constructs
the union set by Separation, not by collection of an external sequence. -/
theorem stage_union_common_ambient
    (unionH : ∀ q, H q ↔ ∃ (p t X : A.Domain), K p ∧ KPair_d A p t X ∧ A.mem (e.map q) X) :
    ∃ k : FullMap M B, (∀ x, Gval_d M Q S Q H x (k.map x)) ∧
      ∃ f : FullMap B D, ∀ x, f.map (k.map x) = j.map (e.map x) := by
  apply (iterated_visible_filter_iff Z big small g h e eg ord gen j jg).mp
  obtain ⟨F,filter,_⟩ := gen.value_set_l ZA ord j.map jg
  have zD : D.Models ZF := ZD
  let cap := j.map (e.map Q)
  obtainₛ Y, members := ⟪x ∈ cap | ∃ p ∈ F, ∃ t X, kpair0_sat_l(p,t,X) ∧ x ∈ X⟫
  refine ⟨Y,fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨hc,p,hp,t,X,pair,hX⟩ := (members y).mp hy
    obtain ⟨v,hv,rfl⟩ := (j.full _ _).mp hc
    obtain ⟨q,_,rfl⟩ := (e.full _ _).mp hv
    obtain ⟨p₀,hK,rfl⟩ := (filter _).mp hp
    obtain ⟨t₀,X₀,pair₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP ZA) ZD.1 j.map j.inj j.full pair
    exact ⟨q,(unionH q).mpr ⟨p₀,t₀,X₀,hK,pair₀,j.mem.mp hX⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨p,t,X,hp,pt,hX⟩ := (unionH q).mp hq
    exact (members _).mpr ⟨j.mem.mpr (e.mem.mpr (h.proper q hq).1),j.map p,
      (filter _).mpr ⟨p,hp,rfl⟩,j.map t,j.map X,image_kpair_l j.map j.full pt,j.mem.mpr hX⟩

#print axioms iterated_visible_filter_iff
#print axioms stage_union_common_ambient

end UltimateL.Sealing
