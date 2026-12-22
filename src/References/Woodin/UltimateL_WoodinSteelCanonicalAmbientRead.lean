import UltimateL_CommonOuter
import YesMetaZFC.SetTheory.Stationary.CountableRankCollapse

/-! The common forcing ambient need not be well-founded as a whole.
Its accessible substructure nevertheless identifies the canonical
images of all objects that agree across the two bounded real charts. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Sealing
universe u
variable {K L D : Structure.{u}}

/-- Agreement verified in a common forcing structure persists in the
small-graph codes of native well-founded windows. No global ambient
well-foundedness is assumed. -/
theorem canonical_bounded_images_eq_of_ambient_images_eq
    (hK : Extensional K) (hL : Extensional L) (hD : Extensional D)
    (wk : WellFounded K.mem) (wl : WellFounded L.mem)
    (k : FullMap K D) (l : FullMap L D) {x : K.Domain} {y : L.Domain}
    (equal : k.map x = l.map y) :
    (canonicalCopy hK wk).map x = (canonicalCopy hL wl).map y := by
  have accK (a : K.Domain) : Acc D.mem (k.map a) :=
    (image_acc_iff_l k.map k.full).mpr (wk.apply a)
  have accL (a : L.Domain) : Acc D.mem (l.map a) :=
    (image_acc_iff_l l.map l.full).mpr (wl.apply a)
  let A : Structure.{u} :=
    ⟨{d : D.Domain // Acc D.mem d}, ⟨⟨k.map x,accK x⟩⟩,fun a b => D.mem a.val b.val⟩
  let inc : FullMap A D :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a d =>
      ⟨fun h => ⟨⟨d,a.property.inv h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩⟩
  have hA : Extensional A := by
    refine ⟨fun a b same => inc.inj (hD.eq_of_same_members _ _ ?_)⟩
    intro p
    rw [inc.full,inc.full]
    exact exists_congr (fun c => and_congr (same c) Iff.rfl)
  have wA : WellFounded A.mem := ⟨fun a => (image_acc_iff_l inc.map inc.full).mp a.property⟩
  let ka : FullMap K A := ⟨fun a => ⟨k.map a,accK a⟩,fun _ _ h => k.inj (congrArg Subtype.val h),
    fun a b => ⟨fun h => by
      obtain ⟨c,hc,eq⟩ := (k.full a b.val).mp h
      exact ⟨c,hc,Subtype.ext eq⟩,
      fun ⟨c,hc,eq⟩ => eq ▸ (show A.mem ⟨k.map c,accK c⟩ ⟨k.map a,accK a⟩ from k.mem.mpr hc)⟩⟩
  let la : FullMap L A := ⟨fun a => ⟨l.map a,accL a⟩,fun _ _ h => l.inj (congrArg Subtype.val h),
    fun a b => ⟨fun h => by
      obtain ⟨c,hc,eq⟩ := (l.full a b.val).mp h
      exact ⟨c,hc,Subtype.ext eq⟩,
      fun ⟨c,hc,eq⟩ => eq ▸ (show A.mem ⟨l.map c,accL c⟩ ⟨l.map a,accL a⟩ from l.mem.mpr hc)⟩⟩
  let c := canonicalCopy hA wA
  have kEq := FullMap.unique wk sg_extensional (canonicalCopy hK wk) (ka.composed c) x
  have lEq := FullMap.unique wl sg_extensional (canonicalCopy hL wl) (la.composed c) y
  exact kEq.trans ((congrArg c.map (Subtype.ext equal : ka.map x = la.map y)).trans lEq.symm)

section TowerRank
variable {M E : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {ω m W P R a U K₀ η L₀ ρ : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C ω m W P R a U K₀ η L₀ ρ G)
local_alias "N" => cr_structure_l C h

/-- The literal rank-copy relation of an actual cofinal tower really
is one member-full leg, not only existence of representatives. -/
theorem actual_tower_rank_full_chart
    {ground : M.Domain → E.Domain} {q j f B : E.Domain} {b : N.Domain}
    (rel : Cr_rank_iso_d C h ground q j f B b) (tr : E.TransitiveSet B)
    (nb : Nonempty {p // N.mem p b}) :
    ∃ k : FullMap (rt_model_l b nb) E,
      ∀ x, Cr_rank_copy_d C h ground q j f x.val (k.map x) := by
  obtain ⟨k,raw⟩ := Classical.axiomOfChoice
    (fun x : (rt_model_l b nb).Domain => (rel.left x.val).mp x.property)
  refine ⟨⟨k,fun x y eq => Subtype.ext ((rel.compare _ _ _ _ (raw x) (raw y)).1.mpr eq),?_⟩,raw⟩
  intro x a
  constructor
  · intro ax
    have xB := (rel.right (k x)).mpr ⟨x.val,raw x⟩
    obtain ⟨y,ya⟩ := (rel.right a).mp (tr _ xB a ax)
    let v : (rt_model_l b nb).Domain := ⟨y,(rel.left y).mpr ⟨a,ya⟩⟩
    exact ⟨v,(rel.compare _ _ _ _ ya (raw x)).2.mpr ax,
      (rel.compare _ _ _ _ (raw v) ya).1.mp rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact (rel.compare _ _ _ _ (raw y) (raw x)).2.mp hy
end TowerRank

#print axioms canonical_bounded_images_eq_of_ambient_images_eq
#print axioms actual_tower_rank_full_chart
end UltimateL.Intro.WeakCollapse
