import UltimateL_CommonOuter
import YesMetaZFC.Model.Forcing.Ground.RankAcc

/-! # Canonical bounded copies at accessible tower heights

Only the chosen ordinal, not the complete tower ultrapower, is assumed
externally accessible. Its true rank segment therefore has a canonical
member-full copy in the common small-graph universe. If two such bounds
are nested, their copies agree on every overlapping set, not merely on
the overlap's ordinals. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Sealing

universe u
variable {M : Structure.{u}}

def steelSetCut (D : M.Domain) (nonempty : ∃ x, M.mem x D) : Structure.{u} :=
  ⟨{x // M.mem x D}, nonempty.elim (fun a h => ⟨⟨a,h⟩⟩), fun a b => M.mem a.val b.val⟩

def steelCutInclusion {D : M.Domain} (tr : M.TransitiveSet D) (ne : ∃ x, M.mem x D) :
    FullMap (steelSetCut D ne) M where
  map := Subtype.val
  inj := fun _ _ h => Subtype.ext h
  full a y := ⟨fun h => ⟨⟨y,tr _ a.property y h⟩,h,rfl⟩,
    fun ⟨_,h,eq⟩ => eq ▸ h⟩

private theorem cutExt {D : M.Domain} (tr : M.TransitiveSet D) (ne : ∃ x, M.mem x D)
    (ext : Extensional M) : Extensional (steelSetCut D ne) := by
  let i := steelCutInclusion tr ne
  refine ⟨fun x y agree => i.inj (ext.eq_of_same_members _ _ ?_)⟩
  intro z
  rw [i.full,i.full]
  exact exists_congr (fun a => and_congr (agree a) Iff.rfl)

private theorem cutWf {D : M.Domain} (tr : M.TransitiveSet D) (ne : ∃ x, M.mem x D)
    (acc : Acc M.mem D) : WellFounded (steelSetCut D ne).mem := by
  let i := steelCutInclusion tr ne
  exact ⟨fun a => (image_acc_iff_l i.map i.full).mp (acc.inv a.property)⟩

/-- The left leg is the literal inclusion of the rank, the right leg is
its actual well-founded code. No wellfoundedness beyond this height. -/
noncomputable def steelRankCopy (Z : M.Models ZF) {θ D : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ D) (acc : Acc M.mem θ)
    (ne : ∃ x, M.mem x D) : FullMap (steelSetCut D ne) sg_structure.{u} :=
  let tr := v_transitive_l _ rank
  let idFull := fun x y : M.Domain =>
    (show M.mem y (id x) ↔ ∃ z, M.mem z x ∧ id z = y from
      ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩)
  canonicalCopy (cutExt tr ne Z.1) (cutWf tr ne (image_rank_acc_l Z id idFull acc rank))

/-- Different height-by-height choices give compatible actual labels
on overlapping rank segments even when M is illfounded higher up. -/
theorem steel_rank_copies_agree (Z : M.Models ZF) {α β D F : M.Domain}
    (rD : V_d (kp_pair_l (ZF.modelsKP Z)) α D)
    (rF : V_d (kp_pair_l (ZF.modelsKP Z)) β F)
    (aα : Acc M.mem α) (aβ : Acc M.mem β) (subset : M.MemberSubset D F)
    (d : ∃ x, M.mem x D) (f : ∃ x, M.mem x F) (x : (steelSetCut D d).Domain) :
    (steelRankCopy Z rD aα d).map x =
      (steelRankCopy Z rF aβ f).map ⟨x.val,subset _ x.property⟩ := by
  let tr := v_transitive_l _ rD
  let inc : FullMap (steelSetCut D d) (steelSetCut F f) :=
    ⟨fun a => ⟨a.val,subset _ a.property⟩,fun a b h => Subtype.ext (congrArg (fun z : (steelSetCut F f).Domain => z.val) h),
      fun a y => ⟨fun h => ⟨⟨y.val,tr _ a.property _ h⟩,h,Subtype.ext rfl⟩,
        fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  have idFull (x y : M.Domain) : M.mem y (id x) ↔ ∃ z, M.mem z x ∧ id z = y :=
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  exact FullMap.unique (cutWf tr d (image_rank_acc_l Z id idFull aα rD)) sg_extensional
    (steelRankCopy Z rD aα d) (inc.composed (steelRankCopy Z rF aβ f)) x

#print axioms steelRankCopy
#print axioms steel_rank_copies_agree
end UltimateL.Intro.WeakCollapse
