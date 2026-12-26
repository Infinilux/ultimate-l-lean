import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingNodes
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! Pushing literal copies of families is different from pushing their
filter extensions. For an onto coordinate projection, a new target
subset cannot have an old inverse image: it would be the direct image
of that old set. This handles every new subset, not just checked tests. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a x, N.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)

include Z W inj full in
/-- A surjective internal map forces any target subset whose inverse
image is checked to be checked as well. No powerset preservation. -/
theorem steel_subset_of_checked_preimage {X Y t B : M.Domain} {D : N.Domain}
    (fn : Fn0_d X Y t) (onto : ∀ y, M.mem y Y → ∃ x, M.mem x X ∧ Rd_entry_d x y t)
    (sub : N.MemberSubset D (e Y)) (pull : FilterZF.Pull_d (e X) (e t) D (e B)) :
    ∃ A, M.MemberSubset A Y ∧ e A = D ∧ FilterZF.Pull_d X t A B := by
  obtainₛ A, image := ⟪y ∈ Y | ∃ x ∈ B, rd_entry0_sat_l(x,y,t)⟫
  have edge := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have mem {a b} := image_member_l e inj full (a:=a) (b:=b)
  have f := fn0_function_l (ZF.modelsKP W) ((rq_fn_image_l Z W e inj full X Y t).mp fn)
  have same := W.1.eq_of_same_members (e A) D (fun y => by
    constructor
    · intro yA
      obtain ⟨v,va,rfl⟩ := (full A y).mp yA
      obtain ⟨_,x,xb,xv⟩ := (image v).mp va
      obtain ⟨_,v',vd,xv'⟩ := (pull (e x)).mp (mem.mpr xb)
      exact (f.1.2 (e x) v' (e v) xv' ((edge x v t).mp xv)) ▸ vd
    · intro yd
      obtain ⟨v,vy,rfl⟩ := (full Y y).mp (sub y yd)
      obtain ⟨x,xx,xv⟩ := onto v vy
      have xb := (pull (e x)).mpr ⟨mem.mpr xx,e v,yd,(edge x v t).mp xv⟩
      exact mem.mpr ((image v).mpr ⟨vy,x,mem.mp xb,xv⟩))
  subst D
  obtain ⟨C,hc⟩ := ed_pull_l Z X t A
  have h := rq_pull_image_l Z W e inj full hc
  obtain rfl := inj (W.1.eq_of_same_members _ _ (fun x => (h x).trans (pull x).symm))
  exact ⟨A,fun y h => ((image y).mp h).1,rfl,hc⟩

include Z W inj full in
/-- Coherence of the two copied measure families on *all* subsets of the
outer carrier. They need not be ambient filters or ultrafilters. -/
theorem steel_checked_surjective_push {X Y U t V : M.Domain}
    (fn : Fn0_d X Y t) (onto : ∀ y, M.mem y Y → ∃ x, M.mem x X ∧ Rd_entry_d x y t) :
    Ed_push_d X Y U t V ↔ Ed_push_d (e X) (e Y) (e U) (e t) (e V) := by
  have mem {a b} := image_member_l e inj full (a:=a) (b:=b)
  have sub {a b} := image_subset_iff_l e inj full (a:=a) (b:=b)
  constructor
  · intro h D
    constructor
    · intro dV
      obtain ⟨A,aV,rfl⟩ := (full V D).mp dV
      obtain ⟨ay,B,bU,pull⟩ := (h A).mp aV
      exact ⟨sub.mpr ay,e B,mem.mpr bU,rq_pull_image_l Z W e inj full pull⟩
    · rintro ⟨dy,B',bU,pull⟩
      obtain ⟨B,inU,rfl⟩ := (full U B').mp bU
      obtain ⟨A,ay,rfl,hb⟩ := steel_subset_of_checked_preimage Z W e inj full fn onto dy pull
      exact mem.mpr ((h A).mpr ⟨ay,B,inU,hb⟩)
  · intro h A
    constructor
    · intro aV
      obtain ⟨ay,B',bU,pull⟩ := (h (e A)).mp (mem.mpr aV)
      obtain ⟨B,inU,rfl⟩ := (full U B').mp bU
      obtain ⟨C,hc⟩ := ed_pull_l Z X t A
      have h' := rq_pull_image_l Z W e inj full hc
      have eq : C = B := inj (W.1.eq_of_same_members _ _ (fun x => (h' x).trans (pull x).symm))
      exact ⟨sub.mp ay,C,eq.symm ▸ inU,hc⟩
    · rintro ⟨ay,B,bU,hb⟩
      exact mem.mp ((h (e A)).mpr ⟨sub.mpr ay,e B,mem.mpr bU,rq_pull_image_l Z W e inj full hb⟩)

#print axioms steel_subset_of_checked_preimage
#print axioms steel_checked_surjective_push
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
