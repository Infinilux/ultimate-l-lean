import UltimateL_WoodinIssue30CommonPrefixTruth
/-!
# Actual valuation in a common ambient model

A full ground embedding with internal range, and an internal filter
generic over that ground (not over the ambient model), give a literal
full embedding of the name quotient. This needs neither external
well-foundedness nor a generic over the ambient universe.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
universe u v
variable {M : Structure.{u}} {W : Structure.{v}} (Z : M.Models ZF) (z : W.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP z)
variable {X H : M.Domain} {P R : W.Domain} (e : FullMap W M)

def HasRange (X : M.Domain) := ∀ y, M.mem y X ↔ ∃ x, e.map x = y

theorem HasRange.trans (h : HasRange e X) : M.TransitiveSet X := by
  intro a ha y hy
  obtain ⟨x,rfl⟩ := (h a).mp ha
  obtain ⟨d,_,eq⟩ := (e.full x y).mp hy
  exact (h y).mpr ⟨d,eq⟩

include z in
theorem HasRange.coded (h : HasRange e X) :
    ∃ c S, ∃ src : Smem_d I c X S,
      let N := smdl_structure_l I (R:=S) src.1.2.1
      N.Models ZF ∧ ∃ i : FullMap W N, ∃ f : FullMap N W,
        (∀ x, (i.map x).val = e.map x) ∧ (∀ x, f.map (i.map x) = x) ∧
        (∀ y, i.map (f.map y) = y) := by
  obtain ⟨o,_⟩ := KP.exists_empty (ZF.modelsKP z)
  obtain ⟨c,S,src⟩ := smdl_membership_l I Z ⟨e.map o,(h _).mpr ⟨o,rfl⟩⟩
  have sm : Smem_d I c X S := src
  let N := smdl_structure_l I (R:=S) sm.1.2.1
  let i (x : W.Domain) : N.Domain := ⟨e.map x,(h _).mpr ⟨x,rfl⟩⟩
  have onto : Function.Surjective i := fun y => by
    obtain ⟨x,eq⟩ := (h y.val).mp y.property
    exact ⟨x,Subtype.ext eq⟩
  have inj : Function.Injective i := fun _ _ eq => e.inj (congrArg Subtype.val eq)
  have full := smem_full_l I sm (HasRange.trans e h)
  have rel (x y : W.Domain) : W.mem x y ↔ N.mem (i x) (i y) :=
    e.mem.symm.trans (@image_member_l N M Subtype.val (fun _ _ eq => Subtype.ext eq) full (i x) (i y))
  obtain ⟨f,right⟩ := Classical.axiomOfChoice (show ∀ y, ∃ x, i x = y from onto)
  have left x := inj (right (i x))
  have fi : Function.Injective f := fun a b eq => (right a).symm.trans
    ((congrArg i eq).trans (right b))
  have surj : Function.Surjective f := fun x => ⟨i x,left x⟩
  have rev (x y : N.Domain) : N.mem x y ↔ W.mem (f x) (f y) := by
    rw [rel,right,right]
  have ni : N.Models ZF := by
    refine ⟨⟨?_⟩,fun φ hφ => ?_⟩
    · intro a b same
      apply fi
      apply z.1.eq_of_same_members
      intro y
      obtain ⟨x,rfl⟩ := surj y
      exact (rev x a).symm.trans ((same x).trans (rev x b))
    · rw [Structure.satisfiesSentence_iff]
      intro g
      let η : Env N 0 := ⟨Fin.elim0,g⟩
      apply (formula_image_l f surj rev φ.formula η).mpr
      exact (Formula.closed_env_l _ φ.freeClosed (funext (fun k => Fin.elim0 k))).mp
        ((Structure.satisfiesSentence_iff W φ).mp (z.2 φ hφ) (image_env_l f η).free)
  refine ⟨c,S,sm,ni,⟨i,inj,?_⟩,⟨f,fi,?_⟩,fun _ => rfl,left,right⟩
  · intro a y
    obtain ⟨b,rfl⟩ := onto y
    exact ⟨fun t => ⟨b,(rel b a).mpr t,rfl⟩,fun ⟨x,hx,eq⟩ => eq ▸ (rel x a).mp hx⟩
  · intro a y
    obtain ⟨b,rfl⟩ := surj y
    exact ⟨fun t => ⟨b,(rev b a).mpr t,rfl⟩,fun ⟨x,hx,eq⟩ => eq ▸ (rev x a).mp hx⟩

include Z in
theorem HasRange.extension (h : HasRange e X) (sub : M.MemberSubset H (e.map P))
    (O : Cond_order_d W P R P)
    (gen : Generic_d W P R P (fun p => M.mem (e.map p) H)) :
    let G := fun p => M.mem (e.map p) H
    ∃ d : FullMap (extension_l W z P R P G) M,
      ∀ a x, Gval_d W P R P G a x → d.map x = e.map a := by
  intro G
  obtain ⟨c,S,src,zn,i,f,base,left,right⟩ := HasRange.coded Z z e h
  let N := smdl_structure_l I (R:=S) src.1.2.1
  let T : N.Domain → Prop := fun p => M.mem p.val H
  have order : Cond_order_d N (i.map P) (i.map R) (i.map P) := by
    apply image_cond_order_reflect_l (ZF.modelsKP zn) z.1 f.map f.inj f.full
    rwa [left,left]
  have generic : Generic_d N (i.map P) (i.map R) (i.map P) T := by
    have t : T = G ∘ f.map := funext fun p => propext (by
      change M.mem p.val H ↔ M.mem (e.map (f.map p)) H
      rw [←base,right])
    rw [t]
    apply Generic_d.ground_pull_l (ZF.modelsKP zn) z.1 f.map f.inj f.full
    rwa [left,left]
  have code := (Smem_d.generic_code_l I Z.1 src (HasRange.trans e h) (ZF.modelsKP zn)
    (i.map P) (i.map R) (i.map P) H).mpr ⟨(base P).symm ▸ sub,generic⟩
  obtain ⟨_,m,_,_,mi,mf,mg,_⟩ := bg_extension_l Z src (HasRange.trans e h) zn order code
  have onto : Function.Surjective i.map := fun y => ⟨f.map y,right y⟩
  have el : Pe_d i.map := fun φ _ ρ => formula_image_l i.map onto (fun _ _ => i.mem.symm) φ ρ
  have accept (p) (hp : G p) : T (i.map p) := by
    change M.mem (i.map p).val H
    rwa [base]
  obtain ⟨j,ji,je,keep,all⟩ := em_lift_same_l z zn i.map el rfl rfl rfl O gen generic accept
  let E := extension_l W z P R P G
  let F := extension_l N zn (i.map P) (i.map R) (i.map P) T
  have jf (a : E.Domain) (y : F.Domain) : F.mem y (j a) ↔ ∃ x, E.mem x a ∧ j x = y := by
    obtain ⟨x,rfl⟩ := all onto y
    exact ⟨fun l => ⟨x,(em_member_l j je x a).mpr l,rfl⟩,
      fun ⟨u,hu,eq⟩ => eq ▸ (em_member_l j je u a).mp hu⟩
  refine ⟨⟨m ∘ j,mi.comp ji,image_full_comp_l j m jf mf⟩,?_⟩
  rintro a x ⟨p,t,hp,ck,val⟩
  have check := image_check_l i.map i.inj i.full (ZF.modelsKP z) zn.1 ck
  exact (mg (i.map a) (j x) ⟨_,_,accept _ hp,check,keep _ _ val⟩).trans (base a)

#print axioms HasRange.extension
end UltimateL.Intro.WeakCollapse.Steel66
