import UltimateL_WoodinIssue30TowerSeed

/-!
# Issue 30: identify and lift the small shell

The seed collapse in the tower and Vθ in the ground map to exactly
one set in the large extension. This produces an isomorphism, not
mere agreement on ordinals. Lift it through the same filter and
then through the transitive ground inclusion. Value agreement on
all source names uses the internal local-extension theorem; it
requires no external accessibility of the name or of θ.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

universe v r
variable {N : Structure.{v}} {E : Structure.{r}}

theorem issue30_match_source (ZN : N.Models ZF)
    {X c R : M.Domain} (source : Smem_d I c X R) (tr : M.TransitiveSet X)
    (native : (smdl_structure_l I (R:=R) source.1.2.1).Models ZF)
    {B : N.Domain} (bt : N.TransitiveSet B) (ne : ∃ z, N.mem z B)
    (i : M.Domain → E.Domain) (ii : Function.Injective i)
    (ifull : ∀ d y, E.mem y (i d) ↔ ∃ x, M.mem x d ∧ i x = y)
    (π : N.Domain → E.Domain) (pi : Function.Injective π)
    (pf : ∀ d y, E.mem y (π d) ↔ ∃ x, N.mem x d ∧ π x = y)
    (be : π B = i X) :
    let K := smdl_structure_l I (R:=R) source.1.2.1
    let J := kp_pair_l (ZF.modelsKP ZN)
    ∃ d S, ∃ src : Smem_d J d B S,
      let L := smdl_structure_l J (R:=S) src.1.2.1
      L.Models ZF ∧ ∃ e : L.Domain → K.Domain, Function.Injective e ∧ Function.Surjective e ∧
        Pe_d e ∧ ∀ a, π a.val = i (e a).val := by
  let K := smdl_structure_l I (R:=R) source.1.2.1
  let J := kp_pair_l (ZF.modelsKP ZN)
  obtain ⟨d,S,sm⟩ := smdl_membership_l J ZN ne
  have src : Smem_d J d B S := sm
  let L := smdl_structure_l J (R:=S) src.1.2.1
  have pull (a : L.Domain) : ∃ b : K.Domain, π a.val = i b.val := by
    have inside := (pf B _).mpr ⟨a.val,a.property,rfl⟩
    obtain ⟨b,hb,eq⟩ := (ifull X _).mp (be ▸ inside)
    exact ⟨⟨b,hb⟩,eq.symm⟩
  obtain ⟨e,same⟩ := Classical.axiomOfChoice pull
  have ei : Function.Injective e := by
    intro a b eq
    apply Subtype.ext
    apply pi
    rw [same a,same b,eq]
  have onto : Function.Surjective e := by
    intro b
    have inside := (ifull X _).mpr ⟨b.val,b.property,rfl⟩
    obtain ⟨a,ha,eq⟩ := (pf B _).mp (be.symm ▸ inside)
    exact ⟨⟨a,ha⟩,Subtype.ext (ii ((same ⟨a,ha⟩).symm.trans eq))⟩
  have lf := smem_full_l J src bt
  have kf := smem_full_l I source tr
  have rel (a b : L.Domain) : L.mem a b ↔ K.mem (e a) (e b) := by
    have r : E.mem (π a.val) (π b.val) ↔ E.mem (i (e a).val) (i (e b).val) := by rw [same a,same b]
    exact (@image_member_l L N Subtype.val (fun _ _ h => Subtype.ext h) lf a b).symm.trans
      ((image_member_l π pi pf).symm.trans
        (r.trans ((image_member_l i ii ifull).trans
          (@image_member_l K M Subtype.val (fun _ _ h => Subtype.ext h) kf (e a) (e b)))))
  have el : Pe_d e := fun φ _ ρ => formula_image_l e onto rel φ ρ
  have ZL : L.Models ZF := by
    refine ⟨⟨?_⟩,fun φ hφ => ?_⟩
    · intro a b sameMem
      apply ei
      apply native.1.eq_of_same_members
      intro y
      obtain ⟨z,rfl⟩ := onto y
      exact (rel z a).symm.trans ((sameMem z).trans (rel z b))
    · rw [Structure.satisfiesSentence_iff]
      intro g
      let η : Env L 0 := ⟨Fin.elim0,g⟩
      apply (el φ.formula φ.freeClosed η).mpr
      exact (Formula.closed_env_l _ φ.freeClosed (funext (fun k => Fin.elim0 k))).mp
        ((Structure.satisfiesSentence_iff K φ).mp (native.2 φ hφ) (image_env_l e η).free)
  exact ⟨d,S,src,ZL,e,ei,onto,el,same⟩

set_option maxHeartbeats 1000000 in
theorem issue30_shell_lift
    {X c R : M.Domain} (source : Smem_d I c X R) (tr : M.TransitiveSet X)
    (native : (smdl_structure_l I (R:=R) source.1.2.1).Models ZF)
    (P V : (smdl_structure_l I (R:=R) source.1.2.1).Domain)
    (O : Cond_order_d M P.val V.val P.val)
    {H : M.Domain → Prop} (g : Generic_d M P.val V.val P.val H)
    (j : M.Domain → (extension_l M Z P.val V.val P.val H).Domain)
    (ji : Function.Injective j)
    (jf : ∀ d y, y ∈ j d ↔ ∃ x, M.mem x d ∧ j x = y)
    (ground : ∀ d, Gval_d M P.val V.val P.val H d (j d))
    (ZN : N.Models ZF)
    (e : N.Domain → (smdl_structure_l I (R:=R) source.1.2.1).Domain)
    (onto : Function.Surjective e) (el : Pe_d e)
    (p t : N.Domain) (ep : e p = P) (et : e t = V)
    (o : Cond_order_d N p t p)
    {G : N.Domain → Prop} (gen : Generic_d N p t p G)
    (accepted : ∀ a, G a → H (e a).val) :
    let F := extension_l N ZN p t p G
    let W := extension_l M Z P.val V.val P.val H
    ∃ l : F.Domain → W.Domain, Function.Injective l ∧
      (∀ a y, W.mem y (l a) ↔ ∃ x, F.mem x a ∧ l x = y) ∧
      (∀ a x, Qval_d N p t p G a x → Qval_d M P.val V.val P.val H (e a).val (l x)) ∧
      (∀ a x, Gval_d N p t p G a x → l x = j (e a).val) := by
  let K := smdl_structure_l I (R:=R) source.1.2.1
  let F := extension_l N ZN p t p G
  let W := extension_l M Z P.val V.val P.val H
  let K' := extension_l K native P V P (H ∘ Subtype.val)
  have ki : Function.Injective (Subtype.val : K.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have kf := smem_full_l I source tr
  have ok := image_cond_order_reflect_l (ZF.modelsKP native) Z.1 Subtype.val ki kf O
  have hk := g.ground_pull_l (ZF.modelsKP native) Z.1 Subtype.val ki kf
  obtain ⟨l,li,le,values,surj⟩ := em_lift_same_l ZN native e el ep et ep o gen hk accepted
  have lf a y : K'.mem y (l a) ↔ ∃ x, F.mem x a ∧ l x = y := by
    obtain ⟨x,rfl⟩ := surj onto y
    exact ⟨fun h => ⟨x,(em_member_l l le x a).mpr h,rfl⟩,
      fun ⟨z,h,eq⟩ => eq ▸ (em_member_l l le z a).mp h⟩
  obtain ⟨_,_,m,_,mi,_,mf,mv,_⟩ := local_ground_extension_l Z source tr native ok g j ji jf ground
  have vals a x (h : Qval_d N p t p G a x) := mv _ _ (values a x h)
  have ei : Function.Injective e := by
    intro a b ab
    exact ZN.1.eq_of_same_members _ _ (fun d =>
      (em_member_l e el d a).trans (by rw [ab];exact (em_member_l e el d b).symm))
  have ef a y : K.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y := by
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨fun h => ⟨x,(em_member_l e el x a).mpr h,rfl⟩,
      fun ⟨z,h,eq⟩ => eq ▸ (em_member_l e el z a).mp h⟩
  refine ⟨m ∘ l,mi.comp li,image_full_comp_l l m lf mf,vals,?_⟩
  rintro a x ⟨b,t',hb,check,tx⟩
  have ct := image_check_l (Subtype.val ∘ e) (ki.comp ei) (image_full_comp_l e Subtype.val ef kf)
    (ZF.modelsKP ZN) Z.1 check
  exact Gval_d.unique_l O Z g ⟨(e b).val,(e t').val,accepted b hb,ct,vals _ _ tx⟩ (ground (e a).val)

#print axioms issue30_match_source
#print axioms issue30_shell_lift
end UltimateL.Intro.WeakCollapse
