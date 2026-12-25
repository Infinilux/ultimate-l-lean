import UltimateL_WoodinIssue30ProbeSource

/-!
# Issue 30: the membership test is a ground formula

Relativize just two fixed formulas, function-name checking and the
forcing of a single graph edge, to a transitive source. Unlike the
plain real-name test, insist on an actual row of σ whose weight is
in G. The resulting predicate is first-order in the ambient model,
with no external well-foundedness test or satisfaction class.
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


set_predicate Issue30Hit / issue30Hit_m (W P V w G σ x) in M using (Extensional M)
    satisfies issue30Hit_sat_l :=
  ⟪∃ b ∈ W, ∃ p ∈ W, ∃ t ∈ W, ∃ u ∈ W, ∃ s ∈ W, b ∈ G ∧ p ∈ G ∧
    (∃ r ∈ W, r ∈ G ∧ entry_sat_l(s,r,σ)) ∧
    lr_rel_anchor_sat_l[⟨fn_check0_m,fn_check0_closed_l⟩] (W, rowₛ[P,V,P,b,w,w,p,t,u,s]) ∧
    (∀ i y, entry_sat_l(i,y,x) ↔ i ∈ W ∧ y ∈ W ∧ ∃ q ∈ W, q ∈ G ∧
      lr_rel_anchor_sat_l[⟨nentry0_m,nentry0_closed_l⟩] (W, rowₛ[P,V,P,b,s,i,y,q]))⟫

section
variable {c X R : M.Domain} (source : Smem_d I c X R) (trans : M.TransitiveSet X)
local_alias "N" => smdl_structure_l I (R:=R) (And.left (And.right (And.left source)))
include trans

private theorem issue30_rel_read {n : Nat} (φ : Formula 1 n) (hc : φ.FreeClosed)
    (η : Env N n) (v : Fin n → M.Domain) (he : ∀ i, v i = (η.bound i).val) :
    Lr_env_d X (fun _ => X) φ v ↔ Formula.satisfies η φ := by
  let ρ : Env M n := ⟨v,fun _ => X⟩
  let r : Fin n → Term (n+1) := fun i => .bound i.succ
  exact (lr_rel_anchor_sat_l ⟨φ,hc⟩ (ρ.push X) .newest r).symm.trans
    (lr_rel_decode_l I source.1 source.2 trans φ hc η (ρ.push X) .newest r rfl he)

set_option maxHeartbeats 350000 in
/-- The extra hit condition is decoded at the same name s as
the real graph. No change of representative may lose the row. -/
theorem issue30_hit_read (native : (N).Models ZF)
    (P V w σ : (N).Domain) (G x : M.Domain) :
    Issue30Hit X P.val V.val w.val G σ.val x ↔
      ∃ b p t u s : (N).Domain, M.mem b.val G ∧ M.mem p.val G ∧
        (∃ r : (N).Domain, M.mem r.val G ∧ Entry_d N s r σ) ∧
        (Check_d N b w t ∧ Check_d N b w u ∧ Fn_name_d N P V P p t u s) ∧
        ∀ i y, Entry_d M i y x ↔ ∃ a d : (N).Domain, a.val = i ∧ d.val = y ∧
          ∃ q : (N).Domain, M.mem q.val G ∧ Nentry_d P V P b s a d q := by
  have inj : Function.Injective (Subtype.val : (N).Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have e := image_entry_iff_l Subtype.val inj (smem_full_l I source trans)
    (KP.exists_pair (ZF.modelsKP native)) Z.1
  have typed (b p t u s : (N).Domain) :=
    (issue30_rel_read C source trans fn_check0_m fn_check0_closed_l
      (⟨fun i => [P,V,P,b,w,w,p,t,u,s].get i,fun _ => s⟩ : Env N 10)
      (Surface.sp_cons P.val (Surface.sp_cons V.val (Surface.sp_cons P.val (Surface.sp_cons b.val (Surface.sp_cons w.val (Surface.sp_cons w.val (Surface.sp_cons p.val (Surface.sp_cons t.val (Surface.sp_cons u.val (Surface.sp_cons s.val Fin.elim0))))))))))
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))))))).trans
      (show Formula.satisfies (⟨fun i => [P,V,P,b,w,w,p,t,u,s].get i,fun _ => s⟩ : Env N 10)
          fn_check0_m ↔ Check_d N b w t ∧ Check_d N b w u ∧ Fn_name_d N P V P p t u s from by
        simp only [fn_check0_m,Formula.satisfies_conj_iff,check_sat_l N native.1,fn_name_sat_l native.1]; rfl)
  have edge (b s a d q : (N).Domain) :=
    (issue30_rel_read C source trans nentry0_m nentry0_closed_l
      (⟨fun i => [P,V,P,b,s,a,d,q].get i,fun _ => s⟩ : Env N 8)
      (Surface.sp_cons P.val (Surface.sp_cons V.val (Surface.sp_cons P.val (Surface.sp_cons b.val (Surface.sp_cons s.val (Surface.sp_cons a.val (Surface.sp_cons d.val (Surface.sp_cons q.val Fin.elim0))))))))
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))))).trans
      (show Formula.satisfies (⟨fun i => [P,V,P,b,s,a,d,q].get i,fun _ => s⟩ : Env N 8)
          nentry0_m ↔ Nentry_d P V P b s a d q from by
        simp only [nentry0_m,nentry_sat_l native.1]; rfl)
  constructor
  · rintro ⟨b,hb,p,hp,t,ht,u,hu,s,hs,bG,pG,⟨r,hr,rG,sr⟩,fn,read⟩
    let b₀ : (N).Domain := ⟨b,hb⟩
    let s₀ : (N).Domain := ⟨s,hs⟩
    refine ⟨b₀,⟨p,hp⟩,⟨t,ht⟩,⟨u,hu⟩,s₀,bG,pG,
      ⟨⟨r,hr⟩,rG,(e s₀ ⟨r,hr⟩ σ).mpr sr⟩,
      (typed b₀ ⟨p,hp⟩ ⟨t,ht⟩ ⟨u,hu⟩ s₀).mp fn,fun i y => ?_⟩
    apply (read i y).trans
    constructor
    · rintro ⟨hi,hy,q,hq,qG,force⟩
      exact ⟨⟨i,hi⟩,⟨y,hy⟩,rfl,rfl,⟨q,hq⟩,qG,(edge b₀ s₀ ⟨i,hi⟩ ⟨y,hy⟩ ⟨q,hq⟩).mp force⟩
    · rintro ⟨a,d,rfl,rfl,q,qG,force⟩
      exact ⟨a.property,d.property,q.val,q.property,qG,(edge b₀ s₀ a d q).mpr force⟩
  · rintro ⟨b,p,t,u,s,bG,pG,⟨r,rG,sr⟩,fn,read⟩
    refine ⟨b.val,b.property,p.val,p.property,t.val,t.property,u.val,u.property,s.val,s.property,
      bG,pG,⟨r.val,r.property,rG,(e s r σ).mp sr⟩,
      (typed b p t u s).mpr fn,fun i y => ?_⟩
    apply (read i y).trans
    constructor
    · rintro ⟨a,d,rfl,rfl,q,qG,force⟩
      exact ⟨a.property,d.property,q.val,q.property,qG,(edge b s a d q).mpr force⟩
    · rintro ⟨hi,hy,q,hq,qG,force⟩
      exact ⟨⟨i,hi⟩,⟨y,hy⟩,rfl,rfl,⟨q,hq⟩,qG,(edge b s ⟨i,hi⟩ ⟨y,hy⟩ ⟨q,hq⟩).mp force⟩
end
#print axioms issue30_hit_read
end UltimateL.Intro.WeakCollapse
