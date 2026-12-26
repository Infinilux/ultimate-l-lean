import UltimateL_LevySolovayWholeSystem
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedRepresentation

/-! # A bounded subtree selected by finite measure-one generators

For weak homogeneity, no full one-ultrafilter-per-string table is needed
to retain the positive projection. A single already captured relation
records the checked generators for finite sections. Prefix-closing their
actual nodes gives a bounded-stage tree, not a name for the higher tree.
-/
namespace UltimateL.Sealing.LevySolovay

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v

variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Each selected node is a prefix of a paired word formed using one
of the recorded section generators. All quantifiers range over supplied sets. -/
set_predicate GeneratedSubtree / generatedSubtree_m (w P Q F W B L S) in M using Z.1, I
    satisfies generatedSubtree_sat_l :=
  ⟪∀ t, t ∈ S ↔ t ∈ F ∧ (∃ q ∈ F, t ⊆ q ∧ ∃ n ∈ w,
    Fn0_d(n,Q,q) ∧ ∃ s ∈ W, Fn0_d(n,w,s) ∧ ∃ H ∈ B, rd_entry0_sat_l(s,H,L) ∧
      ∃ v ∈ H, Fn0_d(n,P,v) ∧ Td_zip_d(s,v,q))⟫

include Z in
theorem generated_subtree_exists (w P Q F W B L : M.Domain) :
    ∃ S, Tree_d F S ∧ GeneratedSubtree (M := M) w P Q F W B L S := by
  have ext := Z.1
  obtainₛ S, h := ⟪t ∈ F | ∃ q ∈ F, t ⊆ q ∧ ∃ n ∈ w,
    Fn0_d(n,Q,q) ∧ ∃ s ∈ W, Fn0_d(n,w,s) ∧ ∃ H ∈ B, rd_entry0_sat_l(s,H,L) ∧ ∃ v ∈ H, Fn0_d(n,P,v) ∧ Td_zip_d(s,v,q)⟫
  have read : GeneratedSubtree (M := M) w P Q F W B L S := h
  exact ⟨S,⟨fun t ht => ((read t).mp ht).1,fun q hq t tF tq => by
    obtain ⟨_,v,vF,qv,n,hn,fv,s,hs,fs,H,hH,sH,a,ha,fa,z⟩ := (read q).mp hq
    exact (read t).mpr ⟨tF,v,vF,fun x hx => qv x (tq x hx),n,hn,fv,s,hs,fs,H,hH,sH,a,ha,fa,z⟩⟩,read⟩

include Z in
/-- Membership in the generated tree is unchanged by a member-full map. -/
theorem generated_subtree_image (ZN : N.Models ZF) (i : FullMap M N)
    {w P Q F W B L S : M.Domain}
    (read : GeneratedSubtree (M := M) w P Q F W B L S) :
    GeneratedSubtree (M := N) (i.map w) (i.map P) (i.map Q) (i.map F) (i.map W) (i.map B) (i.map L) (i.map S) := by
  have edge := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have fn := rq_fn_image_l Z ZN i.map i.inj i.full
  have sub {a b : M.Domain} : N.MemberSubset (i.map a) (i.map b) ↔ M.MemberSubset a b :=
    image_subset_iff_l i.map i.inj i.full
  have zip {n s a q : M.Domain} (fs : Fn0_d n w s) (fa : Fn0_d n P a) (fq : Fn0_d n Q q) :
      Td_zip_d s a q ↔ Td_zip_d (i.map s) (i.map a) (i.map q) := by
    exact rq_zip_image_l Z ZN i.map i.inj i.full (fn0_function_l (ZF.modelsKP Z) fs).1.1
      (fn0_function_l (ZF.modelsKP Z) fa).1.1 (fn0_function_l (ZF.modelsKP Z) fq).1.1
  intro t
  constructor
  · intro mt
    obtain ⟨u,mu,rfl⟩ := (i.full S t).mp mt
    obtain ⟨uF,q,qF,uq,n,nw,fq,s,sW,fs,H,hB,sH,v,vH,fv,z⟩ := (read u).mp mu
    exact ⟨i.mem.mpr uF,i.map q,i.mem.mpr qF,sub.mpr uq,i.map n,i.mem.mpr nw,(fn _ _ _).mp fq,
      i.map s,i.mem.mpr sW,(fn _ _ _).mp fs,i.map H,i.mem.mpr hB,(edge _ _ _).mp sH,
      i.map v,i.mem.mpr vH,(fn _ _ _).mp fv,(zip fs fv fq).mp z⟩
  · rintro ⟨tF,q,qF,tq,n,nw,fq,s,sW,fs,H,hB,sH,v,vH,fv,z⟩
    obtain ⟨t,tF₀,rfl⟩ := (i.full F t).mp tF
    obtain ⟨q,qF₀,rfl⟩ := (i.full F q).mp qF
    obtain ⟨n,nw₀,rfl⟩ := (i.full w n).mp nw
    obtain ⟨s,sW₀,rfl⟩ := (i.full W s).mp sW
    obtain ⟨H,hB₀,rfl⟩ := (i.full B H).mp hB
    obtain ⟨v,vH₀,rfl⟩ := (i.full H v).mp vH
    have fq' := (fn _ _ _).mpr fq
    have fs' := (fn _ _ _).mpr fs
    have fv' := (fn _ _ _).mpr fv
    exact i.mem.mpr ((read t).mpr ⟨tF₀,q,qF₀,sub.mp tq,n,nw₀,fq',s,sW₀,fs',H,hB₀,(edge _ _ _).mpr sH,
      v,vH₀,fv',(zip fs' fv' fq').mpr z⟩)

end UltimateL.Sealing.LevySolovay
