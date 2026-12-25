import UltimateL_WoodinIssue30Links
/-!
# Issue 30: reconstruct all marked labels in the object model

Every active slot is covered by sufficiently long cuts. The resulting
real is unique, so the full table is made by Separation, even in ZF.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Digits / issue30Digits_m (w H i z) in M using I, Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(z,w,w) ∧
    ∀ n x r J W V, Issue30Slice(H,n,x,r,J,W,V) →
     ∀ v, entry_sat_l(i,v,V) → Formula.satisfies_isRestriction_iff(v,z,n)⟫

section
variable {w L S H A : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
  (C : Issue30Column Z w S H) (acts : Issue30Acts (M:=M) w H A)
include hw C acts

theorem issue30_slot_above {i j : M.Domain} (ia : M.mem i A) (jw : M.mem j w) :
    ∃ n x r J W V v, Issue30Slice (M:=M) H n x r J W V ∧ M.mem j n ∧ Entry_d M i v V := by
  obtain ⟨n,x,r,J,W,V,row,ni,nj,_⟩ := issue30_three Z hw C (acts.bound _ ia) jw jw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dv,_⟩ := issue30_slice_info Z C row
  obtain ⟨v,iv⟩ := (dv i).mp ((acts.law _ _ _ _ _ _ row i).mpr ⟨ni,ia⟩)
  exact ⟨n,x,r,J,W,V,v,row,nj,iv⟩

theorem issue30_digits_unique {i z y : M.Domain} (ia : M.mem i A)
    (lz : Issue30Digits Z w H i z) (ry : Issue30Digits Z w H i y) : z = y := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 lz.1.1.1 ry.1.1.1
  intro j d
  have same (jw : M.mem j w) : Entry_d M j d z ↔ Entry_d M j d y := by
    obtain ⟨n,x,r,J,W,V,v,row,nj,iv⟩ := issue30_slot_above Z hw C acts ia jw
    have ez := (lz.2 _ _ _ _ _ _ row _ iv).2 j d
    have ey := (ry.2 _ _ _ _ _ _ row _ iv).2 j d
    exact ⟨fun h => (ey.mp (ez.mpr ⟨nj,h⟩)).2,fun h => (ez.mp (ey.mpr ⟨nj,h⟩)).2⟩
  exact ⟨fun h => (same (lz.1.input_mem_of_pairMember h)).mp h,
         fun h => (same (ry.1.input_mem_of_pairMember h)).mpr h⟩

include space in
theorem issue30_digits_exist {i : M.Domain} (ia : M.mem i A) : ∃ z, Issue30Digits Z w H i z := by
  obtainₛ B, un := ⟪w ∪ L⟫
  obtainₛ G, _rel, read := ⟪n, v ∈ B | ∃ x r J W V, Issue30Slice(H,n,x,r,J,W,V) ∧
    entry_sat_l(i,v,V)⟫ using I
  have eq (n v) : Entry_d M n v G ↔ ∃ x r J W V, Issue30Slice (M:=M) H n x r J W V ∧
      Entry_d M i v V := by
    refine ⟨fun nv => ((read n v).mp nv).2.2,fun data => (read n v).mpr ?_⟩
    obtain ⟨x,r,J,W,V,row,iv⟩ := data
    obtain ⟨nw,_,_,_,_,_,_,_,_,_,_,_,_,label⟩ := issue30_slice_info Z C row
    exact ⟨(un _).mpr (.inl nw),(un _).mpr (.inr ((space v).mpr ⟨n,nw,label i v iv⟩)),
      x,r,J,W,V,row,iv⟩
  have words : Issue30Words Z w G := by
    constructor
    · intro n v nv
      obtain ⟨_,_,_,_,_,row,iv⟩ := (eq n v).mp nv
      obtain ⟨nw,_,_,_,_,_,_,_,_,_,_,_,_,label⟩ := issue30_slice_info Z C row
      exact ⟨nw,label i v iv⟩
    · intro j jw
      obtain ⟨n,x,r,J,W,V,v,row,nj,iv⟩ := issue30_slot_above Z hw C acts ia jw
      exact ⟨n,v,nj,(eq n v).mpr ⟨x,r,J,W,V,row,iv⟩⟩
    · intro n v m u nv mu sub
      obtain ⟨_,_,_,_,_,left,iv⟩ := (eq _ _).mp nv
      obtain ⟨_,_,_,_,_,right,iu⟩ := (eq _ _).mp mu
      obtain ⟨_,_,_,_,_,bound,_,_,_,_,_,_,dv,_⟩ := issue30_slice_info Z C left
      exact (issue30_slice_extend Z C left right sub).2.2.2.2 i
        (bound i ((dv i).mpr ⟨v,iv⟩)) v u iv iu
  obtain ⟨z,fz,res⟩ := issue30_glue_words Z hw words
  exact ⟨z,fz,fun n x r J W V row v iv => res n v ((eq _ _).mpr ⟨x,r,J,W,V,row,iv⟩)⟩

include space in
theorem issue30_table :
    ∃ F, Structure.IsSetFunction I F ∧ Structure.IsDomainOf I A F ∧
      ∀ i z, Entry_d M i z F → Issue30Digits Z w H i z := by
  obtain ⟨P,ps⟩ := ZF.exists_functionSpace Z I w w
  obtainₛ (point) F, fn, read := ⟪i ∈ A ↦ z ∈ P | Issue30Digits(w,H,i,z)⟫ using I
  case value =>
    intro i ia
    obtain ⟨z,hz⟩ := issue30_digits_exist Z hw space C acts ia
    exact ⟨z,(ps z).mpr hz.1,hz,fun _ hy => issue30_digits_unique Z hw C acts ia hz hy⟩
  exact ⟨F,fn.1,fn.2.1,fun i z iz => ((read i z).mp iz).2⟩
end

#print axioms issue30_digits_unique
#print axioms issue30_table
end UltimateL.Intro.WeakCollapse
