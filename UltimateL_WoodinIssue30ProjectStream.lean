import UltimateL_WoodinIssue30CompleteColumn
/-!
# Issue 30: project an internal hypothetical stream

All four relations belong to the ground. They are projections of
one actual stream, so the two charts and the two partial isomorphism
words are synchronized at exactly the same cuts.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


section
variable {w S L a b d X f : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
  (typed : Issue30Typed Z w S) (path : Issue30Trail Z w S L a b d X f)
include hw typed path

private theorem issue30_first_column :
    ∃ H, Issue30Column Z w S H ∧
      ∀ i n t s u v, Issue30At (M:=M) f i n t s u v → Entry_d M n t H := by
  obtainₛ B, un := ⟪w ∪ S⟫
  obtainₛ H, _rel, read := ⟪n, t ∈ B | ∃ i ∈ w, ∃ s u v, Issue30At(f,i,n,t,s,u,v)⟫ using I
  have hit i n t s u v (row : Issue30At (M:=M) f i n t s u v) : Entry_d M n t H := by
    obtain ⟨nw,z,_⟩ := issue30_row_info Z path hw row
    have iw := path.fn.input_mem_of_pairMember (Classical.choose_spec row).1
    exact (read n t).mpr ⟨(un _).mpr (.inl nw),(un _).mpr (.inr z),i,iw,s,u,v,row⟩
  refine ⟨H,⟨typed,?_,?_,?_⟩,hit⟩
  · intro n t nz
    obtain ⟨_,_,_,_,_,_,_,row⟩ := (read n t).mp nz
    obtain ⟨nw,ts,_,_,_,nt,_⟩ := issue30_row_info Z path hw row
    exact ⟨nw,ts,nt⟩
  · intro z zw
    obtain ⟨i,n,t,s,u,v,_,zn,row⟩ := issue30_row_above Z hw path zw
    exact ⟨n,t,zn,hit _ _ _ _ _ _ row⟩
  · intro n t m r nz my sub
    obtain ⟨_,_,i,iw,_,_,_,left⟩ := (read _ _).mp nz
    obtain ⟨_,_,j,jw,_,_,_,right⟩ := (read _ _).mp my
    exact (issue30_length_order Z hw typed path iw jw left right sub).2.2.2.1

private theorem issue30_second_column :
    ∃ H, Issue30Column Z w S H ∧
      ∀ i n t s u v, Issue30At (M:=M) f i n t s u v → Entry_d M n s H := by
  obtainₛ B, un := ⟪w ∪ S⟫
  obtainₛ H, _rel, read := ⟪n, s ∈ B | ∃ i ∈ w, ∃ t u v, Issue30At(f,i,n,t,s,u,v)⟫ using I
  have hit i n t s u v (row : Issue30At (M:=M) f i n t s u v) : Entry_d M n s H := by
    obtain ⟨nw,_,z,_⟩ := issue30_row_info Z path hw row
    have iw := path.fn.input_mem_of_pairMember (Classical.choose_spec row).1
    exact (read n s).mpr ⟨(un _).mpr (.inl nw),(un _).mpr (.inr z),i,iw,t,u,v,row⟩
  refine ⟨H,⟨typed,?_,?_,?_⟩,hit⟩
  · intro n s nz
    obtain ⟨_,_,_,_,_,_,_,row⟩ := (read n s).mp nz
    obtain ⟨nw,_,ss,_,_,_,ns,_⟩ := issue30_row_info Z path hw row
    exact ⟨nw,ss,ns⟩
  · intro z zw
    obtain ⟨i,n,t,s,u,v,_,zn,row⟩ := issue30_row_above Z hw path zw
    exact ⟨n,s,zn,hit _ _ _ _ _ _ row⟩
  · intro n s m q nz my sub
    obtain ⟨_,_,i,iw,_,_,_,left⟩ := (read _ _).mp nz
    obtain ⟨_,_,j,jw,_,_,_,right⟩ := (read _ _).mp my
    exact (issue30_length_order Z hw typed path iw jw left right sub).2.2.2.2

include space in
private theorem issue30_forward_column :
    ∃ H, Issue30Words Z w H ∧
      ∀ i n t s u v, Issue30At (M:=M) f i n t s u v → Entry_d M n u H := by
  obtainₛ B, un := ⟪w ∪ L⟫
  obtainₛ H, _rel, read := ⟪n, u ∈ B | ∃ i ∈ w, ∃ t s v, Issue30At(f,i,n,t,s,u,v)⟫ using I
  have hit i n t s u v (row : Issue30At (M:=M) f i n t s u v) : Entry_d M n u H := by
    obtain ⟨nw,_,_,z,_⟩ := issue30_row_info Z path hw row
    have iw := path.fn.input_mem_of_pairMember (Classical.choose_spec row).1
    exact (read n u).mpr ⟨(un _).mpr (.inl nw),(un _).mpr (.inr z),i,iw,t,s,v,row⟩
  refine ⟨H,⟨?_,?_,?_⟩,hit⟩
  · intro n u nz
    obtain ⟨_,_,_,_,_,_,_,row⟩ := (read n u).mp nz
    obtain ⟨nw,_,_,ul,_,_,_,_,_,_,du,_⟩ := issue30_row_info Z path hw row
    obtain ⟨m,_,fn⟩ := (space u).mp ul
    obtain rfl := Structure.IsDomainOf.eq Z.1 fn.2.1 du
    exact ⟨nw,fn⟩
  · intro z zw
    obtain ⟨i,n,t,s,u,v,_,zn,row⟩ := issue30_row_above Z hw path zw
    exact ⟨n,u,zn,hit _ _ _ _ _ _ row⟩
  · intro n u m l nz my sub
    obtain ⟨_,_,i,iw,_,_,_,left⟩ := (read _ _).mp nz
    obtain ⟨_,_,j,jw,_,_,_,right⟩ := (read _ _).mp my
    exact (issue30_length_order Z hw typed path iw jw left right sub).2.1

include space in
private theorem issue30_backward_column :
    ∃ H, Issue30Words Z w H ∧
      ∀ i n t s u v, Issue30At (M:=M) f i n t s u v → Entry_d M n v H := by
  obtainₛ B, un := ⟪w ∪ L⟫
  obtainₛ H, _rel, read := ⟪n, v ∈ B | ∃ i ∈ w, ∃ t s u, Issue30At(f,i,n,t,s,u,v)⟫ using I
  have hit i n t s u v (row : Issue30At (M:=M) f i n t s u v) : Entry_d M n v H := by
    obtain ⟨nw,_,_,_,z,_⟩ := issue30_row_info Z path hw row
    have iw := path.fn.input_mem_of_pairMember (Classical.choose_spec row).1
    exact (read n v).mpr ⟨(un _).mpr (.inl nw),(un _).mpr (.inr z),i,iw,t,s,u,row⟩
  refine ⟨H,⟨?_,?_,?_⟩,hit⟩
  · intro n v nz
    obtain ⟨_,_,_,_,_,_,_,row⟩ := (read n v).mp nz
    obtain ⟨nw,_,_,_,vl,_,_,_,_,_,_,dv,_⟩ := issue30_row_info Z path hw row
    obtain ⟨m,_,fn⟩ := (space v).mp vl
    obtain rfl := Structure.IsDomainOf.eq Z.1 fn.2.1 dv
    exact ⟨nw,fn⟩
  · intro z zw
    obtain ⟨i,n,t,s,u,v,_,zn,row⟩ := issue30_row_above Z hw path zw
    exact ⟨n,v,zn,hit _ _ _ _ _ _ row⟩
  · intro n v m k nz my sub
    obtain ⟨_,_,i,iw,_,_,_,left⟩ := (read _ _).mp nz
    obtain ⟨_,_,j,jw,_,_,_,right⟩ := (read _ _).mp my
    exact (issue30_length_order Z hw typed path iw jw left right sub).2.2.1

include space in
theorem issue30_project_stream (closed : Issue30Closed (M:=M) w S) :
    ∃ h A R F r g B T D q U V,
      Structure.IsSetFunctionFromTo I h w w ∧ Issue30Chart Z S w h A R F ∧
      Structure.IsSetFunctionFromTo I g w w ∧ Issue30Chart Z S w g B T D ∧
      Structure.IsSetFunctionFromTo I U w w ∧ Structure.IsSetFunctionFromTo I V w w ∧
      ∀ i n t s u v, Issue30At (M:=M) f i n t s u v →
        Issue30Node Z h A R F r n t ∧ Issue30Node Z g B T D q n s ∧
        Structure.IsRestrictionOf I u U n ∧ Structure.IsRestrictionOf I v V n := by
  obtain ⟨_,one,t1⟩ := issue30_first_column Z hw typed path
  obtain ⟨_,two,t2⟩ := issue30_second_column Z hw typed path
  obtain ⟨_,three,t3⟩ := issue30_forward_column Z hw space typed path
  obtain ⟨_,four,t4⟩ := issue30_backward_column Z hw space typed path
  obtain ⟨h,A,R,F,r,fh,ch,cut⟩ := issue30_complete_column Z hw space closed one
  obtain ⟨g,B,T,D,q,fg,cg,cut'⟩ := issue30_complete_column Z hw space closed two
  obtain ⟨U,fu,cu⟩ := issue30_glue_words Z hw three
  obtain ⟨V,fv,cv⟩ := issue30_glue_words Z hw four
  exact ⟨h,A,R,F,r,g,B,T,D,q,U,V,fh,ch,fg,cg,fu,fv,fun i n t s u v row =>
    ⟨cut _ _ (t1 i n t s u v row),cut' _ _ (t2 i n t s u v row),
      cu _ _ (t3 i n t s u v row),cv _ _ (t4 i n t s u v row)⟩⟩
end

#print axioms issue30_project_stream
end UltimateL.Intro.WeakCollapse
