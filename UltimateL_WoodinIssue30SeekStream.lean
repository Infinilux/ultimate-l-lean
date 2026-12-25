import UltimateL_WoodinIssue30Denied
/-!
# Issue 30: cofinality and internal synchronization for the positive test

This time only the first S-column is read. The reference ordering
is a fixed old real relation, not a second projected column.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


structure Issue30SeekTrail (w S L h₀ a b T₀ z₀ X f : M.Domain) : Prop where
  pool : Issue30Pool (M:=M) w S L X
  fn : Structure.IsSetFunctionFromTo I f w X
  step : ∀ i j x y, M.SuccessorOf j i → Entry_d M i x f → Entry_d M j y f →
      Issue30SeekStep (M:=M) h₀ a b T₀ z₀ x y

section
variable {w S L h₀ a b T₀ z₀ X f : M.Domain} (path : Issue30SeekTrail Z w S L h₀ a b T₀ z₀ X f)
include path

theorem issue30_seek_row {i : M.Domain} (iw : M.mem i w) :
    ∃ n t s u v, Issue30At (M:=M) f i n t s u v := by
  obtain ⟨x,hx,ix⟩ := path.fn.2.2 i iw
  obtain ⟨n,_,t,_,s,_,u,_,v,_,p⟩ := (path.pool x).mp hx
  exact ⟨n,t,s,u,v,x,ix,p⟩

theorem issue30_seek_row_info (hw : M.IsOmega w) {i n t s u v : M.Domain}
    (atI : Issue30At (M:=M) f i n t s u v) :
    M.mem n w ∧ M.mem t S ∧ M.mem s S ∧ M.mem u L ∧ M.mem v L ∧
      Issue30Level (M:=M) n t ∧ Issue30Level (M:=M) n s ∧
      Issue30Seek (M:=M) h₀ a b T₀ z₀ n t s u v := by
  obtain ⟨x,ix,px⟩ := atI
  obtain ⟨j,su,jw⟩ := hw.1.2 i (path.fn.input_mem_of_pairMember ix)
  obtain ⟨y,_,jy⟩ := path.fn.2.2 j jw
  obtain ⟨_,nw,_,ts,_,ss,_,ul,_,vl,p⟩ := (path.pool x).mp (path.fn.output_mem_of_pairMember ix)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj p px
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,_,_,_,_,_,cl⟩ := path.step i j x y su ix jy
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj r px
  have cuts := cl
  obtain ⟨_,_,_,ns,h,r',A,R,F,_,left,width,_⟩ := cuts
  exact ⟨nw,ts,ss,ul,vl,⟨h,r',A,R,F,left,width⟩,ns,cl⟩

theorem issue30_seek_row_step {i n t s u v j m r q l k : M.Domain}
    (su : M.SuccessorOf j i) (atI : Issue30At (M:=M) f i n t s u v)
    (atJ : Issue30At (M:=M) f j m r q l k) :
    M.mem n m ∧ M.MemberSubset u l ∧ M.MemberSubset v k ∧
      Issue30Extends (M:=M) n t r ∧ Issue30Extends (M:=M) n s q := by
  obtain ⟨x,ix,px⟩ := atI
  obtain ⟨y,jy,py⟩ := atJ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q',nm,ul,vk,tr,sq,_⟩ := path.step i j x y su ix jy
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj p px
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj q' py
  exact ⟨nm,ul,vk,tr,sq⟩

end

section
variable {w S L h₀ a b T₀ z₀ X f : M.Domain} (hw : M.IsOmega w) (typed : Issue30Typed Z w S)
  (path : Issue30SeekTrail Z w S L h₀ a b T₀ z₀ X f)
include path hw

theorem issue30_seek_row_grows :
    ∀ i, M.mem i w → ∀ n t s u v, Issue30At (M:=M) f i n t s u v → M.MemberSubset i n := by
  apply hw.induction
  · obtainₛ P, p := ⟪i ∈ w | ∀ n t s u v, Issue30At(f,i,n,t,s,u,v) → i ⊆ n⟫
    exact ⟨P,p⟩
  · exact fun e he _ _ _ _ _ _ z hz => (he z hz).elim
  · intro i iw ih j su m r q l k atJ
    obtain ⟨n,t,s,u,v,atI⟩ := issue30_seek_row Z path iw
    have sub := ih n t s u v atI
    have nm := (issue30_seek_row_step Z path su atI atJ).1
    have mw := (issue30_seek_row_info Z path hw atJ).1
    have nw := (issue30_seek_row_info Z path hw atI).1
    have im : M.mem i m := by
      rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 iw nw with eq | lt | gt
      · exact eq.symm ▸ nm
      · exact ((hw.isOrdinal (ZF.modelsKP Z)).mem mw).transitive n nm i lt
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) n (sub n gt)).elim
    intro z hz
    rcases (su z).mp hz with zi | eq
    · exact ((hw.isOrdinal (ZF.modelsKP Z)).mem mw).transitive i im z zi
    · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ im

include typed in
theorem issue30_seek_rows_cohere {i n t s u v : M.Domain} (iw : M.mem i w)
    (atI : Issue30At (M:=M) f i n t s u v) :
    ∀ j, M.mem j w → M.MemberSubset i j → ∀ m r q l k,
      Issue30At (M:=M) f j m r q l k → Issue30Ahead (M:=M) n t s u v m r q l k := by
  obtain ⟨nw,ts,ss,_,_,nt,ns,_⟩ := issue30_seek_row_info Z path hw atI
  have refl {m r q l k} (row : Issue30At (M:=M) f i m r q l k) :
      Issue30Ahead (M:=M) n t s u v m r q l k := by
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_at_unique Z path.fn.1 atI row
    exact ⟨(fun _ h => h),(fun _ h => h),(fun _ h => h),
      issue30_extends_refl Z typed nw ts nt,issue30_extends_refl Z typed nw ss ns⟩
  apply hw.induction
  · obtainₛ P, p := ⟪j ∈ w | i ⊆ j → ∀ m r q l k, Issue30At(f,j,m,r,q,l,k) →
      Issue30Ahead(n,t,s,u,v,m,r,q,l,k)⟫
    exact ⟨P,p⟩
  · intro e he ie m r q l k row
    have eq := Z.1.eq_of_same_members i e (fun z => ⟨ie z,fun hz => (he z hz).elim⟩)
    exact refl (eq.symm ▸ row)
  · intro j jw ih h succI ih' m r q l k row
    by_cases eq : i = h
    · exact refl (eq.symm ▸ row)
    have ij : M.MemberSubset i j := by
      rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 iw jw with same | lt | gt
      · exact same ▸ fun _ h => h
      · exact ((hw.isOrdinal (ZF.modelsKP Z)).mem jw).transitive i lt
      · have hi : M.MemberSubset h i := by
          intro z zh
          rcases (succI z).mp zh with zj | ez
          · exact ((hw.isOrdinal (ZF.modelsKP Z)).mem iw).transitive j gt z zj
          · exact (Z.1.eq_of_same_members _ _ ez).symm ▸ gt
        exact (eq (Z.1.eq_of_same_members _ _ (fun z => ⟨ih' z,hi z⟩))).elim
    obtain ⟨p,c,d',u',v',atJ⟩ := issue30_seek_row Z path jw
    obtain ⟨pw,cs,ds,_,_,pc,pd,_⟩ := issue30_seek_row_info Z path hw atJ
    obtain ⟨np,uu,vv,tc,sd⟩ := ih ij p c d' u' v' atJ
    obtain ⟨pm,ul,vk,cr,dq⟩ := issue30_seek_row_step Z path succI atJ row
    have mw := (issue30_seek_row_info Z path hw row).1
    have sub := ((hw.isOrdinal (ZF.modelsKP Z)).mem mw).transitive p pm
    exact ⟨fun z hz => sub z (np z hz),fun z hz => ul z (uu z hz),fun z hz => vk z (vv z hz),
      issue30_extends_trans Z typed nw pw ts cs nt pc np tc cr,
      issue30_extends_trans Z typed nw pw ss ds ns pd np sd dq⟩

include typed in
theorem issue30_seek_length_order {i n t s u v j m r q l k : M.Domain}
    (iw : M.mem i w) (jw : M.mem j w)
    (atI : Issue30At (M:=M) f i n t s u v) (atJ : Issue30At (M:=M) f j m r q l k)
    (sub : M.MemberSubset n m) : Issue30Ahead (M:=M) n t s u v m r q l k := by
  apply issue30_seek_rows_cohere Z hw typed path iw atI j jw _ _ _ _ _ _ atJ
  rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 iw jw with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact ((hw.isOrdinal (ZF.modelsKP Z)).mem jw).transitive i lt
  · obtain ⟨h,su,hw'⟩ := hw.1.2 j jw
    obtain ⟨p,t',s',u',v',atH⟩ := issue30_seek_row Z path hw'
    have hi : M.MemberSubset h i := by
      intro z zh
      rcases (su z).mp zh with zj | same
      · exact ((hw.isOrdinal (ZF.modelsKP Z)).mem iw).transitive j gt z zj
      · exact (Z.1.eq_of_same_members _ _ same).symm ▸ gt
    have pn := (issue30_seek_rows_cohere Z hw typed path hw' atH i iw hi _ _ _ _ _ atI).1
    have mp := (issue30_seek_row_step Z path su atJ atH).1
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) m (sub m (pn m mp))).elim

theorem issue30_seek_row_above {z : M.Domain} (zw : M.mem z w) :
    ∃ i n t s u v, M.mem i w ∧ M.mem z n ∧ Issue30At (M:=M) f i n t s u v := by
  obtain ⟨i,su,iw⟩ := hw.1.2 z zw
  obtain ⟨n,t,s,u,v,row⟩ := issue30_seek_row Z path iw
  exact ⟨i,n,t,s,u,v,iw,issue30_seek_row_grows Z hw path i iw _ _ _ _ _ row z su.predecessor_mem,row⟩
end

section
variable {w S L h₀ a b T₀ z₀ X f : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
  (typed : Issue30Typed Z w S) (path : Issue30SeekTrail Z w S L h₀ a b T₀ z₀ X f)
include hw typed path

private theorem issue30_seek_first_column :
    ∃ H, Issue30Column Z w S H ∧
      ∀ i n t s u v, Issue30At (M:=M) f i n t s u v → Entry_d M n t H := by
  obtainₛ B, un := ⟪w ∪ S⟫
  obtainₛ H, _rel, read := ⟪n, t ∈ B | ∃ i ∈ w, ∃ s u v, Issue30At(f,i,n,t,s,u,v)⟫ using I
  have hit i n t s u v (row : Issue30At (M:=M) f i n t s u v) : Entry_d M n t H := by
    obtain ⟨nw,z,_⟩ := issue30_seek_row_info Z path hw row
    have iw := path.fn.input_mem_of_pairMember (Classical.choose_spec row).1
    exact (read n t).mpr ⟨(un _).mpr (.inl nw),(un _).mpr (.inr z),i,iw,s,u,v,row⟩
  refine ⟨H,⟨typed,?_,?_,?_⟩,hit⟩
  · intro n t nz
    obtain ⟨_,_,_,_,_,_,_,row⟩ := (read n t).mp nz
    obtain ⟨nw,ts,_,_,_,nt,_⟩ := issue30_seek_row_info Z path hw row
    exact ⟨nw,ts,nt⟩
  · intro z zw
    obtain ⟨i,n,t,s,u,v,_,zn,row⟩ := issue30_seek_row_above Z hw path zw
    exact ⟨n,t,zn,hit _ _ _ _ _ _ row⟩
  · intro n t m r nz my sub
    obtain ⟨_,_,i,iw,_,_,_,left⟩ := (read _ _).mp nz
    obtain ⟨_,_,j,jw,_,_,_,right⟩ := (read _ _).mp my
    exact (issue30_seek_length_order Z hw typed path iw jw left right sub).2.2.2.1

include space in
private theorem issue30_seek_forward_column :
    ∃ H, Issue30Words Z w H ∧
      ∀ i n t s u v, Issue30At (M:=M) f i n t s u v → Entry_d M n u H := by
  obtainₛ B, un := ⟪w ∪ L⟫
  obtainₛ H, _rel, read := ⟪n, u ∈ B | ∃ i ∈ w, ∃ t s v, Issue30At(f,i,n,t,s,u,v)⟫ using I
  have hit i n t s u v (row : Issue30At (M:=M) f i n t s u v) : Entry_d M n u H := by
    obtain ⟨nw,_,_,z,_⟩ := issue30_seek_row_info Z path hw row
    have iw := path.fn.input_mem_of_pairMember (Classical.choose_spec row).1
    exact (read n u).mpr ⟨(un _).mpr (.inl nw),(un _).mpr (.inr z),i,iw,t,s,v,row⟩
  refine ⟨H,⟨?_,?_,?_⟩,hit⟩
  · intro n u nz
    obtain ⟨_,_,_,_,_,_,_,row⟩ := (read n u).mp nz
    obtain ⟨nw,_,_,ul,_,_,_,_,du,_⟩ := issue30_seek_row_info Z path hw row
    obtain ⟨m,_,fn⟩ := (space u).mp ul
    obtain rfl := Structure.IsDomainOf.eq Z.1 fn.2.1 du
    exact ⟨nw,fn⟩
  · intro z zw
    obtain ⟨i,n,t,s,u,v,_,zn,row⟩ := issue30_seek_row_above Z hw path zw
    exact ⟨n,u,zn,hit _ _ _ _ _ _ row⟩
  · intro n u m l nz my sub
    obtain ⟨_,_,i,iw,_,_,_,left⟩ := (read _ _).mp nz
    obtain ⟨_,_,j,jw,_,_,_,right⟩ := (read _ _).mp my
    exact (issue30_seek_length_order Z hw typed path iw jw left right sub).2.1

include space in
private theorem issue30_seek_backward_column :
    ∃ H, Issue30Words Z w H ∧
      ∀ i n t s u v, Issue30At (M:=M) f i n t s u v → Entry_d M n v H := by
  obtainₛ B, un := ⟪w ∪ L⟫
  obtainₛ H, _rel, read := ⟪n, v ∈ B | ∃ i ∈ w, ∃ t s u, Issue30At(f,i,n,t,s,u,v)⟫ using I
  have hit i n t s u v (row : Issue30At (M:=M) f i n t s u v) : Entry_d M n v H := by
    obtain ⟨nw,_,_,_,z,_⟩ := issue30_seek_row_info Z path hw row
    have iw := path.fn.input_mem_of_pairMember (Classical.choose_spec row).1
    exact (read n v).mpr ⟨(un _).mpr (.inl nw),(un _).mpr (.inr z),i,iw,t,s,u,row⟩
  refine ⟨H,⟨?_,?_,?_⟩,hit⟩
  · intro n v nz
    obtain ⟨_,_,_,_,_,_,_,row⟩ := (read n v).mp nz
    obtain ⟨nw,_,_,_,vl,_,_,_,_,dv,_⟩ := issue30_seek_row_info Z path hw row
    obtain ⟨m,_,fn⟩ := (space v).mp vl
    obtain rfl := Structure.IsDomainOf.eq Z.1 fn.2.1 dv
    exact ⟨nw,fn⟩
  · intro z zw
    obtain ⟨i,n,t,s,u,v,_,zn,row⟩ := issue30_seek_row_above Z hw path zw
    exact ⟨n,v,zn,hit _ _ _ _ _ _ row⟩
  · intro n v m k nz my sub
    obtain ⟨_,_,i,iw,_,_,_,left⟩ := (read _ _).mp nz
    obtain ⟨_,_,j,jw,_,_,_,right⟩ := (read _ _).mp my
    exact (issue30_seek_length_order Z hw typed path iw jw left right sub).2.2.1


include space in
theorem issue30_seek_stream (closed : Issue30Closed (M:=M) w S) :
    ∃ g A R F r U V, Structure.IsSetFunctionFromTo I g w w ∧ Issue30Chart Z S w g A R F ∧
      Structure.IsSetFunctionFromTo I U w w ∧ Structure.IsSetFunctionFromTo I V w w ∧
      ∀ i n t s u v, Issue30At (M:=M) f i n t s u v →
        Issue30Node Z g A R F r n t ∧
        Structure.IsRestrictionOf I u U n ∧ Structure.IsRestrictionOf I v V n := by
  obtain ⟨_,one,t1⟩ := issue30_seek_first_column Z hw typed path
  obtain ⟨_,three,t3⟩ := issue30_seek_forward_column Z hw space typed path
  obtain ⟨_,four,t4⟩ := issue30_seek_backward_column Z hw space typed path
  obtain ⟨g,A,R,F,r,fg,cg,cut⟩ := issue30_complete_column Z hw space closed one
  obtain ⟨U,fu,cu⟩ := issue30_glue_words Z hw three
  obtain ⟨V,fv,cv⟩ := issue30_glue_words Z hw four
  exact ⟨g,A,R,F,r,U,V,fg,cg,fu,fv,fun i n t s u v row =>
    ⟨cut _ _ (t1 i n t s u v row),
      cu _ _ (t3 i n t s u v row),cv _ _ (t4 i n t s u v row)⟩⟩
end

#print axioms issue30_seek_row_above
#print axioms issue30_seek_stream
end UltimateL.Intro.WeakCollapse
