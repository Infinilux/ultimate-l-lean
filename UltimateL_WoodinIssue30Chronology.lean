import UltimateL_WoodinIssue30Plate
/-!
# Issue 30: cofinality and coherence of every old clash stream

Internal ω-induction is used twice: later snapshots agree on all
earlier rows, and the length at index i is at least i. The latter is
not inferred from external cofinality of standard finite stages.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


section
variable {w S L a b d X f : M.Domain} (hw : M.IsOmega w) (typed : Issue30Typed Z w S)
  (path : Issue30Trail Z w S L a b d X f)
include path hw

theorem issue30_row_grows :
    ∀ i, M.mem i w → ∀ n t s u v, Issue30At (M:=M) f i n t s u v → M.MemberSubset i n := by
  apply hw.induction
  · obtainₛ P, p := ⟪i ∈ w | ∀ n t s u v, Issue30At(f,i,n,t,s,u,v) → i ⊆ n⟫
    exact ⟨P,p⟩
  · exact fun e he _ _ _ _ _ _ z hz => (he z hz).elim
  · intro i iw ih j su m r q l k atJ
    obtain ⟨n,t,s,u,v,atI⟩ := issue30_row Z path iw
    have sub := ih n t s u v atI
    have nm := (issue30_row_step Z path su atI atJ).1
    have mw := (issue30_row_info Z path hw atJ).1
    have nw := (issue30_row_info Z path hw atI).1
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
theorem issue30_rows_cohere {i n t s u v : M.Domain} (iw : M.mem i w)
    (atI : Issue30At (M:=M) f i n t s u v) :
    ∀ j, M.mem j w → M.MemberSubset i j → ∀ m r q l k,
      Issue30At (M:=M) f j m r q l k → Issue30Ahead (M:=M) n t s u v m r q l k := by
  obtain ⟨nw,ts,ss,_,_,nt,ns,_⟩ := issue30_row_info Z path hw atI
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
    obtain ⟨p,c,d',u',v',atJ⟩ := issue30_row Z path jw
    obtain ⟨pw,cs,ds,_,_,pc,pd,_⟩ := issue30_row_info Z path hw atJ
    obtain ⟨np,uu,vv,tc,sd⟩ := ih ij p c d' u' v' atJ
    obtain ⟨pm,ul,vk,cr,dq⟩ := issue30_row_step Z path succI atJ row
    have mw := (issue30_row_info Z path hw row).1
    have sub := ((hw.isOrdinal (ZF.modelsKP Z)).mem mw).transitive p pm
    exact ⟨fun z hz => sub z (np z hz),fun z hz => ul z (uu z hz),fun z hz => vk z (vv z hz),
      issue30_extends_trans Z typed nw pw ts cs nt pc np tc cr,
      issue30_extends_trans Z typed nw pw ss ds ns pd np sd dq⟩

include typed in
theorem issue30_length_order {i n t s u v j m r q l k : M.Domain}
    (iw : M.mem i w) (jw : M.mem j w)
    (atI : Issue30At (M:=M) f i n t s u v) (atJ : Issue30At (M:=M) f j m r q l k)
    (sub : M.MemberSubset n m) : Issue30Ahead (M:=M) n t s u v m r q l k := by
  apply issue30_rows_cohere Z hw typed path iw atI j jw _ _ _ _ _ _ atJ
  rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 iw jw with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact ((hw.isOrdinal (ZF.modelsKP Z)).mem jw).transitive i lt
  · obtain ⟨h,su,hw'⟩ := hw.1.2 j jw
    obtain ⟨p,t',s',u',v',atH⟩ := issue30_row Z path hw'
    have hi : M.MemberSubset h i := by
      intro z zh
      rcases (su z).mp zh with zj | same
      · exact ((hw.isOrdinal (ZF.modelsKP Z)).mem iw).transitive j gt z zj
      · exact (Z.1.eq_of_same_members _ _ same).symm ▸ gt
    have pn := (issue30_rows_cohere Z hw typed path hw' atH i iw hi _ _ _ _ _ atI).1
    have mp := (issue30_row_step Z path su atJ atH).1
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) m (sub m (pn m mp))).elim

theorem issue30_row_above {z : M.Domain} (zw : M.mem z w) :
    ∃ i n t s u v, M.mem i w ∧ M.mem z n ∧ Issue30At (M:=M) f i n t s u v := by
  obtain ⟨i,su,iw⟩ := hw.1.2 z zw
  obtain ⟨n,t,s,u,v,row⟩ := issue30_row Z path iw
  exact ⟨i,n,t,s,u,v,iw,issue30_row_grows Z hw path i iw _ _ _ _ _ row z su.predecessor_mem,row⟩
end

/-- Internal cofinal chart fragments. -/
structure Issue30Column (w S H : M.Domain) : Prop where
  typed : Issue30Typed Z w S
  member : ∀ n t, Entry_d M n t H → M.mem n w ∧ M.mem t S ∧ Issue30Level (M:=M) n t
  high : ∀ i, M.mem i w → ∃ n t, M.mem i n ∧ Entry_d M n t H
  grow : ∀ n t m s, Entry_d M n t H → Entry_d M m s H → M.MemberSubset n m →
    Issue30Extends (M:=M) n t s

/-- Internal cofinal finite graph fragments, not necessarily one
row of every length. No domain-countability assumption is used. -/
structure Issue30Words (w H : M.Domain) : Prop where
  member : ∀ n t, Entry_d M n t H → M.mem n w ∧ Structure.IsSetFunctionFromTo I t n w
  high : ∀ i, M.mem i w → ∃ n t, M.mem i n ∧ Entry_d M n t H
  grow : ∀ n t m s, Entry_d M n t H → Entry_d M m s H → M.MemberSubset n m →
    M.MemberSubset t s

#print axioms issue30_row_grows
#print axioms issue30_rows_cohere
#print axioms issue30_length_order
end UltimateL.Intro.WeakCollapse
