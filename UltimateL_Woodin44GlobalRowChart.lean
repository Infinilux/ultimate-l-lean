import UltimateL_Woodin44PrefixRowChart
/-! Local ordinal compression of the distinct negative height functions at
one real prefix. No cardinal bound or choice of a wellordering of reals.
The order on classes is the order of their least original node codes. -/
namespace UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate SameColumn / sameColumn_m (j c i k) in M :=
  ⟪∃ h t s, rd_entry0_sat_l(h,i,j) ∧ rd_entry0_sat_l(t,k,j) ∧ rd_entry0_sat_l(h,s,c) ∧ rd_entry0_sat_l(t,s,c)⟫

include Z in
theorem all_prefix_chart {U Dom Rows j T κ Col Digit : M.Domain} (ok : M.IsOrdinal κ)
    (us : M.MemberSubset U Dom) (ij : M.IsSetInjectionFromTo I j Dom κ)
    (tf : M.IsSetFunctionFromTo I T Dom Rows) (cf : M.IsSetFunctionFromTo I Col Dom Digit)
    (tag : ∀ h t v a b, Rd_entry_d h v T → Rd_entry_d t v T → Rd_entry_d h a Col → Rd_entry_d t b Col → a=b) :
    ∃ V D θ F Lab, M.MemberSubset V κ ∧
      (∀ c, M.mem c V ↔ ∃ L, First (M:=M) U j T L c) ∧
      (∀ a b, Rd_entry_d a b D ↔ M.mem a V ∧ M.mem b V ∧ (M.mem a b ∧ SameColumn (M:=M) j Col a b)) ∧
      Wr_d I V D F ∧ M.IsOrdinal θ ∧ M.IsSetFunctionFromTo I F V θ ∧
      M.IsSetFunctionFromTo I Lab U θ ∧ M.IsSetSurjectiveOnto I Lab U θ ∧
      (∀ h a, Rd_entry_d h a Lab ↔ M.mem h U ∧ NodeLabel (M:=M) U j T F h a) ∧
      (∀ h t a b L L' s, Rd_entry_d h s Col → Rd_entry_d t s Col → Rd_entry_d h a Lab → Rd_entry_d t b Lab →
        Rd_entry_d h L T → Rd_entry_d t L' T → (a=b ↔ L=L')) := by
  have ck {L c} (p : Seen (M:=M) U j T L c) : M.mem c κ := by
    obtain ⟨_,_,hc,_⟩ := p
    exact ij.1.output_mem_of_pairMember hc
  have existsMin {L c} (p : Seen (M:=M) U j T L c) : ∃ b, First (M:=M) U j T L b := by
    obtainₛ A,aa := ⟪b ∈ κ | Seen(U,j,T,L,b)⟫
    obtain ⟨b,ba,least⟩ := KP.mem_minimal_exists_d K ⟨c,(aa c).mpr ⟨ck p,p⟩⟩
    exact ⟨b,((aa b).mp ba).2,fun i ib h => least i ((aa i).mpr ⟨ck h,h⟩) ib⟩
  have one {L c d} (f : First (M:=M) U j T L c) (g : First (M:=M) U j T L d) : c=d := by
    rcases ok.compare_eq_l Z.1 (ck f.1) (ck g.1) with eq|lt|gt
    · exact eq
    · exact (g.2 c lt f.1).elim
    · exact (f.2 d gt g.1).elim
  have decode {L L' c} (f : Seen (M:=M) U j T L c) (g : Seen (M:=M) U j T L' c) : L=L' := by
    obtain ⟨h,_,hc,hL⟩ := f
    obtain ⟨h',_,hc',hL'⟩ := g
    obtain rfl := ij.2 h h' c hc hc'
    exact tf.1.2 _ _ _ hL hL'
  obtainₛ V,vc := ⟪c ∈ κ | ∃ L, First(U,j,T,L,c)⟫
  have idx c : M.mem c V ↔ ∃ L, First (M:=M) U j T L c :=
    (vc c).trans ⟨And.right,fun ⟨L,h⟩ => ⟨ck h.1,L,h⟩⟩
  obtainₛ D,rel,edge := ⟪a, b ∈ V | a ∈ b ∧ SameColumn(j,Col,a,b)⟫ using I
  have wf : Wf_rel_d V D := by
    intro A sub ne
    obtain ⟨b,ba,least⟩ := KP.mem_minimal_exists_d K ne
    exact ⟨b,ba,fun a aa ab => least a aa ((edge a b).mp ab).2.2.1⟩
  obtain ⟨θ,F,o,ff,onto,rk⟩ := wr_exists_l I Z wf
  have strict {i k a b} (ia : Rd_entry_d i a F) (jb : Rd_entry_d k b F) (lt : M.mem i k) (cg : SameColumn (M:=M) j Col i k) : M.mem a b :=
    ((rk.2.2 k b jb).2 a).mpr ⟨i,a,ff.input_mem_of_pairMember ia,(edge i k).mpr
      ⟨ff.input_mem_of_pairMember ia,ff.input_mem_of_pairMember jb,lt,cg⟩,ia,.inl rfl⟩
  have colinj {i k a} (ia : Rd_entry_d i a F) (ka : Rd_entry_d k a F) (cg : SameColumn (M:=M) j Col i k) : i=k := by
    obtain ⟨h,t,s,hi,tk,hs,ts⟩ := cg
    rcases ok.compare_eq_l Z.1 ((vc i).mp (ff.input_mem_of_pairMember ia)).1
        ((vc k).mp (ff.input_mem_of_pairMember ka)).1 with eq|lt|gt
    · exact eq
    · exact (KP.mem_irrefl_d K _ (strict ia ka lt ⟨h,t,s,hi,tk,hs,ts⟩)).elim
    · exact (KP.mem_irrefl_d K _ (strict ka ia gt ⟨t,h,s,tk,hi,ts,hs⟩)).elim
  have uniq {h a b} (g : NodeLabel (M:=M) U j T F h a) (k : NodeLabel (M:=M) U j T F h b) : a=b := by
    obtain ⟨L,c,hL,hc,ca⟩ := g
    obtain ⟨L',c',hL',hc',cb⟩ := k
    obtain rfl := tf.1.2 _ _ _ hL hL'
    obtain rfl := one hc hc'
    exact ff.1.2 _ _ _ ca cb
  have total h (hu : M.mem h U) : ∃ a, M.mem a θ ∧ NodeLabel (M:=M) U j T F h a := by
    obtain ⟨L,_,hL⟩ := tf.2.2 h (us h hu)
    obtain ⟨c,_,hc⟩ := ij.1.2.2 h (us h hu)
    obtain ⟨d,md⟩ := existsMin (L:=L) (c:=c) ⟨h,hu,hc,hL⟩
    obtain ⟨a,aθ,da⟩ := ff.2.2 d ((idx d).mpr ⟨L,md⟩)
    exact ⟨a,aθ,L,d,hL,md,da⟩
  obtainₛ (point) Lab,fn,read := ⟪h ∈ U ↦ a ∈ θ | NodeLabel(U,j,T,F,h,a)⟫ using I
  case bound => intro h hu a v; obtain ⟨_,_,_,_,ca⟩ := v; exact ff.output_mem_of_pairMember ca
  have labels h a : Rd_entry_d h a Lab ↔ M.mem h U ∧ NodeLabel (M:=M) U j T F h a :=
    read h a
  refine ⟨V,D,θ,F,Lab,fun c h => ((vc c).mp h).1,idx,edge,rk,o,ff,fn,?_,labels,?_⟩
  · intro a ha
    obtain ⟨c,hc,ca⟩ := onto a ha
    obtain ⟨L,first⟩ := (idx c).mp hc
    obtain ⟨h,hu,_,hL⟩ := first.1
    exact ⟨h,hu,(labels h a).mpr ⟨hu,L,c,hL,first,ca⟩⟩
  · intro h t a b L L' s hs ts ha tb hL tL
    obtain ⟨_,_,c,hL',lc,ca⟩ := (labels h a).mp ha
    obtain ⟨_,_,d,tL',ld,db⟩ := (labels t b).mp tb
    obtain rfl := tf.1.2 _ _ _ hL' hL
    obtain rfl := tf.1.2 _ _ _ tL' tL
    constructor
    · rintro rfl
      obtain ⟨u,uu,uc,uL⟩ := lc.1
      obtain ⟨v,vu,vd,vL⟩ := ld.1
      obtain ⟨s₁,_,u₁⟩ := cf.2.2 u (us u uu)
      obtain ⟨s₂,_,v₂⟩ := cf.2.2 v (us v vu)
      have same₁ := tag u h _ s₁ s uL hL u₁ hs
      have same₂ := tag v t _ s₂ s vL tL v₂ ts
      obtain rfl := colinj ca db ⟨u,v,s,uc,vd,same₁ ▸ u₁,same₂ ▸ v₂⟩
      exact decode lc.1 ld.1
    · rintro rfl
      obtain rfl := one lc ld
      exact ff.1.2 _ _ _ ca db

#print axioms all_prefix_chart
end UltimateL.Woodin44.SectionProfiles
