import UltimateL_WoodinGHDiagonalReply
import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree

/-! Build the finite deadline output set in the original model and extend
the actual old representative word. Duplicate quotient addresses are
skipped, and the old graph is preserved literally. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSliceDeadlineJob / ghSliceDeadlineJob_m (w n Old Ar p) in M :=
  ⟪∃ k ∈ n, ∃ j ∈ w, ∃ t, kpair0_sat_l(p,k,t) ∧
    rd_entry0_sat_l(k,j,Ar) ∧ Fn0_d(j,Old,t)⟫

set_predicate GhSliceDeadlineValue / ghSliceDeadlineValue_m (Ops p a) in M :=
  ⟪∃ k t O, kpair0_sat_l(p,k,t) ∧ rd_entry0_sat_l(k,O,Ops) ∧ rd_entry0_sat_l(t,a,O)⟫

include Z in
theorem gh_slice_finite_range {w n X F : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (ff : Fn0_d n X F) :
    ∃ Y, Finite_d J w Y ∧ ∀ y, M.mem y Y ↔ M.mem y X ∧ ∃ i, M.mem i n ∧ Rd_entry_d i y F := by
  obtainₛ Y,read := ⟪y ∈ X | ∃ i ∈ n, rd_entry0_sat_l(i,y,F)⟫
  let f := fn0_function_l K ff
  have to : M.IsSetFunctionFromTo J F n Y := by
    refine ⟨f.1,f.2.1,fun i in' => ?_⟩
    obtain ⟨y,yx,iy⟩ := f.2.2 i in'
    exact ⟨y,(read y).mpr ⟨yx,i,in',iy⟩,iy⟩
  have fin : Finite_d J w n := ⟨n,nw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
  exact ⟨Y,ZF.finite_image_l J Z hw fin to (fun y yy => ((read y).mp yy).2),read⟩

include Z in
theorem gh_slice_deadline_jobs {w n Old Ar : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (old : Finite_d J w Old) (af : Fn0_d n w Ar) :
    ∃ Tasks, Finite_d J w Tasks ∧
      ∀ p, M.mem p Tasks ↔ GhSliceDeadlineJob (M:=M) w n Old Ar p := by
  obtain ⟨A,afin,ar⟩ := gh_slice_finite_range Z hw nw af
  obtain ⟨b,bw,ab⟩ := ZF.finite_nat_bound_l J Z hw afin (fun j ja => ((ar j).mp ja).1)
  obtainₛ Q,qp := ⟪b × Old⟫ using J
  obtainₛ P,pow := ⟪𝒫(Q)⟫
  obtainₛ V,vp := ⟪n × P⟫ using J
  have nf : Finite_d J w n := ⟨n,nw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
  have bf : Finite_d J w b := ⟨b,bw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
  have vf := ZF.finite_product_l J Z hw nf
    (ZF.finite_power_l Z J hw (ZF.finite_product_l J Z hw bf old qp) pow) vp
  obtainₛ Jb,read := ⟪p ∈ V | GhSliceDeadlineJob(w,n,Old,Ar,p)⟫
  refine ⟨Jb,ZF.finite_subset_l J Z vf (fun p pJ => ((read p).mp pJ).1),
    fun p => (read p).trans ⟨And.right,?_⟩⟩
  rintro ⟨k,kn,j,jw,t,pr,kj,tf⟩
  have jb := ab j ((ar j).mpr ⟨jw,k,kn,kj⟩)
  have tq : M.MemberSubset t Q := by
    intro e et
    obtain ⟨i,ij,x,xOld,ei⟩ := tf.1 e et
    exact (qp e).mpr ⟨i,((hw.isOrdinal K).mem bw).transitive j jb i ij,x,xOld,ei⟩
  exact ⟨(vp p).mpr ⟨k,kn,t,(pow t).mpr tq,pr⟩,k,kn,j,jw,t,pr,kj,tf⟩

include Z in
/-- The literal range of the operation rows on every correctly sized
tuple over the old address set, including tuples of arity zero. -/
theorem gh_slice_deadline_outputs {w n Old Ar Ops X : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (old : Finite_d J w Old) (af : Fn0_d n w Ar)
    (op : M.IsSetFunction J Ops)
    (single : ∀ k O, Rd_entry_d k O Ops → M.IsSetFunction J O)
    (total : ∀ k, M.mem k n → ∀ j, M.mem j w → Rd_entry_d k j Ar →
      ∀ t, Fn0_d j Old t → ∃ O a, Rd_entry_d k O Ops ∧ Rd_entry_d t a O ∧ M.mem a X) :
    ∃ O, Finite_d J w O ∧
      ∀ a, M.mem a O ↔ M.mem a X ∧ ∃ p, GhSliceDeadlineJob (M:=M) w n Old Ar p ∧
        GhSliceDeadlineValue (M:=M) Ops p a := by
  obtain ⟨Tasks,tfin,task⟩ := gh_slice_deadline_jobs Z hw nw old af
  obtainₛ O,read := ⟪a ∈ X | ∃ p ∈ Tasks, GhSliceDeadlineValue(Ops,p,a)⟫
  obtainₛ (point) F,fn,table := ⟪p ∈ Tasks ↦ a ∈ O | GhSliceDeadlineValue(Ops,p,a)⟫ using J
  case value =>
    intro p pt
    obtain ⟨k,kn,j,jw,t,pkt,kj,tf⟩ := (task p).mp pt
    obtain ⟨P,a,kp,ta,ax⟩ := total k kn j jw kj t tf
    have pa : GhSliceDeadlineValue (M:=M) Ops p a := ⟨k,t,P,pkt,kp,ta⟩
    refine ⟨a,(read a).mpr ⟨ax,p,pt,pa⟩,pa,?_⟩
    rintro b ⟨k',t',Q,pkt',kQ,tb⟩
    obtain ⟨rfl,rfl⟩ := J.injective pkt pkt'
    have eq := op.2 k P Q kp kQ
    subst Q
    exact (single k P kp).2 t a b ta tb
  have onto : M.IsSetSurjectiveOnto J F Tasks O := by
    intro a ao
    obtain ⟨_,p,pt,pa⟩ := (read a).mp ao
    exact ⟨p,pt,(table p a).mpr ⟨pt,pa⟩⟩
  refine ⟨O,ZF.finite_image_l J Z hw tfin fn onto,fun a => (read a).trans ?_⟩
  exact and_congr_right (fun _ => exists_congr (fun p => and_congr_left' (task p)))

set_predicate GhSliceDistinctWord / ghSliceDistinctWord_m (F q) in M :=
  ⟪∀ i j f g a, rd_entry0_sat_l(i,f,F) → rd_entry0_sat_l(j,g,F) →
    rd_entry0_sat_l(f,a,q) → rd_entry0_sat_l(g,a,q) →
    Formula.satisfies_extensionalEq_iff_eq(i,j)⟫

set_predicate GhSliceCoverWord / ghSliceCoverWord_m (m F q a) in M :=
  ⟪∃ i ∈ m, ∃ f, rd_entry0_sat_l(i,f,F) ∧ rd_entry0_sat_l(f,a,q)⟫

private set_predicate GhSliceExtendWord / ghSliceExtendWord_m (w H X q m₀ F₀ O) in M :=
  ⟪O ⊆ X → ∃ m ∈ w, ∃ F, Fn0_d(m,H,F) ∧ m₀ ⊆ m ∧ F₀ ⊆ F ∧
    GhSliceDistinctWord(F,q) ∧ ∀ a ∈ O, GhSliceCoverWord(m,F,q,a)⟫

include Z in
theorem gh_slice_extend_word {w H X q m₀ F₀ O : M.Domain}
    (hw : M.IsOmega w) (m₀w : M.mem m₀ w) (f₀ : Fn0_d m₀ H F₀)
    (qf : M.IsSetFunctionFromTo J q H X) (onto : M.IsSetSurjectiveOnto J q H X)
    (distinct : GhSliceDistinctWord (M:=M) F₀ q)
    (ofin : Finite_d J w O) (ox : M.MemberSubset O X) :
    ∃ m F, M.mem m w ∧ Fn0_d m H F ∧ M.MemberSubset m₀ m ∧ M.MemberSubset F₀ F ∧
      GhSliceDistinctWord (M:=M) F q ∧ ∀ a, M.mem a O → GhSliceCoverWord (M:=M) m F q a := by
  let ρ : Env M 6 := ⟨fun i => [w,H,X,q,m₀,F₀].get i,fun _ => w⟩
  let φ : UnarySchema 6 := ⟨closedₛ ghSliceExtendWord_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) .newest⟩
  have sat Y : φ.denote ρ Y ↔ GhSliceExtendWord (M:=M) w H X q m₀ F₀ Y := by
    simp only [φ,schema_eval,ghSliceExtendWord_sat_l Z.1]
    rfl
  have longer := (sat O).mp (ZF.finite_ind_l J Z hw φ ρ ?_ ?_ O ofin)
  · obtain ⟨m,mw,F,ff,ms,fs,di,cov⟩ := longer ox
    exact ⟨m,F,mw,ff,ms,fs,di,cov⟩
  · intro E empty
    exact (sat E).mpr (fun _ => ⟨m₀,m₀w,F₀,f₀,fun _ h => h,fun _ h => h,distinct,
      fun a ae => (empty a ae).elim⟩)
  · intro Y a B _ ih insert
    apply (sat B).mpr
    intro bx
    have yx : M.MemberSubset Y X := fun b by' => bx b ((insert b).mpr (.inl by'))
    have ax := bx a ((insert a).mpr (.inr rfl))
    obtain ⟨m,mw,F,ff,len,sub,di,cov⟩ := (sat Y).mp ih yx
    by_cases seen : GhSliceCoverWord (M:=M) m F q a
    · exact ⟨m,mw,F,ff,len,sub,di,fun b bb => ((insert b).mp bb).elim (cov b)
        (fun e => e.symm ▸ seen)⟩
    · obtain ⟨v,vh,va⟩ := onto a ax
      obtain ⟨s,succ,sw⟩ := hw.1.2 m mw
      obtain ⟨G,gf,append⟩ := Combinatorics.tr_append_l J K ((hw.isOrdinal K).mem mw) succ
        (fn0_function_l K ff) vh
      have old : M.MemberSubset F G := by
        intro p pf
        obtain ⟨i,x,px⟩ := (fn0_function_l K ff).1.1 p pf
        obtain ⟨r,rx,rg⟩ := (append i x).mpr (.inl ⟨p,px,pf⟩)
        exact J.unique rx px ▸ rg
      have left : M.MemberSubset m s := fun i im => (succ i).mpr (.inl im)
      refine ⟨s,sw,G,fn0_of_function_l K gf,fun i ii => left i (len i ii),
        fun p pp => old p (sub p pp),?_,?_⟩
      · intro i j f g b if' jg fb gb
        rcases (append i f).mp if' with fo|⟨ie,fe⟩
        · rcases (append j g).mp jg with go|⟨_,ge⟩
          · exact di i j f g b fo go fb gb
          · exact (seen ⟨i,(ff.bound_l fo).1,f,fo,(qf.1.2 v b a (ge ▸ gb) va) ▸ fb⟩).elim
        · rcases (append j g).mp jg with go|⟨je,_⟩
          · exact (seen ⟨j,(ff.bound_l go).1,g,go,(qf.1.2 v b a (fe ▸ fb) va) ▸ gb⟩).elim
          · exact ie.trans je.symm
      · intro b bb
        rcases (insert b).mp bb with by'|rfl
        · obtain ⟨i,im,f,if',fb⟩ := cov b by'
          exact ⟨i,left i im,f,(append i f).mpr (.inl if'),fb⟩
        · exact ⟨m,succ.predecessor_mem,v,(append m v).mpr (.inr ⟨rfl,rfl⟩),va⟩

#print axioms gh_slice_deadline_outputs
#print axioms gh_slice_extend_word
end UltimateL.Intro.RankMarker
