import UltimateL_WoodinGHMartinNestedRange
/-! Martin--Steel Claim 3: paste the actual labels of the earlier reply
along its single safe embedding and retain the opponent's labels
elsewhere. The preserved common stem is the larger stem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e k l D D' Q F π σ φ τ : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I) (enum : M.IsSetBijectionFromTo J e I w)
    (data : GhMSNestedMap Z w R I e k l D D' Q F π)

set_predicate GhMSNestedWord / ghMSNestedWord_m (w π s t) in M :=
  ⟪∃ n ∈ w, Fn0_d(n,w,s) ∧ Fn0_d(n,w,t) ∧
    ∃ x y, rd_entry0_sat_l(x,y,π) ∧ s ⊆ x ∧ t ⊆ y⟫

set_predicate GhMSProjectionLabel / ghMSProjectionLabel_m (w π e σ φ t d) in M :=
  ⟪(∃ s, GhMSNestedWord(w,π,s,t) ∧ GhMSLabel(e,φ,s,d)) ∨
    ((¬ ∃ s, GhMSNestedWord(w,π,s,t)) ∧ GhMSLabel(e,σ,t,d))⟫

include Z in
private theorem agreement_of_prefix {n s x y : M.Domain} (sf : Fn0_d n w s)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (sx : M.MemberSubset s x) (sy : M.MemberSubset s y) :
    GhMartinAgree (M:=M) n x y := by
  have sx' := (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx
  have sy' := (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K yf).1).mpr sy
  exact fun i hi b => ((sx'.2 i b).trans (and_iff_right hi)).symm.trans ((sy'.2 i b).trans (and_iff_right hi))

include Z in
private theorem same_word {n s t x y : M.Domain} (sf : Fn0_d n w s) (tf : Fn0_d n w t)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (sx : M.MemberSubset s x) (ty : M.MemberSubset t y)
    (ag : GhMartinAgree (M:=M) n x y) : s=t := by
  have sx' := (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx
  have ty' := (ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K yf).1).mpr ty
  exact (fn0_function_l K sf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K tf).1.1 (fun i b =>
    (sx'.2 i b).trans ((and_congr_right (fun hi => ag i hi b)).trans (ty'.2 i b).symm))

include real data in
theorem gh_martin_nested_word_injective {s s' t : M.Domain}
    (one : GhMSNestedWord (M:=M) w π s t) (two : GhMSNestedWord (M:=M) w π s' t) : s=s' := by
  obtain ⟨n,nw,sf,tf,x,y,xy,sx,ty⟩ := one
  obtain ⟨m,_,s'f,tf',x',y',x'y',s'x',ty'⟩ := two
  obtain rfl := tf.domain_eq_l Z.1 tf'
  obtain ⟨xr,yr,p⟩ := (data.read x y).mp xy
  obtain ⟨xr',yr',p'⟩ := (data.read x' y').mp x'y'
  have fn {v} (vr : M.mem v R) := fn0_of_function_l K ((real.2 v).mp vr)
  have same := agreement_of_prefix Z tf (fn yr) (fn yr') ty ty'
  exact same_word Z sf s'f (fn xr) (fn xr') sx s'x' (gh_martin_nested_inverse_lipschitz Z real.1
    data.table data.rows nw (fn xr) (fn xr') (fn yr) (fn yr') same p p')

include real data in
private theorem fixed_word {s t : M.Domain} (one : GhMSNestedWord (M:=M) w π s t)
    (td : M.mem t D') : s=t ∧ M.mem t D := by
  obtain ⟨n,nw,sf,tf,x,y,xy,sx,ty⟩ := one
  obtain ⟨xr,yr,p⟩ := (data.read x y).mp xy
  have ⟨tD,tx⟩ := gh_martin_nested_fixed_word Z real.1 data.newClosed
    (fn0_of_function_l K ((real.2 _).mp yr)) tf nw td ty p
  have xf := fn0_of_function_l K ((real.2 _).mp xr)
  exact ⟨same_word Z sf tf xf xf sx tx (fun _ _ _ => Iff.rfl),tD⟩

include Z idx enum in
private theorem label_at {s n a : M.Domain} (sf : Fn0_d n w s) (nw : M.mem n w) (af : Fn0_d w w a) :
    ∃ d, M.mem d w ∧ GhMSLabel (M:=M) e a s d := by
  obtain ⟨i,iw,si⟩ := enum.1.1.2.2 s ((idx s).mpr ⟨n,nw,fn0_function_l K sf⟩)
  obtain ⟨d,dw,id'⟩ := af.2.1 i iw
  exact ⟨d,dw,i,si,id'⟩

include Z enum in
private theorem label_agree {s a b c : M.Domain} (af : Fn0_d w w a)
    (sb : GhMSLabel (M:=M) e a s b) (sc : GhMSLabel (M:=M) e a s c) : b=c := by
  obtain ⟨i,si,ib⟩ := sb
  obtain ⟨j,sj,jc⟩ := sc
  obtain rfl := enum.1.1.1.2 s i j si sj
  exact (fn0_function_l K af).1.2 _ _ _ ib jc

include real idx enum data in
theorem gh_martin_nested_code (sf : Fn0_d w w σ) (pf : Fn0_d w w φ) :
    ∃ τ, Fn0_d w w τ ∧ ∀ t i b, Rd_entry_d t i e →
      (Rd_entry_d i b τ ↔ GhMSProjectionLabel (M:=M) w π e σ φ t b) := by
  have at_t t (ti : M.mem t I) : ∃ d, M.mem d w ∧ GhMSProjectionLabel (M:=M) w π e σ φ t d ∧
      ∀ b, GhMSProjectionLabel (M:=M) w π e σ φ t b → d=b := by
    obtain ⟨n,nw,tw⟩ := (idx t).mp ti
    by_cases hit : ∃ s, GhMSNestedWord (M:=M) w π s t
    · obtain ⟨s,st⟩ := hit
      obtain ⟨m,mw,sw,_⟩ := (show GhMSNestedWord (M:=M) w π s t from st)
      obtain ⟨d,dw,label⟩ := label_at Z idx enum sw mw pf
      refine ⟨d,dw,.inl ⟨s,st,label⟩,?_⟩
      rintro b (⟨s',st',label'⟩|⟨miss,_⟩)
      · obtain rfl := gh_martin_nested_word_injective Z real data st st'
        exact label_agree Z enum pf label label'
      · exact (miss ⟨s,st⟩).elim
    · obtain ⟨d,dw,label⟩ := label_at Z idx enum (fn0_of_function_l K tw) nw sf
      exact ⟨d,dw,.inr ⟨hit,label⟩,fun b h => label_agree Z enum sf label
        ((h.resolve_left (fun ⟨u,ut,_⟩ => hit ⟨u,ut⟩)).2)⟩
  obtainₛ (point) τ,tf,rd := ⟪i ∈ w ↦ b ∈ w | ∃ t ∈ I, rd_entry0_sat_l(t,i,e) ∧
    GhMSProjectionLabel(w,π,e,σ,φ,t,b)⟫ using J
  case value =>
    intro i iw
    obtain ⟨t,ti,tr⟩ := enum.2 i iw
    obtain ⟨b,bw,lb,un⟩ := at_t t ti
    refine ⟨b,bw,⟨t,ti,tr,lb⟩,?_⟩
    rintro d ⟨t',_,tr',ld⟩
    obtain rfl := enum.1.2 t t' i tr tr'
    exact un d ld
  refine ⟨τ,fn0_of_function_l K tf,?_⟩
  intro t i b ti
  refine (rd i b).trans ⟨?_,fun v => ⟨enum.1.1.output_mem_of_pairMember ti,t,enum.1.1.input_mem_of_pairMember ti,ti,v⟩⟩
  rintro ⟨_,t',_,ti',h⟩
  exact (enum.1.2 t' t i ti' ti) ▸ h


include enum data in
private theorem old_label {s b : M.Domain} (same : GhAgree k σ φ) (sd : M.mem s D) :
    GhMSLabel (M:=M) e σ s b ↔ GhMSLabel (M:=M) e φ s b := by
  obtain ⟨_,i,ik,si⟩ := (data.old s).mp sd
  have rep {v} : GhMSLabel (M:=M) e v s b ↔ Rd_entry_d i b v :=
    ⟨fun ⟨j,sj,jb⟩ => (enum.1.1.1.2 s j i sj si) ▸ jb,fun h => ⟨i,si,h⟩⟩
  exact rep.trans ((same i ik b).trans rep.symm)

include real data in
private theorem fresh_prefix {s t y : M.Domain} (one : GhMSNestedWord (M:=M) w π s t)
    (yr : M.mem y R) (ty : M.MemberSubset t y) (outside : ¬∃ x, Rd_entry_d x y π) : s=t ∧ M.mem t D := by
  have found : ∃ v, M.mem v D' ∧ ¬ M.mem v D ∧ M.MemberSubset v y :=
    Classical.byContradiction fun h => outside ((data.cylinder_iff y yr).mpr h)
  obtain ⟨v,vd,vo,vy⟩ := found
  obtain ⟨m,mw,vf⟩ := data.newWords v vd
  obtain ⟨n,nw,sf,tf,x,q,xq,_,tq⟩ := (show GhMSNestedWord (M:=M) w π s t from one)
  have fy := (real.2 y).mp yr
  have vc := (ds_restrict_iff_l J (fn0_function_l K vf) fy.1).mpr vy
  have tc := (ds_restrict_iff_l J (fn0_function_l K tf) fy.1).mpr ty
  rcases (real.1.isOrdinal K).compare_eq_l Z.1 nw mw with eq|nm|mn
  · subst m
    exact fixed_word Z real data one (vc.eq Z.1 tc ▸ vd)
  · exact fixed_word Z real data one (data.newClosed v n t vd nw tf
      (ds_prefix_mono_l J (fn0_function_l K tf) (fn0_function_l K vf).1 tc vc
        (((real.1.isOrdinal K).mem mw).transitive.memberSubset nm)))
  · have vt := ds_prefix_mono_l J (fn0_function_l K vf) (fn0_function_l K tf).1 vc tc
      (((real.1.isOrdinal K).mem nw).transitive.memberSubset mn)
    exact ((data.cylinder_iff q (data.inj.1.output_mem_of_pairMember xq)).mp ⟨x,xq⟩
      ⟨v,vd,vo,fun a av => tq a (vt a av)⟩).elim

include real idx enum data in
/-- The larger strategy stem agrees with the opponent's. The actual
evaluation output is the earlier reply's output at every embedded
input and the opponent's output at every other input. -/
theorem gh_martin_nested_splice (lw : M.mem l w) (sf : Fn0_d w w σ) (pf : Fn0_d w w φ) (same : GhAgree k σ φ) :
    ∃ τ, Fn0_d w w τ ∧ GhAgree l σ τ ∧
      (∀ t i b, Rd_entry_d t i e → (Rd_entry_d i b τ ↔ GhMSProjectionLabel (M:=M) w π e σ φ t b)) ∧
      (∀ p q a c, Rd_entry_d p q π → M.mem a R → M.mem c R →
        GhMSEval (M:=M) w e φ p a → GhMSEval (M:=M) w e τ q c → a=c) ∧
      ∀ q a c, M.mem q R → (¬∃ p, Rd_entry_d p q π) → M.mem a R → M.mem c R →
        GhMSEval (M:=M) w e σ q a → GhMSEval (M:=M) w e τ q c → a=c := by
  obtain ⟨τ,tf,read⟩ := gh_martin_nested_code Z real idx enum data sf pf
  have label {t b} (vT : M.mem t I) (vr : GhMSProjectionLabel (M:=M) w π e σ φ t b) :
      GhMSLabel (M:=M) e τ t b := by
    obtain ⟨j,_,tj⟩ := enum.1.1.2.2 t vT
    exact ⟨j,tj,(read t j b tj).mpr vr⟩
  have same' {t b} (td : M.mem t D) := old_label Z enum data (σ:=σ) (φ:=φ) (b:=b) same td
  refine ⟨τ,tf,?_,read,?_,?_⟩
  · intro i il b
    have iw := real.1.transitive K l lw i il
    obtain ⟨t,ti,tr⟩ := enum.2 i iw
    have td := (data.new t).mpr ⟨ti,i,il,tr⟩
    have lr {v} : GhMSLabel (M:=M) e v t b ↔ Rd_entry_d i b v :=
      ⟨fun ⟨j,tj,jb⟩ => (enum.1.1.1.2 t j i tj tr) ▸ jb,fun h => ⟨i,tr,h⟩⟩
    refine Iff.trans ?_ (read t i b tr).symm
    constructor
    · intro ib
      by_cases hit : ∃ s, GhMSNestedWord (M:=M) w π s t
      · obtain ⟨s,st⟩ := hit
        obtain ⟨rfl,old⟩ := fixed_word Z real data st td
        exact .inl ⟨s,st,(same' old).mp (lr.mpr ib)⟩
      · exact .inr ⟨hit,lr.mpr ib⟩
    · rintro (⟨s,st,lb⟩|⟨_,lb⟩)
      · obtain ⟨rfl,old⟩ := fixed_word Z real data st td
        exact lr.mp ((same' old).mpr lb)
      · exact lr.mp lb
  · intro p q a c pq ar cr ev ev'
    apply gh_martin_eval_from_word_labels Z real idx enum ((real.2 φ).mpr (fn0_function_l K pf))
      (data.inj.1.input_mem_of_pairMember pq) (data.inj.1.output_mem_of_pairMember pq) ar cr ev ev'
    intro n s t nw sw tw sp tq d lab
    exact label ((idx t).mpr ⟨n,nw,fn0_function_l K tw⟩)
      (.inl ⟨s,⟨n,nw,sw,tw,p,q,pq,sp,tq⟩,lab⟩)
  · intro q a c qr out ar cr ev ev'
    apply gh_martin_eval_from_word_labels Z real idx enum ((real.2 σ).mpr (fn0_function_l K sf)) qr qr ar cr ev ev'
    intro n s t nw sw tw sq tq d lab
    obtain rfl := same_word Z sw tw (fn0_of_function_l K ((real.2 q).mp qr)) (fn0_of_function_l K ((real.2 q).mp qr))
      sq tq (fun _ _ _ => Iff.rfl)
    apply label ((idx s).mpr ⟨n,nw,fn0_function_l K sw⟩)
    by_cases existsSrc : ∃ p, GhMSNestedWord (M:=M) w π p s
    · obtain ⟨u,us⟩ := existsSrc
      obtain ⟨rfl,sd⟩ := fresh_prefix Z real data us qr sq out
      exact .inl ⟨u,us,(same' sd).mp lab⟩
    · exact .inr ⟨existsSrc,lab⟩


include real data in
theorem gh_martin_nested_word_address {s t a b : M.Domain} (mono : GhMSNumberMonotone (M:=M) w e)
    (word : GhMSNestedWord (M:=M) w π s t) (sa : Rd_entry_d s a e) (tb : Rd_entry_d t b e) : a=b ∨ M.mem a b := by
  obtain ⟨n,_,sf,tf,x,y,xy,sx,ty⟩ := word
  obtain ⟨xr,yr,k',_,p,_,i,h,d,_,old,ph,id',chg,_⟩ := (data.read x y).mp xy
  obtain ⟨_,_,_,_,_,_,C,C',_,_,_,_,fixed,strict⟩ := data.rows p h ph
  have safe : i=d ∨ M.mem i d := by
    by_cases eq : C=C'
    · exact .inl (fixed eq i d id')
    · exact .inr (strict eq i d id')
  have ex := gh_martin_cut_code.mp old
  obtain ⟨v,vp,vc⟩ := ex.digit
  have ki : Rd_entry_d k' i x := ⟨v,vp,ex.child_prefix v vc⟩
  have kd : Rd_entry_d k' d y := (chg k' d).mpr ⟨ex.kw,.inl ⟨rfl,rfl⟩⟩
  have fx := (real.2 x).mp xr
  have fy := (real.2 y).mp yr
  refine mono n n s t a b sf tf (fun _ => id) ?_ sa tb
  rintro j u v _ ⟨o,ou,os⟩ ⟨p,pv,pt⟩
  have ju : Rd_entry_d j u x := ⟨o,ou,sx o os⟩
  have jv : Rd_entry_d j v y := ⟨p,pv,ty p pt⟩
  by_cases eq : j=k'
  · subst j
    exact fx.1.2 k' i u ki ju ▸ fy.1.2 k' d v kd jv ▸ safe
  · exact .inl (fx.1.2 j u v ju ((((chg j v).mp jv).2).resolve_left (fun z => eq z.1)).2)

include real enum data in
/-- A target digit consults no later source digit, even at an internally
nonstandard index. Thus the code splice is nonexpansive jointly in the
old reply and the newly played opponent code. -/
theorem gh_martin_splice_causal {v r u z j : M.Domain} (mono : GhMSNumberMonotone (M:=M) w e)
    (jw : M.mem j w) (one : GhAgree j σ v) (two : GhAgree j φ r)
    (old : ∀ t i b, Rd_entry_d t i e → (Rd_entry_d i b u ↔ GhMSProjectionLabel (M:=M) w π e σ φ t b))
    (new : ∀ t i b, Rd_entry_d t i e → (Rd_entry_d i b z ↔ GhMSProjectionLabel (M:=M) w π e v r t b)) :
    GhAgree j u z := by
  intro i ij b
  obtain ⟨t,_,ti⟩ := enum.2 i (real.1.transitive K j jw i ij)
  have src {s} (st : GhMSNestedWord (M:=M) w π s t) : GhMSLabel (M:=M) e φ s b ↔ GhMSLabel (M:=M) e r s b := by
    have iv {a} (sa : Rd_entry_d s a e) : M.mem a j := (gh_martin_nested_word_address Z real data mono st sa ti).elim
      (fun eq => eq.symm ▸ ij) (fun ai => ((real.1.isOrdinal K).mem jw).transitive i ij a ai)
    exact exists_congr (fun a => and_congr_right (fun sa => two a (iv sa) b))
  have deflt : GhMSLabel (M:=M) e σ t b ↔ GhMSLabel (M:=M) e v t b := by
    exact exists_congr (fun a => and_congr_right (fun ta => one a ((enum.1.1.1.2 t i a ti ta) ▸ ij) b))
  refine (old t i b ti).trans ((Iff.trans ?_ (new t i b ti).symm))
  exact or_congr (exists_congr (fun s => and_congr_right (fun st => src st))) (and_congr_right (fun _ => deflt))

#print axioms gh_martin_splice_causal

#print axioms gh_martin_nested_splice

#print axioms gh_martin_nested_code
end UltimateL.Intro.RankMarker
