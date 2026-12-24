import UltimateL_WoodinGHLarsonSliceWitnesses
import UltimateL_WoodinGHDiagonalSlice

/-! The actual countable operation schedule for retaining a named filter
inside a closed slice. Digit witnesses are nullary operations: no
assumption that the slice contains the digit indices is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhLarsonBinaryResult / ghLarsonBinaryResult_m (o u C t r) in M :=
  ⟪∃ p q a, rd_entry0_sat_l(o,p,t) ∧ rd_entry0_sat_l(u,q,t) ∧
    kpair0_sat_l(a,p,q) ∧ rd_entry0_sat_l(a,r,C)⟫

private set_predicate GhLarsonUnaryResult / ghLarsonUnaryResult_m (o R t r) in M :=
  ⟪∃ p, rd_entry0_sat_l(o,p,t) ∧ rd_entry0_sat_l(p,r,R)⟫

include Z in
private theorem gh_larson_binary_graph {o u v D DD C : M.Domain}
    (ov : M.mem o v) (uv : M.mem u v) (prod : M.IsCartesianProduct J DD D D) (cf : Fn0_d DD D C) :
    ∃ O, M.IsSetFunction J O ∧ ∀ t r, Rd_entry_d t r O ↔
      Fn0_d v D t ∧ GhLarsonBinaryResult (M:=M) o u C t r := by
  obtainₛ S,space := ⟪v ⟶ D⟫ using J
  obtainₛ (point) O,of,read := ⟪t ∈ S ↦ r ∈ D | GhLarsonBinaryResult(o,u,C,t,r)⟫ using J
  case value =>
    intro t ts
    have tf := (space t).mp ts
    obtain ⟨p,pd,op⟩ := tf.2.2 o ov
    obtain ⟨q,qd,uq⟩ := tf.2.2 u uv
    obtain ⟨a,ap⟩ := J.total p q
    obtain ⟨r,rd,ar⟩ := cf.2.1 a ((prod a).mpr ⟨p,pd,q,qd,ap⟩)
    refine ⟨r,rd,⟨p,q,a,op,uq,ap,ar⟩,?_⟩
    rintro s ⟨p',q',a',op',uq',ap',as⟩
    have ep := tf.1.2 o p' p op' op
    have eq := tf.1.2 u q' q uq' uq
    have ea := J.unique (ep ▸ eq ▸ ap') ap
    exact (fn0_function_l K cf).1.2 a r s ar (ea ▸ as)
  exact ⟨O,of.1,fun t r => (read t r).trans (and_congr_left'
    ((space t).trans ⟨fn0_of_function_l K,fn0_function_l K⟩))⟩

include Z in
private theorem gh_larson_unary_graph {o u D R : M.Domain}
    (ou : M.mem o u) (rf : Fn0_d D D R) :
    ∃ O, M.IsSetFunction J O ∧ ∀ t r, Rd_entry_d t r O ↔
      Fn0_d u D t ∧ GhLarsonUnaryResult (M:=M) o R t r := by
  obtainₛ S,space := ⟪u ⟶ D⟫ using J
  obtainₛ (point) O,of,read := ⟪t ∈ S ↦ r ∈ D | GhLarsonUnaryResult(o,R,t,r)⟫ using J
  case value =>
    intro t ts
    have tf := (space t).mp ts
    obtain ⟨p,pd,op⟩ := tf.2.2 o ou
    obtain ⟨r,rd,pr⟩ := rf.2.1 p pd
    refine ⟨r,rd,⟨p,op,pr⟩,?_⟩
    rintro s ⟨q,oq,qs⟩
    exact (fn0_function_l K rf).1.2 p r s pr (tf.1.2 o q p oq op ▸ qs)
  exact ⟨O,of.1,fun t r => (read t r).trans (and_congr_left'
    ((space t).trans ⟨fn0_of_function_l K,fn0_function_l K⟩))⟩

private set_predicate GhLarsonNullary / ghLarsonNullary_m (o r O) in M :=
  ⟪∀ p, p ∈ O ↔ kpair0_sat_l(p,o,r)⟫

include Z in
private theorem gh_larson_nullary_exists (o r : M.Domain) :
    ∃ O, GhLarsonNullary (M:=M) o r O := by
  obtain ⟨p,pr⟩ := J.total o r
  obtainₛ Q,sing := ⟪{p}⟫
  exact ⟨Q,fun a => (sing a).trans ⟨fun e => e.symm ▸ pr,fun ar => J.unique ar pr⟩⟩

include Z in
private theorem gh_larson_nullary_graph {o r O : M.Domain}
    (h : GhLarsonNullary (M:=M) o r O) :
    M.IsSetFunction J O ∧ ∀ t a, Rd_entry_d t a O ↔ t=o ∧ a=r := by
  have rd t a : Rd_entry_d t a O ↔ t=o ∧ a=r := by
    constructor
    · rintro ⟨p,pa,po⟩
      exact J.injective pa ((h p).mp po)
    · rintro ⟨et,ea⟩
      obtain ⟨p,pr⟩ := J.total o r
      exact ⟨p,et.symm ▸ ea.symm ▸ pr,(h p).mpr pr⟩
  exact ⟨⟨fun p po => ⟨o,r,(h p).mp po⟩,
    fun t a b ta tb => ((rd t a).mp ta).2.trans ((rd t b).mp tb).2.symm⟩,rd⟩

private set_predicate GhLarsonDigitOut / ghLarsonDigitOut_m (w h b F n r) in M using J :=
  ⟪(∃ i ∈ w, Formula.satisfies_isOrdinalAddition_iff(n,h,i) ∧ rd_entry0_sat_l(i,r,F)) ∨
    ((¬ ∃ i ∈ w, Formula.satisfies_isOrdinalAddition_iff(n,h,i)) ∧ Formula.satisfies_extensionalEq_iff_eq(r,b))⟫

include Z in
private theorem gh_larson_digit_unique {w h b F n r s D : M.Domain}
    (hw : M.IsOmega w) (hh : M.mem h w) (ff : Fn0_d w D F)
    (a : GhLarsonDigitOut Z w h b F n r) (c : GhLarsonDigitOut Z w h b F n s) : r=s := by
  rcases a with ⟨i,iw,ni,ir⟩|⟨ni,rb⟩ <;> rcases c with ⟨j,jw,nj,js⟩|⟨nj,sb⟩
  · have ij := ZF.ordinalAddition_right_injective Z J (hw.members_areOrdinals K h hh)
      (hw.members_areOrdinals K i iw) (hw.members_areOrdinals K j jw) ni nj
    subst j
    exact (fn0_function_l K ff).1.2 i r s ir js
  · exact (nj ⟨i,iw,ni⟩).elim
  · exact (ni ⟨j,jw,nj⟩).elim
  · exact rb.trans sb.symm

private theorem gh_larson_digit_exists {w h b F n D : M.Domain}
    (bd : M.mem b D) (ff : Fn0_d w D F) :
    ∃ r, M.mem r D ∧ GhLarsonDigitOut Z w h b F n r := by
  by_cases hit : ∃ i, M.mem i w ∧ M.IsOrdinalAddition J n h i
  · obtain ⟨i,iw,ni⟩ := hit
    obtain ⟨r,rd,ir⟩ := ff.2.1 i iw
    exact ⟨r,rd,.inl ⟨i,iw,ni,ir⟩⟩
  · exact ⟨b,bd,.inr ⟨hit,rfl⟩⟩

private set_predicate GhLarsonFilterArity / ghLarsonFilterArity_m (o u v n j) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(n,u) ∧ Formula.satisfies_extensionalEq_iff_eq(j,v)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(n,v) ∧ Formula.satisfies_extensionalEq_iff_eq(j,u)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(n,u) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(n,v) ∧
      Formula.satisfies_extensionalEq_iff_eq(j,o))⟫

private set_predicate GhLarsonFilterRow / ghLarsonFilterRow_m (w o u v h b F C₂ R₁ n O) in M using Z :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(n,u) ∧ Formula.satisfies_extensionalEq_iff_eq(O,C₂)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(n,v) ∧ Formula.satisfies_extensionalEq_iff_eq(O,R₁)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(n,u) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(n,v) ∧
      ∃ r, GhLarsonDigitOut(w,h,b,F,n,r) ∧ GhLarsonNullary(o,r,O))⟫

include Z in
private theorem gh_larson_arity_table {w o u v : M.Domain}
    (ow : M.mem o w) (uw : M.mem u w) (vw : M.mem v w) (uv : u≠v) :
    ∃ Ar, Fn0_d w w Ar ∧ ∀ n j, Rd_entry_d n j Ar ↔ M.mem n w ∧ GhLarsonFilterArity (M:=M) o u v n j := by
  obtainₛ (point) A,af,read := ⟪n ∈ w ↦ j ∈ w | GhLarsonFilterArity(o,u,v,n,j)⟫ using J
  case value =>
    intro n nw
    by_cases hu : n=u
    · refine ⟨v,vw,.inl ⟨hu,rfl⟩,?_⟩
      rintro j (⟨_,eq⟩|⟨hv,_⟩|⟨h',_⟩)
      · exact eq.symm
      · exact (uv (hu.symm.trans hv)).elim
      · exact (h' hu).elim
    · by_cases hv : n=v
      · refine ⟨u,uw,.inr (.inl ⟨hv,rfl⟩),?_⟩
        rintro j (⟨h',_⟩|⟨_,eq⟩|⟨_,h',_⟩)
        · exact (hu h').elim
        · exact eq.symm
        · exact (h' hv).elim
      · refine ⟨o,ow,.inr (.inr ⟨hu,hv,rfl⟩),?_⟩
        rintro j (⟨h',_⟩|⟨h',_⟩|⟨_,_,eq⟩)
        · exact (hu h').elim
        · exact (hv h').elim
        · exact eq.symm
  exact ⟨A,fn0_of_function_l K af,read⟩

include Z in
private theorem gh_larson_operation_table {w o u v h b F C₂ R₁ D : M.Domain}
    (hw : M.IsOmega w) (hh : M.mem h w) (bd : M.mem b D) (ff : Fn0_d w D F) (uv : u≠v) :
    ∃ Ops, M.IsSetFunction J Ops ∧ ∀ n O, Rd_entry_d n O Ops ↔
      M.mem n w ∧ GhLarsonFilterRow Z w o u v h b F C₂ R₁ n O := by
  obtainₛ _U,_ur,Ops,of,read := ⟪n ∈ w ↦ O | GhLarsonFilterRow(w,o,u,v,h,b,F,C₂,R₁,n,O)⟫ using J
  case total =>
    intro n nw
    by_cases hu : n=u
    · exact ⟨C₂,.inl ⟨hu,rfl⟩⟩
    · by_cases hv : n=v
      · exact ⟨R₁,.inr (.inl ⟨hv,rfl⟩)⟩
      · obtain ⟨r,_,dr⟩ := gh_larson_digit_exists Z (n:=n) (h:=h) bd ff
        obtain ⟨O,hr⟩ := gh_larson_nullary_exists Z o r
        exact ⟨O,.inr (.inr ⟨hu,hv,r,dr,hr⟩)⟩
  case unique =>
    rintro n _ O O' (⟨h₁,e₁⟩|⟨h₂,e₂⟩|⟨h₁,h₂,r,dr,hr⟩)
      (⟨k₁,e₁'⟩|⟨k₂,e₂'⟩|⟨k₁,k₂,r',dr',hr'⟩)
    · exact e₁.trans e₁'.symm
    · exact (uv (h₁.symm.trans k₂)).elim
    · exact (k₁ h₁).elim
    · exact (uv (k₁.symm.trans h₂)).elim
    · exact e₂.trans e₂'.symm
    · exact (k₂ h₂).elim
    · exact (h₁ k₁).elim
    · exact (h₂ k₂).elim
    · have er := gh_larson_digit_unique Z hw hh ff dr dr'
      subst r'
      exact Z.1.eq_of_same_members O O' fun p => (hr p).trans (hr' p).symm
  exact ⟨Ops,of.1,read⟩

include Z in
private theorem gh_larson_one_word {o u Y p : M.Domain}
    (empty : ∀ x, ¬ M.mem x o) (so : M.SuccessorOf u o) (py : M.mem p Y) :
    ∃ t, Fn0_d u Y t ∧ Rd_entry_d o p t := by
  obtain ⟨t,tf,read⟩ := Combinatorics.tr_append_l J K (Structure.IsOrdinal.of_no_members empty) so
    (ds_empty_fun_l J empty) py
  exact ⟨t,fn0_of_function_l K tf,(read o p).mpr (.inr ⟨rfl,rfl⟩)⟩

include Z in
private theorem gh_larson_two_word {o u v Y p q : M.Domain}
    (empty : ∀ x, ¬ M.mem x o) (so : M.SuccessorOf u o) (su : M.SuccessorOf v u)
    (py : M.mem p Y) (qy : M.mem q Y) :
    ∃ t, Fn0_d v Y t ∧ Rd_entry_d o p t ∧ Rd_entry_d u q t := by
  obtain ⟨r,rf,op⟩ := gh_larson_one_word Z empty so py
  obtain ⟨t,tf,read⟩ := Combinatorics.tr_append_l J K
    (KP.successor_isOrdinal K (Structure.IsOrdinal.of_no_members empty) so) su
    (fn0_function_l K rf) qy
  exact ⟨t,fn0_of_function_l K tf,(read o p).mpr (.inl op),(read u q).mpr (.inr ⟨rfl,rfl⟩)⟩

private theorem gh_larson_empty_word {o t Y : M.Domain}
    (empty : ∀ x, ¬ M.mem x o) (tf : Fn0_d o Y t) (ext : Extensional M) : t=o := by
  apply ext.eq_of_same_members
  intro p
  refine iff_of_false ?_ (empty p)
  intro pt
  obtain ⟨i,io,_⟩ := tf.1 p pt
  exact empty i io

structure GhLarsonRetainedFilterData (w Q B τ G x Y : M.Domain) : Prop where
  some : ∃ p, M.mem p G ∧ M.mem p Y
  directed : ∀ p q, M.mem p G → M.mem p Y → M.mem q G → M.mem q Y →
    ∃ r, M.mem r G ∧ M.mem r Y ∧ Rd_entry_d r p Q ∧ Rd_entry_d r q Q
  rows : ∀ i, M.mem i Y → ∀ A, Rd_entry_d i A B →
    ∃ p, M.mem p G ∧ M.mem p Y ∧ M.mem p A
  digits : ∀ i a, Rd_entry_d i a x →
    ∃ p, M.mem p G ∧ M.mem p Y ∧ GhLarsonNamePair τ p i a

theorem gh_larson_filter_schedule {w D P Q B τ G x : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal D) (filter : GhLarsonFilterOn P Q B D G)
    (value : GhLarsonValueOn w τ G x) (xf : Fn0_d w w x) (bf : M.IsSetFunction J B) :
    ∃ Ar Ops, Fn0_d w w Ar ∧ M.IsSetFunction J Ops ∧
      (∀ i O, Rd_entry_d i O Ops → M.IsSetFunction J O) ∧
      (∀ i j, M.mem i w → M.mem j w → Rd_entry_d i j Ar →
        ∀ t, Fn0_d j D t → ∃ O a, Rd_entry_d i O Ops ∧ Rd_entry_d t a O ∧ M.mem a D) ∧
      ∀ Y, M.MemberSubset Y D → GhSliceOpsClosed (M:=M) w Ar Ops Y →
        GhLarsonRetainedFilterData (M:=M) w Q B τ G x Y := by
  obtain ⟨b,DD,C,R,F,bg,prod,cf,rf,ff,dir,row,digit⟩ :=
    gh_larson_filter_operation_graphs Z ord filter value xf bf
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨u,so,uw⟩ := hw.1.2 o ow
  obtain ⟨v,su,vw⟩ := hw.1.2 u uw
  obtain ⟨h,sv,hh⟩ := hw.1.2 v vw
  have ou := so.predecessor_mem
  have uv := su.predecessor_mem
  have ov := (su o).mpr (.inl ou)
  have neOu : o≠u := fun eq => empty o (eq.symm ▸ ou)
  have neOv : o≠v := fun eq => empty o (eq.symm ▸ ov)
  have neUv : u≠v := fun eq => KP.mem_irrefl_d K u (eq.symm ▸ uv)
  have bd := filter.2.1 b bg
  obtain ⟨C₂,c₂,cRead⟩ := gh_larson_binary_graph Z ov uv prod cf
  obtain ⟨R₁,r₁,rRead⟩ := gh_larson_unary_graph Z ou rf
  obtain ⟨Ar,arf,ar⟩ := gh_larson_arity_table Z ow uw vw neUv
  obtain ⟨Ops,opsf,op⟩ := gh_larson_operation_table Z (o:=o) (u:=u) (v:=v)
    (C₂:=C₂) (R₁:=R₁) hw hh bd ff neUv
  have hd n (nw : M.mem n w) (nu : n≠u) (nv : n≠v) r (dr : GhLarsonDigitOut Z w h b F n r) :
      ∃ O, Rd_entry_d n O Ops ∧ M.IsSetFunction J O ∧ ∀ t a, Rd_entry_d t a O ↔ t=o ∧ a=r := by
    obtain ⟨O,hr⟩ := gh_larson_nullary_exists Z o r
    exact ⟨O,(op n O).mpr ⟨nw,.inr (.inr ⟨nu,nv,r,dr,hr⟩)⟩,gh_larson_nullary_graph Z hr⟩
  refine ⟨Ar,Ops,arf,opsf,?_,?_,?_⟩
  · intro n O no
    rcases ((op n O).mp no).2 with ⟨_,eq⟩|⟨_,eq⟩|⟨_,_,_,_,hr⟩
    · exact eq.symm ▸ c₂
    · exact eq.symm ▸ r₁
    · exact (gh_larson_nullary_graph Z hr).1
  · intro n j nw _ nj t tf
    rcases ((ar n j).mp nj).2 with ⟨eq,ej⟩|⟨eq,ej⟩|⟨nu,nv,ej⟩
    · subst n j
      obtain ⟨p,pd,op'⟩ := tf.2.1 o ov
      obtain ⟨q,qd,uq⟩ := tf.2.1 u uv
      obtain ⟨a,pr⟩ := J.total p q
      obtain ⟨r,rd,ar'⟩ := cf.2.1 a ((prod a).mpr ⟨p,pd,q,qd,pr⟩)
      exact ⟨C₂,r,(op u C₂).mpr ⟨uw,.inl ⟨rfl,rfl⟩⟩,
        (cRead t r).mpr ⟨tf,p,q,a,op',uq,pr,ar'⟩,rd⟩
    · subst n j
      obtain ⟨p,pd,op'⟩ := tf.2.1 o ou
      obtain ⟨r,rd,pr⟩ := rf.2.1 p pd
      exact ⟨R₁,r,(op v R₁).mpr ⟨vw,.inr (.inl ⟨rfl,rfl⟩)⟩,
        (rRead t r).mpr ⟨tf,p,op',pr⟩,rd⟩
    · subst j
      obtain ⟨r,rd,dr⟩ := gh_larson_digit_exists Z (h:=h) (n:=n) bd ff
      obtain ⟨O,no,_,read⟩ := hd n nw nu nv r dr
      exact ⟨O,r,no,(read t r).mpr ⟨gh_larson_empty_word empty tf Z.1,rfl⟩,rd⟩
  · intro Y sub closure
    have useConst n (nw : M.mem n w) (nu : n≠u) (nv : n≠v) r (dr : GhLarsonDigitOut Z w h b F n r) :
        M.mem r Y := by
      obtain ⟨O,no,_,read⟩ := hd n nw nu nv r dr
      exact closure n nw o ow ((ar n o).mpr ⟨nw,.inr (.inr ⟨nu,nv,rfl⟩)⟩)
        o (fn0_of_function_l K (ds_empty_fun_l J empty)) O r no ((read o r).mpr ⟨rfl,rfl⟩)
    have nozero : ¬ ∃ i, M.mem i w ∧ M.IsOrdinalAddition J o h i := by
      rintro ⟨i,iw,oi⟩
      exact empty o (ZF.ordinalAddition_left_member_mem_value Z J (hw.members_areOrdinals K h hh)
        (hw.members_areOrdinals K i iw) ((sv o).mpr (.inl ov)) oi)
    refine ⟨⟨b,bg,useConst o ow neOu neOv b (.inr ⟨nozero,rfl⟩)⟩,?_,?_,?_⟩
    · intro p q pg py qg qy
      obtain ⟨t,tf,op',uq⟩ := gh_larson_two_word Z empty so su py qy
      have fx := fn0_function_l K tf
      have tD : Fn0_d v D t := fn0_of_function_l K
        ⟨fx.1,fx.2.1,fun i iv => (fx.2.2 i iv).imp fun x hx => ⟨sub x hx.1,hx.2⟩⟩
      obtain ⟨a,pr⟩ := J.total p q
      obtain ⟨r,_,ar'⟩ := cf.2.1 a ((prod a).mpr ⟨p,sub p py,q,sub q qy,pr⟩)
      have rY := closure u uw v vw ((ar u v).mpr ⟨uw,.inl ⟨rfl,rfl⟩⟩) t tf C₂ r
        ((op u C₂).mpr ⟨uw,.inl ⟨rfl,rfl⟩⟩) ((cRead t r).mpr ⟨tD,p,q,a,op',uq,pr,ar'⟩)
      obtain ⟨rg,rp,rq⟩ := dir p q a r pr ar' pg qg
      exact ⟨r,rg,rY,rp,rq⟩
    · intro i iy A iA
      obtain ⟨t,tf,oi⟩ := gh_larson_one_word Z empty so iy
      have fx := fn0_function_l K tf
      have tD : Fn0_d u D t := fn0_of_function_l K
        ⟨fx.1,fx.2.1,fun k ku => (fx.2.2 k ku).imp fun x hx => ⟨sub x hx.1,hx.2⟩⟩
      obtain ⟨r,_,ir⟩ := rf.2.1 i (sub i iy)
      have rY := closure v vw u uw ((ar v u).mpr ⟨vw,.inr (.inl ⟨rfl,rfl⟩)⟩) t tf R₁ r
        ((op v R₁).mpr ⟨vw,.inr (.inl ⟨rfl,rfl⟩)⟩) ((rRead t r).mpr ⟨tD,i,oi,ir⟩)
      obtain ⟨rg,rA⟩ := row i A r iA ir
      exact ⟨r,rg,rY,rA⟩
    · intro i a ia
      have iw := (xf.bound_l ia).1
      obtain ⟨r,_,ir⟩ := ff.2.1 i iw
      obtain ⟨n,add,_⟩ := ZF.ordinalAddition_existsUnique Z J h (hw.members_areOrdinals K i iw)
      have nw := ZF.ordinalAddition_mem_omega Z J hw hh iw add
      have earlier l (lh : M.mem l h) := ZF.ordinalAddition_left_member_mem_value Z J
        (hw.members_areOrdinals K h hh) (hw.members_areOrdinals K i iw) lh add
      have nu : n≠u := fun eq => KP.mem_irrefl_d K u (eq ▸ earlier u ((sv u).mpr (.inl uv)))
      have nv : n≠v := fun eq => KP.mem_irrefl_d K v (eq ▸ earlier v sv.predecessor_mem)
      obtain ⟨rg,ra⟩ := digit i a r ia ir
      exact ⟨r,rg,useConst n nw nu nv r (.inl ⟨i,iw,add,ir⟩),ra⟩

include Z in
theorem gh_larson_restrict_filter_of_schedule {w P Q B τ D G x Y : M.Domain}
    (sub : M.MemberSubset Y D) (g : GhLarsonFilterOn P Q B D G) (v : GhLarsonValueOn w τ G x)
    (data : GhLarsonRetainedFilterData (M:=M) w Q B τ G x Y) :
    ∃ G', (∀ p, M.mem p G' ↔ M.mem p G ∧ M.mem p Y) ∧
      GhLarsonFilterOn P Q B Y G' ∧ GhLarsonValueOn w τ G' x :=
  gh_larson_restrict_named_filter Z sub g v data.some data.directed data.rows data.digits

#print axioms gh_larson_filter_schedule
#print axioms gh_larson_restrict_filter_of_schedule
end UltimateL.Intro.RankMarker
