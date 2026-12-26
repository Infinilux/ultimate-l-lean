import UltimateL_WoodinGHLarsonCanonicalCollapseBijection
import UltimateL_WoodinGHLarsonWellorderDecode
import UltimateL_Intro_TailColor
import YesMetaZFC.Model.SetTheory.Images.RelationCodeImage
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! A single binary real codes the entire collapse surjection, including
repetitions. Its comparison preorder recovers representatives and ranks
inside any full model containing the code and the old arithmetic chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro.Category
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonCollapseRealLe / ghLarsonCollapseRealLe_m (w P C r one i j) in M :=
  ⟪∃ p ∈ P, ∃ n ∈ w, kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(p,n,C) ∧ rd_entry0_sat_l(n,one,r)⟫

set_predicate GhLarsonCollapseRealEq / ghLarsonCollapseRealEq_m (w P C r one i j) in M :=
  ⟪GhLarsonCollapseRealLe(w,P,C,r,one,i,j) ∧ GhLarsonCollapseRealLe(w,P,C,r,one,j,i)⟫

set_predicate GhLarsonCollapseRealLt / ghLarsonCollapseRealLt_m (w P C r one i j) in M :=
  ⟪GhLarsonCollapseRealLe(w,P,C,r,one,i,j) ∧ ¬ GhLarsonCollapseRealLe(w,P,C,r,one,j,i)⟫

set_predicate GhLarsonCollapseRepresentative / ghLarsonCollapseRepresentative_m (w P C r one i) in M :=
  ⟪∀ j ∈ i, ¬ GhLarsonCollapseRealEq(w,P,C,r,one,j,i)⟫

structure GhLarsonSmallCollapseReal (w P C r one F : M.Domain) : Prop where
  compare : ∀ i j a b, Rd_entry_d i a F → Rd_entry_d j b F →
    (GhLarsonCollapseRealLe w P C r one i j ↔ M.MemberSubset a b)

include Z in
theorem gh_larson_collapse_pair_chart {w : M.Domain} (hw : M.IsOmega w) :
    ∃ P C, M.IsCartesianProduct J P w w ∧ M.IsSetInjectionFromTo J C P w := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z J w w
  have ww : M.CardinalLessOrEqual J w w :=
    ZF.exists_inclusionInjection Z J (show M.MemberSubset w w from fun _ => id)
  obtain ⟨C,inj⟩ := ZF.infinite_product_l J Z hw ⟨ZF.omega_cardinal_l J Z hw,ww⟩ ww ww prod
  exact ⟨P,C,prod,inj⟩

include Z in
theorem gh_larson_encode_small_collapse_real {w R κ F P C one zero : M.Domain}
    (real : Baire_d J w R) (cart : M.IsCartesianProduct J P w w)
    (chart : M.IsSetInjectionFromTo J C P w) (fn : M.IsSetFunctionFromTo J F w κ)
    (onew : M.mem one w) (zerow : M.mem zero w) (ne : one ≠ zero) :
    ∃ r, M.mem r R ∧ GhLarsonSmallCollapseReal w P C r one F := by
  obtainₛ X,mX := ⟪n ∈ w | ∃ p ∈ P, ∃ i ∈ w, ∃ j ∈ w, ∃ a ∈ κ, ∃ b ∈ κ,
    kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(p,n,C) ∧ rd_entry0_sat_l(i,a,F) ∧
      rd_entry0_sat_l(j,b,F) ∧ a ⊆ b⟫
  obtain ⟨r,bit⟩ := char_exists Z onew zerow X
  refine ⟨r,(real.2 r).mpr (fn0_function_l K bit.1),⟨?_⟩⟩
  intro i j a b ia jb
  have iw := fn.input_mem_of_pairMember ia
  have jw := fn.input_mem_of_pairMember jb
  constructor
  · rintro ⟨p,pP,n,nw,pair,pn,nr⟩
    obtain ⟨_,q,qP,k,_,l,_,u,_,v,_,qkl,qn,ku,lv,uv⟩ :=
      (mX n).mp ((bit.digit ne nw).mp nr)
    obtain rfl := chart.2 p q n pn qn
    obtain ⟨ki,lj⟩ := J.injective qkl pair
    obtain rfl := fn.1.2 i u a (ki ▸ ku) ia
    obtain rfl := fn.1.2 j v b (lj ▸ lv) jb
    exact uv
  · intro ab
    obtain ⟨p,pair⟩ := J.total i j
    have pP := (cart p).mpr ⟨i,iw,j,jw,pair⟩
    obtain ⟨n,nw,pn⟩ := chart.1.2.2 p pP
    exact ⟨p,pP,n,nw,pair,pn,(bit.digit ne nw).mpr ((mX n).mpr
      ⟨nw,p,pP,i,iw,j,jw,a,fn.output_mem_of_pairMember ia,b,fn.output_mem_of_pairMember jb,
       pair,pn,ia,jb,ab⟩)⟩

include Z in
private theorem larson_small_code_image {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {w P C r one i j : M.Domain} :
    GhLarsonCollapseRealLe w P C r one i j ↔
      GhLarsonCollapseRealLe (e.map w) (e.map P) (e.map C) (e.map r) (e.map one) (e.map i) (e.map j) := by
  let L := kp_pair_l (ZF.modelsKP V)
  have en a b q := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 a b q
  constructor
  · rintro ⟨p,pP,n,nw,pair,pn,nr⟩
    exact ⟨e.map p,e.mem.mpr pP,e.map n,e.mem.mpr nw,image_kpair_l e.map e.full pair,
      (en p n C).mp pn,(en n one r).mp nr⟩
  · rintro ⟨p,pP,n,nw,pair,pn,nr⟩
    obtain ⟨p',pP',rfl⟩ := (e.full P p).mp pP
    obtain ⟨n',nw',rfl⟩ := (e.full w n).mp nw
    obtain ⟨q,qp⟩ := J.total i j
    have eq := e.inj (L.unique (image_kpair_l e.map e.full qp) pair)
    exact ⟨p',pP',n',nw',eq ▸ qp,(en p' n' C).mpr pn,(en n' one r).mpr nr⟩

include Z in
private theorem larson_small_code_eq_image {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {w P C r one i j : M.Domain} :
    GhLarsonCollapseRealEq w P C r one i j ↔
      GhLarsonCollapseRealEq (e.map w) (e.map P) (e.map C) (e.map r) (e.map one) (e.map i) (e.map j) :=
  and_congr (larson_small_code_image Z V e) (larson_small_code_image Z V e)

include Z in
private theorem larson_small_code_lt_image {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {w P C r one i j : M.Domain} :
    GhLarsonCollapseRealLt w P C r one i j ↔
      GhLarsonCollapseRealLt (e.map w) (e.map P) (e.map C) (e.map r) (e.map one) (e.map i) (e.map j) :=
  and_congr (larson_small_code_image Z V e) (not_congr (larson_small_code_image Z V e))

include Z in
private theorem larson_small_rep_image {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {w P C r one i : M.Domain} :
    GhLarsonCollapseRepresentative w P C r one i ↔
      GhLarsonCollapseRepresentative (e.map w) (e.map P) (e.map C) (e.map r) (e.map one) (e.map i) := by
  constructor
  · intro h j ji h'
    obtain ⟨a,ai,rfl⟩ := (e.full i j).mp ji
    exact h a ai ((larson_small_code_eq_image Z V e).mpr h')
  · intro h j ji h'
    exact h (e.map j) (e.mem.mpr ji) ((larson_small_code_eq_image Z V e).mp h')

include Z in
private theorem larson_small_code_eq {w P C r one F i j a b : M.Domain}
    (code : GhLarsonSmallCollapseReal w P C r one F)
    (ia : Rd_entry_d i a F) (jb : Rd_entry_d j b F) :
    GhLarsonCollapseRealEq w P C r one i j ↔ a = b := by
  refine (and_congr (code.compare i j a b ia jb) (code.compare j i b a jb ia)).trans ⟨?_,?_⟩
  · rintro ⟨ab,ba⟩
    exact Z.1.eq_of_same_members a b (fun t => ⟨ab t,ba t⟩)
  · rintro rfl
    exact ⟨fun _ => id,fun _ => id⟩

include Z in
private theorem larson_small_code_lt {w P C r one κ F i j a b : M.Domain}
    (code : GhLarsonSmallCollapseReal w P C r one F)
    (ord : M.IsOrdinal κ) (fn : M.IsSetFunctionFromTo J F w κ)
    (ia : Rd_entry_d i a F) (jb : Rd_entry_d j b F) :
    GhLarsonCollapseRealLt w P C r one i j ↔ M.mem a b := by
  refine (and_congr (code.compare i j a b ia jb) (not_congr (code.compare j i b a jb ia))).trans ⟨?_,?_⟩
  · rintro ⟨ab,ba⟩
    rcases ord.compare_eq_l Z.1 (fn.output_mem_of_pairMember ia) (fn.output_mem_of_pairMember jb) with eq|lt|gt
    · subst b
      exact (ba (fun _ => id)).elim
    · exact lt
    · exact (ba ((ord.mem (fn.output_mem_of_pairMember ia)).transitive.memberSubset gt)).elim
  · intro ab
    exact ⟨(ord.mem (fn.output_mem_of_pairMember jb)).transitive.memberSubset ab,fun ba => KP.mem_irrefl_d K a (ba a ab)⟩

include Z in
set_option maxHeartbeats 1500000 in
/-- The original function, not just its range or the sequence of distinct
values, is reconstructed in the full submodel. The rank is computed
natively from the wellordered first-representative carrier. -/
theorem gh_larson_decode_small_collapse_real {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {w P C r one : M.Domain} (hw : M.IsOmega w) {κ F : N.Domain}
    (ord : N.IsOrdinal κ)
    (fn : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V)) F (e.map w) κ)
    (onto : N.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP V)) F (e.map w) κ)
    (code : GhLarsonSmallCollapseReal (e.map w) (e.map P) (e.map C) (e.map r) (e.map one) F) :
    ∃ α g, M.IsOrdinal α ∧ M.IsSetFunctionFromTo J g w α ∧ e.map α = κ ∧ e.map g = F := by
  let L := kp_pair_l (ZF.modelsKP V)
  have en a b q := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 a b q
  have wo := image_ordinal_l e.map e.inj e.full Z.1
    (fun _ h => KP.mem_minimal_exists_d (ZF.modelsKP V) h) (hw.isOrdinal K)
  obtainₛ D,dm := ⟪i ∈ w | GhLarsonCollapseRepresentative(w,P,C,r,one,i)⟫
  obtain ⟨S,t,sm,tb,tm⟩ := gh_larson_first_appearance_restriction V wo fn onto
  have ds : e.map D = S := by
    apply V.1.eq_of_same_members
    intro i
    constructor
    · intro id
      obtain ⟨j,jd,rfl⟩ := (e.full D i).mp id
      obtain ⟨jw,jmin⟩ := (dm j).mp jd
      have jw' := e.mem.mpr jw
      obtain ⟨a,_,ja⟩ := fn.2.2 (e.map j) jw'
      refine (sm (e.map j)).mpr ⟨jw',a,ja,fun l lj la => ?_⟩
      have jmin' := (larson_small_rep_image Z V e).mp jmin
      exact jmin' l lj ((larson_small_code_eq V code la ja).mpr rfl)
    · intro iS
      obtain ⟨iw,a,ia,first⟩ := (sm i).mp iS
      obtain ⟨j,jw,rfl⟩ := (e.full w i).mp iw
      refine (e.full D (e.map j)).mpr ⟨j,(dm j).mpr ⟨jw,?_⟩,rfl⟩
      intro l lj leq
      have elj := e.mem.mpr lj
      have elw := wo.transitive (e.map j) iw (e.map l) elj
      obtain ⟨b,_,lb⟩ := fn.2.2 (e.map l) elw
      have eq := (larson_small_code_eq V code lb ia).mp ((larson_small_code_eq_image Z V e).mp leq)
      exact first (e.map l) elj (eq ▸ lb)
  subst S
  obtainₛ W,Wr,Wm := ⟪i,j ∈ D | GhLarsonCollapseRealLt(w,P,C,r,one,i,j)⟫ using J
  obtain ⟨inv,ib,im⟩ := ZF.exists_inverseBijectionWithPairs V L tb
  have enum : GhLarsonOrderEnumeration V (e.map D) (e.map W) κ inv := by
    refine ⟨ord,ib,?_⟩
    intro a x b y ax by'
    obtain ⟨i,id,rfl⟩ := (e.full D x).mp (ib.1.1.output_mem_of_pairMember ax)
    obtain ⟨j,jd,rfl⟩ := (e.full D y).mp (ib.1.1.output_mem_of_pairMember by')
    have xi := ((tm _ _).mp ((im a (e.map i)).mp ax)).2
    have yj := ((tm _ _).mp ((im b (e.map j)).mp by')).2
    exact (en i j W).symm.trans
      (((Wm i j).trans ⟨fun h => h.2.2,fun h => ⟨id,jd,h⟩⟩).trans
        ((larson_small_code_lt_image Z V e).trans (larson_small_code_lt V code ord fn xi yj)))
  have well := gh_larson_order_enumeration_wellorder V
    (relation_image_l K (ZF.modelsKP V) e.map e.full Wr.1) enum
  have own := wellorder_reflect_l K (ZF.modelsKP V) e.map e.inj e.full Wr.1 well
  obtain ⟨α,f,k,kEnum,kb,rank,_⟩ := gh_larson_decode_wellorder Z own
  obtain ⟨αeq,feq⟩ := gh_larson_decode_order_enumeration_unique V well
    (gh_larson_order_enumeration_image Z V e kEnum) enum
  have ke i a : Rd_entry_d i a k ↔ Rd_entry_d (e.map i) (e.map a) t := by
    exact (rank i a).trans ((en a i f).trans (feq.symm ▸ im (e.map a) (e.map i)))
  have preserve {i a} (iw : M.mem i w)
      (read : ∃ j, M.mem j D ∧ GhLarsonCollapseRealEq w P C r one i j ∧ Rd_entry_d j a k) :
      Rd_entry_d (e.map i) (e.map a) F := by
    obtain ⟨j,_,eq,ja⟩ := read
    have ja' := ((tm _ _).mp ((ke j a).mp ja)).2
    obtain ⟨b,_,ib⟩ := fn.2.2 (e.map i) (e.mem.mpr iw)
    have ba := (larson_small_code_eq V code ib ja').mp ((larson_small_code_eq_image Z V e).mp eq)
    exact ba ▸ ib
  obtainₛ (point) g,gf,gread := ⟪i ∈ w ↦ a ∈ α | ∃ j ∈ D,
    GhLarsonCollapseRealEq(w,P,C,r,one,i,j) ∧ rd_entry0_sat_l(j,a,k)⟫ using J
  case value =>
    intro i iw
    obtain ⟨a,aκ,ia⟩ := fn.2.2 (e.map i) (e.mem.mpr iw)
    obtain ⟨j,jd,ja⟩ := tb.2 a aκ
    obtain ⟨j₀,jD,rfl⟩ := (e.full D j).mp jd
    have same : GhLarsonCollapseRealEq w P C r one i j₀ :=
      (larson_small_code_eq_image Z V e).mpr
        ((larson_small_code_eq V code ia ((tm _ _).mp ja).2).mpr rfl)
    obtain ⟨a₀,aα,ja₀⟩ := kb.1.1.2.2 j₀ jD
    refine ⟨a₀,aα,⟨j₀,jD,same,ja₀⟩,fun b bb => ?_⟩
    exact e.inj (fn.1.2 (e.map i) (e.map a₀) (e.map b)
      (preserve iw ⟨j₀,jD,same,ja₀⟩) (preserve iw bb))
  have image := image_function_l (hEN:=V.1) (hPN:=KP.exists_pair (ZF.modelsKP V)) e.map e.inj e.full gf
  refine ⟨α,g,kEnum.ordinal,gf,αeq,image.1.1.eq_of_pairMember_iff V.1 fn.1.1 ?_⟩
  intro i a
  constructor
  · intro ia
    obtain ⟨u,v,uv,rfl,rfl⟩ := (image_entries_l e.map e.full gf.1.1 i a).mp ia
    obtain ⟨uw,test⟩ := (gread u v).mp uv
    exact preserve uw test
  · intro ia
    obtain ⟨u,uw,rfl⟩ := (e.full w i).mp (fn.input_mem_of_pairMember ia)
    obtain ⟨v,_,uv⟩ := gf.2.2 u uw
    have ea := fn.1.2 (e.map u) (e.map v) a (preserve uw ((gread u v).mp uv).2) ia
    exact ea ▸ (en u v g).mp uv

include Z in
theorem gh_larson_small_collapse_chart_image {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {w P C : M.Domain}
    (cart : M.IsCartesianProduct J P w w) (chart : M.IsSetInjectionFromTo J C P w) :
    N.IsCartesianProduct (kp_pair_l (ZF.modelsKP V)) (e.map P) (e.map w) (e.map w) ∧
      N.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP V)) (e.map C) (e.map P) (e.map w) := by
  let L := kp_pair_l (ZF.modelsKP V)
  refine ⟨?_,image_injection_l (hEN:=V.1) (hPN:=KP.exists_pair (ZF.modelsKP V)) e.map e.inj e.full chart⟩
  intro p
  constructor
  · intro pP
    obtain ⟨q,qP,rfl⟩ := (e.full P p).mp pP
    obtain ⟨i,iw,j,jw,qp⟩ := (cart q).mp qP
    exact ⟨e.map i,e.mem.mpr iw,e.map j,e.mem.mpr jw,image_kpair_l e.map e.full qp⟩
  · rintro ⟨i,iw,j,jw,pair⟩
    obtain ⟨i',iw',rfl⟩ := (e.full w i).mp iw
    obtain ⟨j',jw',rfl⟩ := (e.full w j).mp jw
    obtain ⟨q,qp⟩ := J.total i' j'
    have eq := L.unique (image_kpair_l e.map e.full qp) pair
    exact eq ▸ e.mem.mpr ((cart q).mpr ⟨i',iw',j',jw',qp⟩)

include Z in
theorem gh_larson_small_collapse_real_image {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {w P C r one F : M.Domain} (rel : M.IsSetRelation J F)
    (code : GhLarsonSmallCollapseReal w P C r one F) :
    GhLarsonSmallCollapseReal (e.map w) (e.map P) (e.map C) (e.map r) (e.map one) (e.map F) := by
  refine ⟨?_⟩
  intro i j a b ia jb
  obtain ⟨i',a',ia',rfl,rfl⟩ := (image_entries_l e.map e.full rel i a).mp ia
  obtain ⟨j',b',jb',rfl,rfl⟩ := (image_entries_l e.map e.full rel j b).mp jb
  refine (larson_small_code_image Z V e).symm.trans ((code.compare i' j' a' b' ia' jb').trans ⟨?_,?_⟩)
  · intro h c ca
    obtain ⟨c',ca',rfl⟩ := (e.full a' c).mp ca
    exact e.mem.mpr (h c' ca')
  · intro h c ca
    exact e.mem.mp (h (e.map c) (e.mem.mpr ca))

include Z in
theorem gh_larson_collapse_ground_arithmetic {w : M.Domain} (hw : M.IsOmega w) :
    ∃ P C one zero, M.IsCartesianProduct J P w w ∧ M.IsSetInjectionFromTo J C P w ∧
      M.mem one w ∧ M.mem zero w ∧ one ≠ zero := by
  obtain ⟨P,C,prod,inj⟩ := gh_larson_collapse_pair_chart Z hw
  obtain ⟨zero,empty,zw⟩ := hw.1.1
  obtain ⟨one,step,ow⟩ := hw.1.2 zero zw
  exact ⟨P,C,one,zero,prod,inj,ow,zw,fun eq => empty zero (eq ▸ step.predecessor_mem)⟩

#print axioms gh_larson_small_collapse_chart_image
#print axioms gh_larson_small_collapse_real_image
#print axioms gh_larson_collapse_ground_arithmetic

#print axioms gh_larson_decode_small_collapse_real
#print axioms gh_larson_collapse_pair_chart
#print axioms gh_larson_encode_small_collapse_real
end UltimateL.Intro.RankMarker
