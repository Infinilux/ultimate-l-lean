import UltimateL_WoodinGHMartinSourceLex
import UltimateL_WoodinGHMartinChildTails
import UltimateL_WoodinGHBlockOrder
import YesMetaZFC.SetTheory.CumulativeOmega

/-! A native enumeration of the actual model's finite natural words.
The primary order is the size of the least square containing a word's
graph, followed by length-first lex. Every initial contour is finite,
so this is an enumeration by the actual omega, with the componentwise
monotonicity required for the Martin--Steel routing proof. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate MSBox / msBox_m (s k) in M :=
  ⟪∀ i a, rd_entry0_sat_l(i,a,s) → i ∈ k ∧ a ∈ k⟫

private set_predicate MSLeastBox / msLeastBox_m (s k) in M :=
  ⟪MSBox(s,k) ∧ ∀ j ∈ k, ¬ MSBox(s,j)⟫

set_option maxHeartbeats 1500000 in
private theorem ms_word_boxes {w I : M.Domain} (hw : M.IsOmega w) (fs : Fseq_space_d J w w I) :
    ∃ U, M.IsSetFunctionFromTo J U I w ∧ ∀ s k, Rd_entry_d s k U → MSLeastBox (M:=M) s k := by
  let ow := hw.isOrdinal K
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtainₛ U,uf,ur := ⟪s ∈ I ↦ k ∈ w | k ∈ w ∧ MSLeastBox(s,k)⟫ using J
  case total =>
    intro s sI
    obtain ⟨n,nw,sf⟩ := (fs s).mp sI
    obtain ⟨x,xf,cut,_⟩ := ds_extend_l J Z hw nw sf zw
    obtain ⟨k,kw,bound⟩ := ZF.omega_prefix_bound_l Z hw xf nw
    obtain ⟨l,lw,nl,kl⟩ := gh_max_nat Z ow nw kw
    obtainₛ Q,qr := ⟪a ∈ w | MSBox(s,a)⟫
    have lQ : M.mem l Q := by
      refine (qr l).mpr ⟨lw,?_⟩
      intro i a ia
      obtain ⟨in',ix⟩ := (cut.2 i a).mp ia
      exact ⟨nl i in',kl a (bound i a (.inl in') ix)⟩
    obtain ⟨b,bQ,min⟩ := KP.mem_minimal_exists_d K ⟨l,lQ⟩
    obtain ⟨bw,hb⟩ := (qr b).mp bQ
    exact ⟨b,bw,hb,fun j jb js => min j ((qr j).mpr ⟨ow.transitive b bw j jb,js⟩) jb⟩
  case unique =>
    intro s _ a b ha hb
    rcases ow.compare_eq_l Z.1 ha.1 hb.1 with eq | lt | gt
    · exact eq
    · exact (hb.2.2 a lt ha.2.1).elim
    · exact (ha.2.2 b gt hb.2.1).elim
  exact ⟨U,uf,fun s k sk => ((ur s k).mp sk).2.2⟩

set_option maxHeartbeats 1500000 in
private theorem ms_lift_order {I D P G : M.Domain}
    (order : M.IsSetCodedWellOrder J D P) (gf : M.IsSetInjectionFromTo J G I P) :
    ∃ L, M.IsSetCodedWellOrder J L I ∧ ∀ s t p q,
      Rd_entry_d s p G → Rd_entry_d t q G → (Rd_entry_d s t L ↔ Rd_entry_d p q D) := by
  obtainₛ L,lr,read := ⟪s,t ∈ I | ∃ p q, rd_entry0_sat_l(s,p,G) ∧
    rd_entry0_sat_l(t,q,G) ∧ rd_entry0_sat_l(p,q,D)⟫ using J
  have law s t p q (sp : Rd_entry_d s p G) (tq : Rd_entry_d t q G) :
      Rd_entry_d s t L ↔ Rd_entry_d p q D := by
    constructor
    · intro st
      obtain ⟨_,_,p',q',sp',tq',edge⟩ := (read s t).mp st
      have ep : p'=p := gf.1.1.2 _ _ _ sp' sp
      have eq : q'=q := gf.1.1.2 _ _ _ tq' tq
      exact ep ▸ eq ▸ edge
    · exact fun pq => (read s t).mpr ⟨gf.1.input_mem_of_pairMember sp,gf.1.input_mem_of_pairMember tq,p,q,sp,tq,pq⟩
  refine ⟨L,⟨⟨lr.1,⟨?_,?_⟩,?_⟩,?_⟩,law⟩
  · intro s si ss
    obtain ⟨p,pp,sp⟩ := gf.1.2.2 s si
    exact order.1.2.1.1 p pp ((law s s p p sp sp).mp ss)
  · intro a ai b bi c ci ab bc
    obtain ⟨p,pp,ap⟩ := gf.1.2.2 a ai
    obtain ⟨q,qp,bq⟩ := gf.1.2.2 b bi
    obtain ⟨r,rp,cr⟩ := gf.1.2.2 c ci
    exact (law a c p r ap cr).mpr (order.1.2.1.2 p pp q qp r rp ((law a b p q ap bq).mp ab) ((law b c q r bq cr).mp bc))
  · intro s si t ti
    obtain ⟨p,pp,sp⟩ := gf.1.2.2 s si
    obtain ⟨q,qp,tq⟩ := gf.1.2.2 t ti
    rcases order.1.2.2 p pp q qp with eq | pq | qp
    · have e : p = q := Z.1.eq_of_same_members p q eq
      have st : s = t := gf.2 _ _ _ sp (e.symm ▸ tq)
      exact .inl (st ▸ fun _ => Iff.rfl)
    · exact .inr (.inl ((law s t p q sp tq).mpr pq))
    · exact .inr (.inr ((law t s q p tq sp).mpr qp))
  · rintro A sub ⟨s,sa⟩
    obtainₛ B,br := ⟪p ∈ P | ∃ t ∈ A, rd_entry0_sat_l(t,p,G)⟫
    obtain ⟨p,pp,sp⟩ := gf.1.2.2 s (sub s sa)
    obtain ⟨q,qb,least⟩ := order.2 B (fun b hb => ((br b).mp hb).1) ⟨p,(br p).mpr ⟨pp,s,sa,sp⟩⟩
    obtain ⟨_,t,ta,tq⟩ := (br q).mp qb
    refine ⟨t,ta,fun r ra => ?_⟩
    obtain ⟨u,up,ru⟩ := gf.1.2.2 r (sub r ra)
    rcases least u ((br u).mpr ⟨up,r,ra,ru⟩) with eq | qu
    · have e : q = u := Z.1.eq_of_same_members q u eq
      have f : t = r := gf.2 _ _ _ tq (e.symm ▸ ru)
      exact .inl (f ▸ fun _ => Iff.rfl)
    · exact .inr ((law t r q u tq ru).mpr qu)

set_option maxHeartbeats 1500000 in
private theorem ms_word_box_order {w I : M.Domain} (hw : M.IsOmega w) (fs : Fseq_space_d J w w I) :
    ∃ U L, M.IsSetFunctionFromTo J U I w ∧ M.IsSetCodedWellOrder J L I ∧
      (∀ s k, Rd_entry_d s k U → MSLeastBox (M:=M) s k) ∧
      ∀ s t k l, Rd_entry_d s k U → Rd_entry_d t l U →
        (Rd_entry_d s t L ↔ M.mem k l ∨ (k = l ∧ GhMSLengthLex (M:=M) w w s t)) := by
  let ow := hw.isOrdinal K
  obtain ⟨U,uf,ub⟩ := ms_word_boxes Z hw fs
  obtain ⟨L₀,ord,lr⟩ := gh_ms_length_lex_wellorder Z hw ow (W:=I) (fun s si =>
    ((fs s).mp si).imp (fun n h => ⟨h.1,fn0_of_function_l K h.2⟩))
  obtainₛ P,pr := ⟪I × w⟫ using J
  obtain ⟨D,order,lex⟩ := gh_block_order Z ord ow pr
  obtainₛ (point) G,gf,gr := ⟪s ∈ I ↦ p ∈ P | ∃ k, rd_entry0_sat_l(s,k,U) ∧
    kpair0_sat_l(p,s,k)⟫ using J
  case value =>
    intro s si
    obtain ⟨k,kw,sk⟩ := uf.2.2 s si
    obtain ⟨p,ps⟩ := J.total s k
    refine ⟨p,(pr p).mpr ⟨s,si,k,kw,ps⟩,⟨k,sk,ps⟩,?_⟩
    rintro q ⟨l,sl,ql⟩
    have eql : l = k := uf.1.2 _ _ _ sl sk
    exact J.unique ps (eql ▸ ql)
  have gi : M.IsSetInjectionFromTo J G I P := ⟨gf,by
    intro s t p sp tp
    obtain ⟨_,k,sk,ps⟩ := (gr s p).mp sp
    obtain ⟨_,l,tl,pt⟩ := (gr t p).mp tp
    exact (J.injective ps pt).1⟩
  obtain ⟨L,ordL,law⟩ := ms_lift_order Z order gi
  refine ⟨U,L,uf,ordL,ub,?_⟩
  intro s t k l sk tl
  have si := uf.input_mem_of_pairMember sk
  have ti := uf.input_mem_of_pairMember tl
  have kw := uf.output_mem_of_pairMember sk
  have lw := uf.output_mem_of_pairMember tl
  obtain ⟨p,ps⟩ := J.total s k
  obtain ⟨q,qt⟩ := J.total t l
  have sp := (gr s p).mpr ⟨si,k,sk,ps⟩
  have tq := (gr t q).mpr ⟨ti,l,tl,qt⟩
  refine (law s t p q sp tq).trans ((lex p q s t k l si ti kw lw ps qt).trans
    (or_congr Iff.rfl (and_congr Iff.rfl ?_)))
  exact ⟨fun h => ((lr s t).mp h).2.2,fun h => (lr s t).mpr ⟨si,ti,h⟩⟩


private theorem ms_nat_not_finite {w : M.Domain} (hw : M.IsOmega w) :
    ¬ Finite_d J w w := by
  rintro ⟨n,nw,f,fi⟩
  obtain ⟨m,mn,mw⟩ := hw.1.2 n nw
  have sub : M.MemberSubset m w := (hw.isOrdinal K).transitive.memberSubset mw
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z J sub
  exact ZF.finite_ordinal_not_le_l J Z hw m mw n mn.predecessor_mem
    (ZF.exists_compositionInjection Z J gi fi)

set_option maxHeartbeats 1200000 in
private theorem ms_single_words {w I : M.Domain} (hw : M.IsOmega w) (fs : Fseq_space_d J w w I) :
    M.CardinalLessOrEqual J w I := by
  obtain ⟨z,zero,zw⟩ := hw.1.1
  obtain ⟨o,so,ow⟩ := hw.1.2 z zw
  obtainₛ (point) G,gf,gr := ⟪a ∈ w ↦ s ∈ I | Fn0_d(o,w,s) ∧ rd_entry0_sat_l(z,a,s)⟫ using J
  case value =>
    intro a aw
    obtain ⟨s,sf,sr⟩ := ZF.exists_constantFunction Z J (source := o) aw
    have za := (sr z a).mpr ⟨so.predecessor_mem,rfl⟩
    refine ⟨s,(fs s).mpr ⟨o,ow,sf⟩,⟨fn0_of_function_l K sf,za⟩,?_⟩
    rintro t ⟨tf,ta⟩
    apply Fn0_d.ext_l Z.1 (fn0_of_function_l K sf) tf
    intro i io
    rcases (so i).mp io with iz | eq
    · exact (zero i iz).elim
    · have eq' : i = z := Z.1.eq_of_same_members i z eq
      subst i
      exact ⟨a,za,ta⟩
  refine ⟨G,gf,?_⟩
  intro a b s as' bs
  obtain ⟨_,sf,za⟩ := (gr a s).mp as'
  obtain ⟨_,_,zb⟩ := (gr b s).mp bs
  exact (fn0_function_l K sf).1.2 _ _ _ za zb

set_option maxHeartbeats 1600000 in
private theorem ms_rank_initial_finite {w I η e U L : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w I)
    (uf : M.IsSetFunctionFromTo J U I w) (ub : ∀ s k, Rd_entry_d s k U → MSLeastBox (M:=M) s k)
    (ord : M.IsOrdinal η) (ef : M.IsSetBijectionFromTo J e I η)
    (law : ∀ s t k l, Rd_entry_d s k U → Rd_entry_d t l U →
      (Rd_entry_d s t L ↔ M.mem k l ∨ (k = l ∧ GhMSLengthLex (M:=M) w w s t)))
    (rank : ∀ s t a b, Rd_entry_d s a e → Rd_entry_d t b e → (Rd_entry_d s t L ↔ M.mem a b)) :
    ¬ M.mem w η := by
  intro large
  let ow := hw.isOrdinal K
  obtain ⟨s,si,sw⟩ := ef.2 w large
  obtain ⟨k,kw,sk⟩ := uf.2.2 s si
  obtainₛ D,dr := ⟪k × k⟫ using J
  obtainₛ Q,qr := ⟪𝒫(D)⟫
  have finK : Finite_d J w k := ⟨k,kw,ZF.exists_inclusionInjection Z J (fun _ => id)⟩
  have finQ := ZF.finite_power_l Z J hw (ZF.finite_product_l J Z hw finK finK dr) qr
  obtainₛ (point) A,af,ar := ⟪i ∈ w ↦ t ∈ Q | rd_entry0_sat_l(t,i,e)⟫ using J
  case value =>
    intro i iw
    obtain ⟨t,ti,tii⟩ := ef.2 i (ord.transitive w large i iw)
    obtain ⟨l,lw,tl⟩ := uf.2.2 t ti
    have edge := (rank t s i w tii sw).mpr iw
    have box : MSBox (M:=M) t k := by
      rcases (law t s l k tl sk).mp edge with lk | ⟨eq,_⟩
      · intro j a ja
        obtain ⟨jl,al⟩ := (ub t l tl).1 j a ja
        exact ⟨(ow.mem kw).transitive l lk j jl,(ow.mem kw).transitive l lk a al⟩
      · exact eq ▸ (ub t l tl).1
    have tq : M.mem t Q := (qr t).mpr (by
      intro p pt
      obtain ⟨_,_,tf⟩ := (fs t).mp ti
      obtain ⟨j,a,pja⟩ := tf.1.1 p pt
      obtain ⟨jk,ak⟩ := box j a ⟨p,pja,pt⟩
      exact (dr p).mpr ⟨j,jk,a,ak,pja⟩)
    exact ⟨t,tq,tii,fun u ui => ef.1.2 _ _ _ tii ui⟩
  have inj : M.IsSetInjectionFromTo J A w Q := ⟨af,by
    intro i j t it jt
    exact ef.1.1.1.2 _ _ _ ((ar i t).mp it).2 ((ar j t).mp jt).2⟩
  obtain ⟨n,nw,g,gi⟩ := finQ
  exact ms_nat_not_finite Z hw ⟨n,nw,ZF.exists_compositionInjection Z J inj gi⟩

set_option maxHeartbeats 2500000 in
/-- An actual internal bijection from finite natural words to the
model's naturals, monotone for componentwise comparison of prefixes. -/
theorem gh_ms_monotone_numbering {w I : M.Domain} (hw : M.IsOmega w) (fs : Fseq_space_d J w w I) :
    ∃ e, M.IsSetBijectionFromTo J e I w ∧ GhMSNumberMonotone (M:=M) w e := by
  let ow := hw.isOrdinal K
  obtain ⟨U,L,uf,order,ub,law⟩ := ms_word_box_order Z hw fs
  obtain ⟨η,typ,_⟩ := ZF.wellOrderType_existsUnique Z J order
  have oη := typ.isOrdinal Z J order
  obtain ⟨e,ec,rng⟩ := typ
  have ef : M.IsSetFunctionFromTo J e I η := ⟨ec.1,ec.2.1,fun s si =>
    ((ec.2.1 s).mp si).imp (fun a sa => ⟨(rng a).mpr ⟨s,sa⟩,sa⟩)⟩
  have rank {s t a b : M.Domain} (sa : Rd_entry_d s a e) (tb : Rd_entry_d t b e) :
      Rd_entry_d s t L ↔ M.mem a b := ec.relation_iff_mem Z J order sa tb
  have ei : M.IsSetInjectionFromTo J e I η := ⟨ef,by
    intro s t a sa ta
    rcases order.1.2.2 s (ef.input_mem_of_pairMember sa) t (ef.input_mem_of_pairMember ta) with eq | lt | gt
    · exact Z.1.eq_of_same_members s t eq
    · exact (KP.mem_irrefl_d K a ((rank sa ta).mp lt)).elim
    · exact (KP.mem_irrefl_d K a ((rank ta sa).mp gt)).elim⟩
  have eb : M.IsSetBijectionFromTo J e I η := ⟨ei,fun a aη => by
    obtain ⟨s,sa⟩ := (rng a).mp aη
    exact ⟨s,ef.input_mem_of_pairMember sa,sa⟩⟩
  have eq : η = w := by
    rcases KP.ordinal_trichotomy_l K oη ow with e | a | b
    · exact e
    · obtain ⟨g,gi⟩ := ms_single_words Z hw fs
      exact (ms_nat_not_finite Z hw ⟨η,a,ZF.exists_compositionInjection Z J gi ei⟩).elim
    · exact (ms_rank_initial_finite Z hw fs uf ub oη eb law (fun _ _ _ _ => rank) b).elim
  refine ⟨e,eq ▸ eb,?_⟩
  intro n m s t a b sf tf nm point sa tb
  have si := ef.input_mem_of_pairMember sa
  have ti := ef.input_mem_of_pairMember tb
  obtain ⟨n',nw,sf'⟩ := (fs s).mp si
  obtain ⟨m',mw,tf'⟩ := (fs t).mp ti
  have en : n' = n := (fn0_of_function_l K sf').domain_eq_l Z.1 sf
  have em : m' = m := (fn0_of_function_l K tf').domain_eq_l Z.1 tf
  subst n'
  subst m'
  obtain ⟨k,kw,sk⟩ := uf.2.2 s si
  obtain ⟨l,lw,tl⟩ := uf.2.2 t ti
  have box : MSBox (M:=M) s l := by
    intro i x ix
    have ins := (sf.bound_l ix).1
    obtain ⟨y,_,iy⟩ := tf.2.1 i (nm i ins)
    obtain ⟨il,yl⟩ := (ub t l tl).1 i y iy
    exact ⟨il,(point i x y ins ix iy).elim (fun e => e.symm ▸ yl)
      (fun xy => (ow.mem lw).transitive y yl x xy)⟩
  rcases oη.compare_eq_l Z.1 (ef.output_mem_of_pairMember sa) (ef.output_mem_of_pairMember tb) with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exfalso
    have edge := (rank tb sa).mpr gt
    rcases (law t s l k tl sk).mp edge with lk | ⟨_,rev⟩
    · exact (ub s k sk).2 l lk box
    obtain ⟨u,_,v,_,ut,vs,lc⟩ := rev
    have eu : u = m := ut.domain_eq_l Z.1 tf
    have ev : v = n := vs.domain_eq_l Z.1 sf
    subst u
    subst v
    rcases lc with mn | ⟨em,rev'⟩
    · exact KP.mem_irrefl_d K m (nm m mn)
    subst m
    obtain ⟨i,_,_,y,iy,less⟩ := rev'
    have ins := (tf.bound_l iy).1
    obtain ⟨x,xw,ix⟩ := sf.2.1 i ins
    have yx := less x ix
    rcases point i x y ins ix iy with ex | xy
    · exact KP.mem_irrefl_d K y (ex ▸ yx)
    · exact KP.mem_irrefl_d K x ((ow.mem xw).transitive y yx x xy)

#print axioms gh_ms_monotone_numbering
end UltimateL.Intro.RankMarker
