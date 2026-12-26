import YesMetaZFC.Model.Forcing.Collapse.FirstBlockCoherence
import YesMetaZFC.SetTheory.Descriptive.Coding.SequenceCons
import YesMetaZFC.Model.Forcing.Boolean.DenseGround

/-! Exact native first-block factorization for the padded finite-support
collapse used in Steel Case 1. The dense graph is given by one actual
internal cons operation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem steel_make_cons {w o a s n : M.Domain} (hw : M.IsOmega w)
    (empty : ∀ x, ¬ M.mem x o) (hn : M.mem n w)
    (fn : M.IsSetFunction I s) (dn : M.IsDomainOf I n s) :
    ∃ m t, M.mem m w ∧ M.SuccessorOf m n ∧ M.IsSetFunction I t ∧
      M.IsDomainOf I m t ∧ Cons_d I o a s t := by
  obtainₛ X,rX := ⟪ranₛ(s)⟫ using I via fn,dn
  obtainₛ A,hA := ⟪{a}⟫
  obtainₛ Y,hY := ⟪X ∪ A⟫
  have fs : M.IsSetFunctionFromTo I s n Y := ⟨fn,dn,fun i hi => by
    obtain ⟨x,ix⟩ := (dn i).mp hi
    exact ⟨x,(hY x).mpr (.inl ((rX x).mpr ⟨i,ix⟩)),ix⟩⟩
  obtain ⟨m,t,mw,sc,ft,ct⟩ := cons_exists_l I Z hw empty ((hY a).mpr (.inr ((hA a).mpr rfl))) hn fs
  exact ⟨m,t,mw,sc,ft.1,ft.2.1,ct⟩

private theorem steel_cons_head {o a s t : M.Domain}
    (ct : Cons_d I o a s t) (empty : ∀ x, ¬ M.mem x o) (x : M.Domain) :
    Entry_d M o x t ↔ x = a :=
  (ct.2 o x).trans ⟨fun h => h.elim And.right (fun ⟨i,_,oi⟩ => (empty i oi.predecessor_mem).elim),
    fun e => .inl ⟨rfl,e⟩⟩

private theorem steel_cons_level {w o a s t n : M.Domain} (hw : M.IsOmega w)
    (empty : ∀ x, ¬ M.mem x o) (hn : M.mem n w)
    (fn : M.IsSetFunction I s) (dn : M.IsDomainOf I n s) (ct : Cons_d I o a s t) :
    ∃ m, M.mem m w ∧ M.SuccessorOf m n ∧ M.IsSetFunction I t ∧ M.IsDomainOf I m t := by
  obtain ⟨m,t',hm,suc,ft,dom,cs⟩ := steel_make_cons Z hw empty hn fn dn
  have eq := cons_unique_l I Z.1 cs ct
  exact ⟨m,hm,suc,eq ▸ ft,eq ▸ dom⟩

private theorem steel_cons_collapse_le {w o a b s t p q : M.Domain} (hw : M.IsOmega w)
    (empty : ∀ x, ¬ M.mem x o)
    (hps : Cons_d I o a s p) (hqt : Cons_d I o b t q)
    (tailW : ∀ i y, Entry_d M i y t → M.mem i w) :
    Fp_le_d I p q ↔ M.MemberSubset b a ∧ Fp_le_d I s t := by
  have headP := steel_cons_head Z hps empty
  have headQ := steel_cons_head Z hqt empty
  constructor
  · intro le
    obtain ⟨v,ov,bv⟩ := le o b ((headQ b).mpr rfl)
    refine ⟨((headP v).mp ov) ▸ bv,?_⟩
    intro i y iy
    have iw := tailW i y iy
    obtain ⟨j,jis,_⟩ := hw.1.2 i iw
    obtain ⟨x,jx,hxy⟩ := le j y ((Cons_d.successor_l I Z hw empty iw jis hqt).mpr iy)
    exact ⟨x,(Cons_d.successor_l I Z hw empty iw jis hps).mp jx,hxy⟩
  · rintro ⟨ab,st⟩ i y iy
    rcases (hqt.2 i y).mp iy with ⟨rfl,rfl⟩ | ⟨j,jy,succ⟩
    · exact ⟨a,(headP a).mpr rfl,ab⟩
    · obtain ⟨x,jx,yx⟩ := st j y jy
      exact ⟨x,(hps.2 i x).mpr (.inr ⟨j,jx,succ⟩),yx⟩

set_option maxHeartbeats 10000000 in
/-- Factor an actual old standard-order product into the first block
and the product on the actual tail. Every nonzero prefix splits in
the same dense graph. -/
theorem gh_steel_collapse_drop_first
    {w o η κ η' P U D V : M.Domain}
    (hw : M.IsOmega w) (ow : M.mem o w) (empty : ∀ x, ¬ M.mem x o)
    (height : Cons_d I o κ η' η)
    (prod : Fp_product_d Z w η P U) (tail : Fp_product_d Z w η' D V) :
    ∃ C S J R F,
      Fseq_space_d I w κ C ∧ Cond_order_d M C S C ∧
      (∀ x y, Entry_d M x y S ↔ M.mem x C ∧ M.mem y C ∧ M.MemberSubset y x) ∧
      Prod_d Z C S D V J R ∧ Cond_order_d M J R J ∧
      Dmap_d J R J P U P F ∧
      (∀ a t, Entry_d M a t F ↔ M.mem a J ∧ M.mem t P ∧
        ∃ p q, KPair_d M a p q ∧ Cons_d I o p q t) ∧
      (∀ t, M.mem t P → t ≠ o → ∃ a, Entry_d M a t F) ∧
      ∀ a t p q n m, Entry_d M a t F → KPair_d M a p q →
        M.mem n w → M.SuccessorOf m n →
          (Fp_at_d I w η' n q ↔ Fp_at_d I w η m t) := by
  obtain ⟨C,S,space,OC,cs⟩ := fseq_collapse_order_l Z hw κ
  obtain ⟨J,R,joint,OJ⟩ := product_order_l Z OC (tail.order_l Z)
  let K := ZF.modelsKP Z
  let head := steel_cons_head Z height empty
  have push {p q t n m : M.Domain} (pc : M.mem p C)
      (nw : M.mem n w) (qt : Fp_at_d I w η' n q)
      (suc : M.SuccessorOf m n) (ct : Cons_d I o p q t) : Fp_at_d I w η m t := by
    obtain ⟨l,_,sl,ft,dom⟩ := steel_cons_level Z hw empty nw qt.function qt.domain ct
    have eq := sl.eq Z.1 suc
    subst l
    refine ⟨ft,dom,?_⟩
    intro i x ix
    rcases (ct.2 i x).mp ix with ⟨ei,ex⟩ | ⟨a,ax,ia⟩
    · subst i
      subst x
      obtain ⟨n,nw,f⟩ := (space p).mp pc
      exact ⟨κ,n,(head κ).mpr rfl,nw,f⟩
    · obtain ⟨k,m,ak,mw,f⟩ := qt.coordinates a x ax
      have aw := hw.transitive K n nw a ((qt.domain a).mpr ⟨x,ax⟩)
      exact ⟨k,m,(Cons_d.successor_l I Z hw empty aw ia height).mpr ak,mw,f⟩
  have construct a (aJ : M.mem a J) : ∃ t, M.mem t P ∧
      ∃ p q, KPair_d M a p q ∧ Cons_d I o p q t := by
    obtain ⟨p,pc,q,qd,ap⟩ := (joint.pair a).mp aJ
    obtain ⟨n,nw,qt⟩ := (tail.conditions q).mp qd
    obtain ⟨m,t,mw,sc,_,_,ct⟩ := steel_make_cons Z hw empty nw qt.function qt.domain
    exact ⟨t,(prod.conditions t).mpr ⟨m,mw,push pc nw qt sc ct⟩,p,q,ap,ct⟩
  have decomp t (tp : M.mem t P) (ne : t ≠ o) :
      ∃ a, M.mem a J ∧ ∃ p q, KPair_d M a p q ∧ Cons_d I o p q t := by
    obtain ⟨n,nw,ft⟩ := (prod.conditions t).mp tp
    obtainₛ X,xx := ⟪ranₛ(t)⟫ using I via ft.function,ft.domain
    have fn : M.IsSetFunctionFromTo I t n X := ⟨ft.function,ft.domain,fun i hi => by
      obtain ⟨x,ix⟩ := (ft.domain i).mp hi
      exact ⟨x,(xx x).mpr ⟨i,ix⟩,ix⟩⟩
    obtain ⟨L,fs⟩ := ZF.fseq_space_exists_l I Z hw X
    rcases cons_cases_l I Z hw fs empty ((fs t).mpr ⟨n,nw,fn⟩) with eq | ⟨p,q,_,ql,ct⟩
    · exact (ne eq).elim
    obtain ⟨m,mw,fq⟩ := (fs q).mp ql
    obtain ⟨l,_,sc,_,dl⟩ := steel_cons_level Z hw empty mw fq.1 fq.2.1 ct
    have eq : l = n := dl.eq Z.1 ft.domain
    subst l
    have pc : M.mem p C := by
      obtain ⟨k,v,ok,vw,fp⟩ := ft.coordinates o p ((steel_cons_head Z ct empty p).mpr rfl)
      have ke := (head k).mp ok
      exact (space p).mpr ⟨v,vw,ke ▸ fp⟩
    have qd : M.mem q D := (tail.conditions q).mpr ⟨m,mw,fq.1,fq.2.1,fun i x ix => by
      have iw := hw.transitive K m mw i (fq.input_mem_of_pairMember ix)
      obtain ⟨j,sj,_⟩ := hw.1.2 i iw
      obtain ⟨k,v,jk,vw,fp⟩ := ft.coordinates j x ((Cons_d.successor_l I Z hw empty iw sj ct).mpr ix)
      exact ⟨k,v,(Cons_d.successor_l I Z hw empty iw sj height).mp jk,vw,fp⟩⟩
    obtain ⟨a,ha⟩ := I.total p q
    exact ⟨a,(joint.pair a).mpr ⟨p,pc,q,qd,ha⟩,p,q,ha,ct⟩
  obtainₛ E,eE := ⟪J ∪ P⟫
  let JI := I
  obtainₛ F,fr,rel := ⟪a, t ∈ E | a ∈ J ∧ t ∈ P ∧
    ∃ p q, KPair_d(a,p,q) ∧ cons_sat_l(o,p,q,t)⟫ using JI
  have graph a t : Entry_d M a t F ↔ M.mem a J ∧ M.mem t P ∧
      ∃ p q, KPair_d M a p q ∧ Cons_d I o p q t :=
    (rel a t).trans ⟨fun h => h.2.2,fun h => ⟨(eE a).mpr (.inl h.1),(eE t).mpr (.inr h.2.1),h⟩⟩
  have no {X : M.Domain} (x : M.Domain) (hx : M.mem x X) : x ≠ X := fun e => KP.mem_irrefl_d K X (e ▸ hx)
  have DM : Dmap_d J R J P U P F := dmap_of_order_l (prod.order_l Z)
    (fun a ja _ => by obtain ⟨t,pt,h⟩ := construct a ja; exact ⟨t,(graph a t).mpr ⟨ja,pt,h⟩⟩)
    (fun a t g => let ⟨ja,pt,_⟩ := (graph a t).mp g; ⟨⟨ja,no a ja⟩,pt,no t pt⟩)
    (fun a t t' g g' => by
      obtain ⟨_,_,p,q,ap,ct⟩ := (graph a t).mp g
      obtain ⟨_,_,p',q',ap',ct'⟩ := (graph a t').mp g'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ap ap'
      exact cons_unique_l I Z.1 ct ct')
    (fun a d t t' at' dt => by
      obtain ⟨aj,tp,p,q,ap,ct⟩ := (graph a t).mp at'
      obtain ⟨dj,t'p,p',q',dp,ct'⟩ := (graph d t').mp dt
      have parts {a p q : M.Domain} (aJ : M.mem a J) (ha : KPair_d M a p q) : M.mem p C ∧ M.mem q D := by
        obtain ⟨p',cp,q',dq,ap⟩ := (joint.pair a).mp aJ
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M ha ap
        exact ⟨cp,dq⟩
      obtain ⟨pc,qd⟩ := parts aj ap
      obtain ⟨p'c,q'd⟩ := parts dj dp
      obtain ⟨n,nw,fq⟩ := (tail.conditions q').mp q'd
      have tails i x (ix : Entry_d M i x q') : M.mem i w :=
        hw.transitive K n nw i ((fq.domain i).mpr ⟨x,ix⟩)
      constructor
      · intro tt
        obtain ⟨sq,tl⟩ := (steel_cons_collapse_le Z hw empty ct ct' tails).mp
          ((prod.order t t').mp tt).2.2
        exact (joint.pair_order_l Z aj dj ap dp).mpr
          ⟨(cs p p').mpr ⟨pc,p'c,sq⟩,(tail.order q q').mpr ⟨qd,q'd,tl⟩⟩
      · intro ad
        obtain ⟨pp,qq⟩ := (joint.pair_order_l Z aj dj ap dp).mp ad
        have le := (steel_cons_collapse_le Z hw empty ct ct' tails).mpr
          ⟨((cs p p').mp pp).2.2,((tail.order q q').mp qq).2.2⟩
        exact (prod.order t t').mpr ⟨tp,t'p,le⟩)
    (fun t tp _ => by
      classical
      by_cases eq : t = o
      · have co := (space o).mpr ⟨o,ow,ds_empty_fun_l I empty⟩
        have do₀ := (tail.empty_top_l Z hw empty).1
        obtain ⟨a,ap⟩ := I.total o o
        have aj := (joint.pair a).mpr ⟨o,co,o,do₀,ap⟩
        obtain ⟨p,pp,pproof⟩ := construct a aj
        exact ⟨a,p,(graph a p).mpr ⟨aj,pp,pproof⟩,(prod.order p t).mpr
          ⟨pp,tp,fun i x ix => by
            obtain ⟨u,_,ut⟩ := ix
            exact (empty u (eq ▸ ut)).elim⟩⟩
      · obtain ⟨a,aj,p,q,ap,ct⟩ := decomp t tp eq
        exact ⟨a,t,(graph a t).mpr ⟨aj,tp,p,q,ap,ct⟩,(prod.order_l Z).refl t tp⟩)
  refine ⟨C,S,J,R,F,space,OC,cs,joint,OJ,DM,graph,?_,?_⟩
  · intro t tp ne
    obtain ⟨a,aj,p,q,pq,ct⟩ := decomp t tp ne
    exact ⟨a,(graph a t).mpr ⟨aj,tp,p,q,pq,ct⟩⟩
  intro a t p q n m gg ap nw sc
  change Fp_at_d I w η' n q ↔ _
  obtain ⟨aj,tp,p',q',ap',ct⟩ := (graph a t).mp gg
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ap ap'
  obtain ⟨p',pc,q',qd,ap'⟩ := (joint.pair a).mp aj
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ap ap'
  refine ⟨fun qn => push pc nw qn sc ct,?_⟩
  intro ah
  obtain ⟨n',n'w,qn⟩ := (tail.conditions q).mp qd
  obtain ⟨m',m'w,suc,_,_⟩ := steel_cons_level Z hw empty n'w qn.function qn.domain ct
  have e : m' = m := (push pc n'w qn suc ct).domain.eq Z.1 ah.domain
  have eq := sc.predecessor_eq Z.1 (hw.members_areOrdinals K n nw) (e ▸ suc)
  exact eq ▸ qn

#print axioms gh_steel_collapse_drop_first
end UltimateL.Intro.RankMarker
