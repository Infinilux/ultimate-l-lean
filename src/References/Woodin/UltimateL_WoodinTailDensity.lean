import UltimateL_WoodinTailRow
import YesMetaZFC.SetTheory.Pmax.Prep.MAIterand

/-! # Absorption into all ordinary coordinates of a bounded tail
A finite ground graph supported below κ has cardinal bound κ. A product
of those middle coordinates with the sequence collapse is therefore a
κ-sized collapse of κ. This gives an actual dense graph, globally, from
one sequence collapse into that product.
This is the reusable geometry from the repository’s main-branch `UltimateL_LevyTailAbsorption`, kept separate from the countable-tower clients.
-/

namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Maximality UltimateL.Intro

universe u v
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem ordinary_middle_size {w κ K P U K₀ B S : M.Domain} (hw : M.IsOmega w)
    (card : M.IsInfiniteCardinal I w κ) (levy : Levy Z w κ K P U)
    (middle : OrdinaryTail K₀ P B S) : M.CardinalLessOrEqual I B κ := by
  have id := ZF.exists_inclusionInjection Z I (fun (x : M.Domain) (h : M.mem x κ) => h)
  have kSize := ZF.infinite_product_l I Z hw card id card.2 levy.positions
  obtain ⟨X,cart⟩ := ZF.exists_cartesianProduct Z I K κ
  have size := ZF.infinite_product_l I Z hw card kSize id cart
  apply finite_subsets_card_le_l I Z hw card size
  intro p hp
  have fn := ((levy.conditions p).mp ((middle.conditions p).mp hp).1).1
  refine ⟨?_,fn.2⟩
  intro a ha
  obtain ⟨x,y,code⟩ := fn.1.1.1 a ha
  obtain ⟨hx,hy⟩ := fn.1.2 x y ⟨a,code,ha⟩
  exact (cart a).mpr ⟨x,hx,y,hy,code⟩

theorem middle_top {w κ K P U K₀ B S : M.Domain} (hw : M.IsOmega w)
    (levy : Levy Z w κ K P U) (tail : OrdinaryTail K₀ P B S) :
    ∃ b, M.mem b B ∧ ∀ q, M.mem q B → Entry_d M q b S := by
  obtain ⟨b,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have hb : M.mem b B := (tail.conditions b).mpr ⟨(levy.conditions b).mpr
    ⟨ZF.fn_empty_l I Z hw empty,fun _ _ ⟨x,_,hx⟩ => (empty _ hx).elim⟩,
    fun a ha => (empty a ha).elim⟩
  exact ⟨b,hb,fun p hp => (tail.order p b).mpr ⟨hp,hb,fun a ha => (empty a ha).elim⟩⟩

/-- The bounded middle coordinates times the actual sequence collapse
are absorbed by one sequence collapse. Both carrier and order on the
source are the specified ones; the dense graph does not depend on a
choice of generic filter. -/
theorem middle_sequence_dense {w κ K P U K₀ B S A T J V : M.Domain}
    (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (levy : Levy Z w κ K P U) (middle : OrdinaryTail K₀ P B S)
    (space : Fseq_space_d I w κ A) (seqOrder : Cond_order_d M A T A)
    (ord : ∀ s t, Entry_d M s t T ↔ M.mem s A ∧ M.mem t A ∧ M.MemberSubset t s)
    (prod : Prod_d Z B S A T J V) (OP : Cond_order_d M J V J) :
    ∃ F, Dmap_d A T A J V J F := by
  have infinite : M.IsInfiniteCardinal I w κ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive w card.2)⟩
  have bound := ZF.infinite_product_l I Z hw infinite (ordinary_middle_size C hw infinite levy middle)
    (ZF.fseq_bound_l I Z hw infinite (ZF.exists_inclusionInjection Z I (fun _ h => h)) space) prod.pair
  obtain ⟨b,hb,top⟩ := middle_top C hw levy middle
  obtain ⟨t,empty,tw⟩ := hw.1.1
  have ht := (space t).mpr ⟨t,tw,ds_empty_fun_l I empty⟩
  have topT q (hq : M.mem q A) := (ord q t).mpr ⟨hq,ht,fun a ha => (empty a ha).elim⟩
  obtain ⟨p,bp⟩ := I.total b t
  obtain ⟨hp,topP⟩ := prod.top_l Z hb ht top topT bp
  have collapse := prod.right_collapses_l Z (middle.poset C) seqOrder OP hb top
    (fseq_psurj_l Z hw space ord ⟨w,card.2⟩) hp
  have nz {x X : M.Domain} (hx : M.mem x X) : x ≠ X :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) X (eq ▸ hx)
  obtain ⟨d,W,Y,f,hd,pd,cw,cy,name⟩ := collapse.name_l C OP hp (nz hp)
  obtain ⟨J',A',T',F,cone,_,sp',ord',_,map⟩ := kripke_map_l C OP hw card bound name hd pd cw cy
  have eqJ : J' = J := Z.1.eq_of_same_members _ _ (fun q => (cone q).trans
    ⟨And.left,fun hq => ⟨hq,nz hq,topP q hq⟩⟩)
  subst J'
  have eqA : A' = A := Z.1.eq_of_same_members _ _ (fun s => (sp' s).trans (space s).symm)
  subst A'
  have same s t := (ord' s t).trans (ord s t).symm
  exact ⟨F,⟨map.total,map.domain,map.functional,
    fun p q x y px qy pq => map.mono p q x y px qy ((same p q).mpr pq),
    fun p q x y px qy xy => by
      obtain ⟨r,rp,rq⟩ := map.compat p q x y px qy xy
      exact ⟨r,⟨rp.1,rp.2.1,(same r p).mp rp.2.2⟩,(same r q).mp rq⟩,
    map.dense⟩⟩

include C in
theorem product_map_right {Q R A T B S J V J' V' F : M.Domain}
    (O : Cond_order_d M Q R Q)
    (small : Prod_d Z Q R A T J V) (large : Prod_d Z Q R B S J' V')
    (right : Dmap_d A T A B S B F) : ∃ H, Dmap_d J V J J' V' J' H := by
  have zf := Z
  have nz {x X : M.Domain} (hx : M.mem x X) : x ≠ X :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) X (eq ▸ hx)
  obtainₛ (point) H, fn, graph := ⟪p ∈ J ↦ d ∈ J' | ∃ q a b,
    kpair_sat_l(p,q,a) ∧ kpair_sat_l(d,q,b) ∧ entry_sat_l(a,b,F)⟫ using I
  case value =>
    intro p hp
    obtain ⟨q,hq,a,ha,pa⟩ := (small.pair p).mp hp
    obtain ⟨b,ab⟩ := right.total a ha (nz ha)
    obtain ⟨d,db⟩ := I.total q b
    refine ⟨d,(large.pair d).mpr ⟨q,hq,b,(right.domain a b ab).2.1,db⟩,⟨q,a,b,pa,db,ab⟩,?_⟩
    rintro d' ⟨q',a',b',pa',db',ab'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
    cases right.functional a b b' ab ab'
    exact kpair_unique_l M Z.1 db db'
  refine ⟨H,⟨fun p hp _ => (fn.2.2 p hp).imp (fun _ h => h.2),
    fun _ _ pd => ⟨⟨fn.input_mem_of_pairMember pd,nz (fn.input_mem_of_pairMember pd)⟩,
      fn.output_mem_of_pairMember pd,nz (fn.output_mem_of_pairMember pd)⟩,fn.1.2,?_,?_,?_⟩⟩
  · intro p p' d d' pd pd' rel
    obtain ⟨hp,q,a,b,pa,db,ab⟩ := (graph p d).mp pd
    obtain ⟨hp',q',a',b',pa',db',ab'⟩ := (graph p' d').mp pd'
    obtain ⟨qq,aa⟩ := (small.pair_order_l Z hp hp' pa pa').mp rel
    exact (large.pair_order_l Z (fn.output_mem_of_pairMember pd) (fn.output_mem_of_pairMember pd') db db').mpr
      ⟨qq,right.mono a a' b b' ab ab' aa⟩
  · rintro p p' d d' pd pd' ⟨e,he,ed'⟩
    obtain ⟨hp,q,a,b,pa,db,ab⟩ := (graph p d).mp pd
    obtain ⟨hp',q',a',b',pa',db',ab'⟩ := (graph p' d').mp pd'
    obtain ⟨r,hr,c,hc,rc⟩ := (large.pair e).mp he.1
    obtain ⟨rq,cb⟩ := (large.pair_order_l Z he.1 (fn.output_mem_of_pairMember pd) rc db).mp he.2.2
    obtain ⟨rq',cb'⟩ := (large.pair_order_l Z he.1 (fn.output_mem_of_pairMember pd') rc db').mp ed'
    obtain ⟨t,ht,ta'⟩ := right.compat a a' b b' ab ab' ⟨c,⟨hc,nz hc,cb⟩,cb'⟩
    obtain ⟨u,rt⟩ := I.total r t
    have hu := (small.pair u).mpr ⟨r,hr,t,ht.1,rt⟩
    exact ⟨u,⟨hu,nz hu,(small.pair_order_l Z hu hp rt pa).mpr ⟨rq,ht.2.2⟩⟩,
      (small.pair_order_l Z hu hp' rt pa').mpr ⟨rq',ta'⟩⟩
  · intro d hd _
    obtain ⟨q,hq,b,hb,db⟩ := (large.pair d).mp hd
    obtain ⟨a,c,ac,cb⟩ := right.dense b hb (nz hb)
    obtain ⟨p,pa⟩ := I.total q a
    obtain ⟨e,ec⟩ := I.total q c
    have type := right.domain a c ac
    have hp := (small.pair p).mpr ⟨q,hq,a,type.1.1,pa⟩
    have he := (large.pair e).mpr ⟨q,hq,c,type.2.1,ec⟩
    exact ⟨p,e,(graph p e).mpr ⟨hp,q,a,c,pa,ec,ac⟩,
      (large.pair_order_l Z he hd ec db).mpr ⟨O.refl q hq,cb⟩⟩

include C in
private theorem compose_dense {P R Q S B T F H b : M.Domain}
    (first : Dmap_d P R P Q S Q F) (last : Dmap_d Q S Q B T B H)
    (O : Cond_order_d M B T B) (hb : M.mem b B) (top : ∀ p, M.mem p B → Entry_d M p b T) :
    ∃ Γ, Dmap_d P R P B T B Γ := by
  have endMap : Dmap_at_d Q S Q B T B H b :=
    ⟨last.regular_l O,last.functional,fun p q pq => ⟨(last.domain p q pq).2.1,
      (last.domain p q pq).2.2,top q (last.domain p q pq).2.1⟩,
      fun q hq => last.dense q hq.1 hq.2.1⟩
  obtain ⟨Γ,map,_⟩ := endMap.precompose_l Z first O hb
  exact ⟨Γ,⟨map.total,fun p q pq => ⟨⟨(map.domain p q pq).1,(map.domain p q pq).2.1⟩,
    (map.domain p q pq).2.2⟩,map.functional,map.mono,map.compat,
    fun p hp nz => map.dense p ⟨hp,nz,top p hp⟩⟩⟩

/-- A genuine set-coded dense map to the entire ordinary interval
[α,κ+1), not only its last row. The arbitrary coordinates in [α,κ) have
been absorbed rather than chosen independently after the fact. -/
theorem ordinary_whole_tail_dense {w α κ β Ka Pa Ua K P U Kb Pb Ub
    Bm Sm Br Sr B S A T : M.Domain}
    (base : Levy Z w α Ka Pa Ua) (middle : Levy Z w κ K P U) (high : Levy Z w β Kb Pb Ub)
    (mid : OrdinaryTail Ka P Bm Sm) (row : OrdinaryTail K Pb Br Sr)
    (full : OrdinaryTail Ka Pb B S) (hw : M.IsOmega w) (ob : M.IsOrdinal β)
    (card : M.IsUncountableCardinal I w κ) (succ : M.SuccessorOf β κ) (ak : M.MemberSubset α κ)
    (space : Fseq_space_d I w κ A) (seqOrder : Cond_order_d M A T A)
    (ord : ∀ s t, Entry_d M s t T ↔ M.mem s A ∧ M.mem t A ∧ M.MemberSubset t s) :
    ∃ F, Dmap_d A T A B S B F := by
  have kb := ob.transitive κ succ.predecessor_mem
  obtain ⟨P₂,U₂,G,prod₂,_,join,_,_⟩ :=
    ordinary_tail_two_factors C base middle high mid row full card.1.1 ak kb hw
  obtain ⟨P₁,U₁,prod₁,O₁⟩ := product_order_l Z (mid.poset C) seqOrder
  obtain ⟨f₁,first⟩ := middle_sequence_dense C hw card middle mid space seqOrder ord prod₁ O₁
  obtain ⟨f₂,tag,_⟩ := ordinary_last_row_dense C middle high row hw ob succ ⟨w,card.2⟩ space ord
  obtain ⟨f₃,second⟩ := product_map_right C (mid.poset C) prod₁ prod₂ tag
  obtain ⟨b,hb,top⟩ := middle_top C hw high full
  obtain ⟨_,last⟩ := compose_dense C second join (full.poset C) hb top
  exact compose_dense C first last (full.poset C) hb top

include C in
/-- A forcing check map preserves these dense graphs: all coordinates of
any new-looking edge of the checked graph are pulled back to old sets.
No elementarity of the ground→extension check map is used. -/
theorem checked_dense {N : Structure.{v}} (ZN : N.Models ZF) (j : FullMap M N)
    {A R B S F : M.Domain} (d : Dmap_d A R A B S B F) :
    Dmap_d (j.map A) (j.map R) (j.map A) (j.map B) (j.map S) (j.map B) (j.map F) := by
  have entry := image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have pull {x y : N.Domain} {Γ : M.Domain} (h : Entry_d N x y (j.map Γ)) :=
    image_entry_pull_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full h
  have typed {p b : M.Domain} (h : Entry_d M p b F) := d.domain p b h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp nz
    obtain ⟨p,op,rfl⟩ := (j.full A p).mp hp
    obtain ⟨q,pq⟩ := d.total p op (fun eq => nz (congrArg j.map eq))
    exact ⟨j.map q,(entry p q F).mp pq⟩
  · intro p q h
    obtain ⟨p,q,edge,rfl,rfl⟩ := pull h
    exact ⟨⟨j.mem.mpr (typed edge).1.1,fun e => (typed edge).1.2 (j.inj e)⟩,
      j.mem.mpr (typed edge).2.1,fun e => (typed edge).2.2 (j.inj e)⟩
  · intro p x y px py
    obtain ⟨p,x,opx,rfl,rfl⟩ := pull px
    obtain ⟨p',y,opy,eq,rfl⟩ := pull py
    cases j.inj eq
    exact congrArg j.map (d.functional p x y opx opy)
  · intro p q x y px qy pq
    obtain ⟨p,x,opx,rfl,rfl⟩ := pull px
    obtain ⟨q,y,oqy,rfl,rfl⟩ := pull qy
    exact (entry x y S).mp (d.mono p q x y opx oqy ((entry p q R).mpr pq))
  · rintro p q x y px qy ⟨r,hr,ry⟩
    obtain ⟨p,x,opx,rfl,rfl⟩ := pull px
    obtain ⟨q,y,oqy,rfl,rfl⟩ := pull qy
    obtain ⟨r,rB,er⟩ := (j.full B r).mp hr.1
    subst_vars
    obtain ⟨s,hs,sq⟩ := d.compat p q x y opx oqy ⟨r,⟨rB,fun eq => hr.2.1 (congrArg j.map eq),
      (entry r x S).mpr hr.2.2⟩,(entry r y S).mpr ry⟩
    exact ⟨j.map s,⟨j.mem.mpr hs.1,fun e => hs.2.1 (j.inj e),(entry s p R).mp hs.2.2⟩,
      (entry s q R).mp sq⟩
  · intro x hx nz
    obtain ⟨x,ox,rfl⟩ := (j.full B x).mp hx
    obtain ⟨p,y,py,yx⟩ := d.dense x ox (fun eq => nz (congrArg j.map eq))
    exact ⟨j.map p,j.map y,(entry p y F).mp py,(entry y x S).mp yx⟩



end UltimateL.Intro.WeakCollapse.OrdinaryTailProof
