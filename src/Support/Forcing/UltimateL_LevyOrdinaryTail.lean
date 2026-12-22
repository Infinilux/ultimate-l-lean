import UltimateL_LevyInitialSegments
import YesMetaZFC.Model.Forcing.TwoStep.ProductExtension

/-! # Exact finite-graph Lévy factors

Unlike a presentation by block sequences, the conditions here are the
particular finite graphs of the ordinary Lévy forcing used in §3.7.
The two graph components are literal restrictions to disjoint coordinates.
-/

namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate FrontCell / frontCell_m (K₀ a) in M :=
  ⟪∃ x ∈ K₀, ∃ y, kpair_sat_l(a,x,y)⟫

set_predicate JoinGraphs / joinGraphs_m (q t r) in M :=
  ⟪∀ a, a ∈ r ↔ a ∈ q ∨ a ∈ t⟫

structure OrdinaryTail (K₀ P B S : M.Domain) : Prop where
  conditions : ∀ t, M.mem t B ↔ M.mem t P ∧ ∀ a, M.mem a t → ¬ FrontCell K₀ a
  order : ∀ t v, Entry_d M t v S ↔ M.mem t B ∧ M.mem v B ∧ M.MemberSubset v t

include C in
theorem ordinary_tail_exists (K₀ P : M.Domain) :
    ∃ B S, OrdinaryTail K₀ P B S := by
  have zf := Z
  obtainₛ B, carrier := ⟪t ∈ P | ∀ a ∈ t, ¬ FrontCell(K₀,a)⟫
  obtainₛ S, _rel, ord := ⟪t, v ∈ B | v ⊆ t⟫ using (I)
  exact ⟨B,S,carrier,ord⟩

include C in
theorem OrdinaryTail.poset {K₀ P B S : M.Domain} (tail : OrdinaryTail K₀ P B S) :
    Cond_order_d M B S B where
  refl t ht := (tail.order t t).mpr ⟨ht,ht,fun _ ha => ha⟩
  trans t v p ht _ hp tv vp := (tail.order t p).mpr
    ⟨ht,hp,fun a ha => ((tail.order t v).mp tv).2.2 a (((tail.order v p).mp vp).2.2 a ha)⟩
  zero p _ rel := (KP.mem_irrefl_d (ZF.modelsKP Z) B ((tail.order p B).mp rel).2.1).elim

omit C in
private theorem front_cell_iff {K₀ a x y : M.Domain} (h : KPair_d M a x y) :
    FrontCell K₀ a ↔ M.mem x K₀ := by
  exact ⟨fun ⟨x',hx,y',h'⟩ => (kpair_injective_l M h h').1.symm ▸ hx,
    fun hx => ⟨x,hx,y,h⟩⟩

variable {w α β K₀ P₀ U₀ K P U B S : M.Domain}
variable (low : Levy Z w α K₀ P₀ U₀) (high : Levy Z w β K P U)
variable (tail : OrdinaryTail K₀ P B S)
include low

/-- Every cell of a short condition belongs to the initial coordinates. -/
theorem old_front {q a : M.Domain} (hq : M.mem q P₀) (ha : M.mem a q) :
    FrontCell K₀ a := by
  have fn := ((low.conditions q).mp hq).1
  obtain ⟨x,y,pair⟩ := fn.1.1.1 a ha
  exact ⟨x,(fn.1.2 x y ⟨a,pair,ha⟩).1,y,
    (prep_kpair_iff_l Z.1 I _ _ _).mp pair⟩

include high tail

/-- Partition a high condition into exactly its old and its tail cells. -/
theorem ordinary_split (oa : M.IsOrdinal α) {r : M.Domain} (hr : M.mem r P) :
    ∃ q t, M.mem q P₀ ∧ M.mem t B ∧ JoinGraphs q t r := by
  classical
  have zf := Z
  obtainₛ q, qread := ⟪a ∈ r | FrontCell(K₀,a)⟫
  obtainₛ t, tread := ⟪a ∈ r | ¬ FrontCell(K₀,a)⟫
  have qsub : M.MemberSubset q r := fun a ha => ((qread a).mp ha).1
  obtain ⟨fn,values⟩ := (high.conditions r).mp hr
  have valq : LevyValues w α q := by
    rintro x y ⟨a,pa,ha⟩
    obtain ⟨ar,cell⟩ := (qread a).mp ha
    obtain ⟨γ,gβ,n,nw,code,yγ⟩ := values x y ⟨a,pa,ar⟩
    obtain ⟨ξ,xα,k,kw,code'⟩ := (low.positions x).mp ((front_cell_iff pa).mp cell)
    have eq := (kpair_injective_l M code ((prep_kpair_iff_l Z.1 I _ _ _).mp code')).1
    exact ⟨γ,eq.symm ▸ xα,n,nw,code,yγ⟩
  have qfn : Fn_d I w K₀ α q := by
    refine ⟨⟨(pfn_subset_l I fn.1 qsub).1,?_⟩,ZF.finite_subset_l I Z fn.2 qsub⟩
    rintro x y ⟨a,pa,ha⟩
    obtain ⟨γ,gα,n,nw,code,yγ⟩ := valq x y
      ⟨a,(prep_kpair_iff_l Z.1 I _ _ _).mp pa,ha⟩
    exact ⟨(low.positions x).mpr ⟨γ,gα,n,nw,(prep_kpair_iff_l Z.1 I _ _ _).mpr code⟩,
      oa.transitive γ gα y yγ⟩
  refine ⟨q,t,(low.conditions q).mpr ⟨qfn,valq⟩,(tail.conditions t).mpr ⟨
    initial_weaken C high hr (fun a ha => ((tread a).mp ha).1),
    fun a ha => ((tread a).mp ha).2⟩,?_⟩
  intro a
  exact ⟨fun ha => if cell : FrontCell K₀ a then .inl ((qread a).mpr ⟨ha,cell⟩)
    else .inr ((tread a).mpr ⟨ha,cell⟩),
    fun h => h.elim (fun x => ((qread a).mp x).1) (fun x => ((tread a).mp x).1)⟩

omit C low high tail in
private theorem join_unique (C : M.Models ZFC) {q t r r' : M.Domain}
    (h : JoinGraphs q t r) (h' : JoinGraphs q t r') : r = r' :=
  Z.1.eq_of_same_members r r' (fun a => (h a).trans (h' a).symm)

omit C low high in
theorem join_front {q t r a : M.Domain} (ht : M.mem t B)
    (joined : JoinGraphs q t r) (cell : FrontCell K₀ a) :
    M.mem a r ↔ M.mem a q :=
  ⟨fun h => ((joined a).mp h).elim id (fun ha => (((tail.conditions t).mp ht).2 a ha cell).elim),
    fun h => (joined a).mpr (.inl h)⟩

omit high tail in
theorem join_tail {q t r a : M.Domain} (hq : M.mem q P₀)
    (joined : JoinGraphs q t r) (cell : ¬ FrontCell K₀ a) :
    M.mem a r ↔ M.mem a t :=
  ⟨fun h => ((joined a).mp h).elim (fun ha => (cell (old_front C low hq ha)).elim) id,
    fun h => (joined a).mpr (.inr h)⟩

/-- Any pair of old and disjoint-tail conditions has its literal union
in the original high Lévy poset. -/
theorem ordinary_join (incl : M.MemberSubset α β) (hw : M.IsOmega w)
    {q t : M.Domain} (hq : M.mem q P₀) (ht : M.mem t B) :
    ∃ r, M.mem r P ∧ JoinGraphs q t r := by
  have zf := Z
  obtainₛ r, joined := ⟪q ∪ t⟫
  have qt : Agree_d I q t := by
    rintro x y z ⟨a,pa,ha⟩ ⟨b,pb,hb⟩
    have cell := (front_cell_iff ((prep_kpair_iff_l Z.1 I _ _ _).mp pa)).mp (old_front C low hq ha)
    have no := ((tail.conditions t).mp ht).2 b hb
    exact (no ((front_cell_iff ((prep_kpair_iff_l Z.1 I _ _ _).mp pb)).mpr cell)).elim
  obtain ⟨s,⟨hs,_,sq⟩,st⟩ := compatible_of_agree C hw high
    (initial_carrier C low high incl q hq) ((tail.conditions t).mp ht).1 qt
  have sub : M.MemberSubset r s := fun a ha => ((joined a).mp ha).elim
    (((high.order s q).mp sq).2.2 a) (((high.order s t).mp st).2.2 a)
  exact ⟨r,initial_weaken C high hs sub,joined⟩

/-- Ordinary Lévy order is literally coordinatewise order under partition. -/
private theorem ordinary_join_order {q q' t t' r r' : M.Domain}
    (hq : M.mem q P₀) (hq' : M.mem q' P₀) (ht : M.mem t B) (ht' : M.mem t' B)
    (hr : M.mem r P) (hr' : M.mem r' P)
    (joined : JoinGraphs q t r) (joined' : JoinGraphs q' t' r') :
    Entry_d M r r' U ↔ Entry_d M q q' U₀ ∧ Entry_d M t t' S := by
  constructor
  · intro rr
    have sub := ((high.order r r').mp rr).2.2
    refine ⟨(low.order q q').mpr ⟨hq,hq',?_⟩,(tail.order t t').mpr ⟨ht,ht',?_⟩⟩
    · intro a ha
      exact (join_front tail ht joined (old_front C low hq' ha)).mp
        (sub a ((joined' a).mpr (.inl ha)))
    · intro a ha
      exact (join_tail C low hq joined (((tail.conditions t').mp ht').2 a ha)).mp
        (sub a ((joined' a).mpr (.inr ha)))
  · rintro ⟨qq,tt⟩
    refine (high.order r r').mpr ⟨hr,hr',?_⟩
    intro a ha
    apply (joined a).mpr
    exact ((joined' a).mp ha).elim (fun h => .inl (((low.order q q').mp qq).2.2 a h))
      (fun h => .inr (((tail.order t t').mp tt).2.2 a h))

/-- The higher ordinary Lévy poset is the ground product of the exact
initial poset and the disjoint-coordinate tail. The dense map is onto. -/
theorem ordinary_tail_factor (oa : M.IsOrdinal α) (incl : M.MemberSubset α β)
    (hw : M.IsOmega w) :
    ∃ J V F, Prod_d Z P₀ U₀ B S J V ∧ Cond_order_d M J V J ∧
      Dmap_d J V J P U P F ∧
      (∀ d r, Entry_d M d r F ↔ M.mem d J ∧ ∃ q t, KPair_d M d q t ∧ JoinGraphs q t r) ∧
      ∀ r, M.mem r P → ∃ d, Entry_d M d r F := by
  have zf := Z
  obtain ⟨J,V,prod,OP⟩ := product_order_l Z (Levy.poset Z low) (tail.poset C)
  letₛ (point) F := ⟪d ∈ J ↦ r ∈ P | ∃ q t, KPair_d(d,q,t) ∧ JoinGraphs(q,t,r)⟫ using I with fn, graph
  case value =>
    intro d hd
    obtain ⟨q,hq,t,ht,qt⟩ := (prod.pair d).mp hd
    obtain ⟨r,hr,joined⟩ := ordinary_join C low high tail incl hw hq ht
    refine ⟨r,hr,⟨q,t,qt,joined⟩,fun r' ⟨q',t',qt',joined'⟩ => ?_⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qt qt'
    exact join_unique C joined joined'
  have mapped d d' r r' (dr : Entry_d M d r F) (dr' : Entry_d M d' r' F) :
      Entry_d M r r' U ↔ Entry_d M d d' V := by
    obtain ⟨hd,q,t,qt,joined⟩ := (graph d r).mp dr
    obtain ⟨hd',q',t',qt',joined'⟩ := (graph d' r').mp dr'
    obtain ⟨hq,ht⟩ := prod.components_l Z hd qt
    obtain ⟨hq',ht'⟩ := prod.components_l Z hd' qt'
    exact (ordinary_join_order C low high tail hq hq' ht ht'
      (fn.output_mem_of_pairMember dr) (fn.output_mem_of_pairMember dr') joined joined').trans
      (prod.pair_order_l Z hd hd' qt qt').symm
  have onto r (hr : M.mem r P) : ∃ d, Entry_d M d r F := by
    obtain ⟨q,t,hq,ht,joined⟩ := ordinary_split C low high tail oa hr
    obtain ⟨d,qt⟩ := (I).total q t
    have hd := (prod.pair d).mpr ⟨q,hq,t,ht,qt⟩
    exact ⟨d,(graph d r).mpr ⟨hd,q,t,qt,joined⟩⟩
  have nz {x A : M.Domain} (hx : M.mem x A) : x ≠ A :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) A (eq ▸ hx)
  have map : Dmap_d J V J P U P F := dmap_of_order_l (Levy.poset Z high)
    (fun d hd _ => (fn.2.2 d hd).imp fun _ h => h.2)
    (fun _ _ dr => ⟨⟨fn.input_mem_of_pairMember dr,nz (fn.input_mem_of_pairMember dr)⟩,
      fn.output_mem_of_pairMember dr,nz (fn.output_mem_of_pairMember dr)⟩)
    fn.1.2 mapped (fun r hr _ => (onto r hr).imp fun _ h => ⟨r,h,(Levy.poset Z high).refl r hr⟩)
  exact ⟨J,V,F,prod,OP,map,graph,onto⟩

section Stage

omit low high tail
variable {E : Structure.{u}} (ZE : E.Models ZF) (e : FullMap M E)
variable {δ : M.Domain} (s : InitialGeneric C w δ)
local_alias "Old" => extension_l M Z s.carrier s.order s.carrier s.filter
local_alias "O₀" => Levy.poset Z s.levy
local_alias "ZO" => preserves_zf_l O₀ Z s.generic

include ZE in
/-- Turn an actual tower-visible generic for the disjoint ordinary tail
over the old collapse extension into a higher ordinary stage. The old
filter is literally its restriction, the stage is tower-visible, and
the entire two-step extension is preserved over the original ground. -/
theorem ordinary_tail_stage (high : Levy Z w β K P U)
    (tail : OrdinaryTail s.coord P B S)
    (ob : M.IsOrdinal β) (bδ : M.mem β δ)
    (incl : M.MemberSubset s.height β) (hw : M.IsOmega w)
    {H A : E.Domain}
    (oldRead : ∀ x, E.mem x H ↔ ∃ p, s.filter p ∧ e.map p = x)
    (tailSub : E.MemberSubset A (e.map B))
    (j : FullMap M Old)
    (jg : ∀ x, Gval_d M s.carrier s.order s.carrier s.filter x (j.map x))
    (g : Generic_d Old (j.map B) (j.map S) (j.map B)
      (Em_generic_d j.map (fun p => E.mem (e.map p) A))) :
    ∃ t : InitialGeneric C w δ, t.height = β ∧ InitialGeneric.Extends C (s := s) (t := t) ∧
      (∃ T : E.Domain, ∀ x, E.mem x T ↔ ∃ p, t.filter p ∧ e.map p = x) ∧
      Miso_over_d (extension_l M Z t.carrier t.order t.carrier t.filter)
        (extension_l Old ZO (j.map B) (j.map S) (j.map B)
          (Em_generic_d j.map (fun p => E.mem (e.map p) A)))
        (Gval_d M t.carrier t.order t.carrier t.filter)
        (fun x => Gval_d Old (j.map B) (j.map S) (j.map B)
          (Em_generic_d j.map (fun p => E.mem (e.map p) A)) (j.map x)) := by
  let G := Em_generic_d j.map (fun p => E.mem (e.map p) A)
  have gmem (p : M.Domain) : G (j.map p) ↔ E.mem (e.map p) A :=
    ⟨fun ⟨p',hp',eq⟩ => j.inj eq ▸ hp',fun hp => ⟨p,hp,rfl⟩⟩
  obtain ⟨J,V,F,prod,OP,map,graph,_⟩ := ordinary_tail_factor C s.levy high tail s.ord incl hw
  obtain ⟨b,hb,top⟩ := Levy.top Z hw s.levy
  obtain ⟨p,gp⟩ := s.generic.inhabited
  have accepted := s.generic.upward p b gp hb (top p (s.generic.proper p gp).1)
  have checks x n (ck : Check_d M b x n) : Qval_d M s.carrier s.order s.carrier s.filter n (j.map x) := by
    have name := check_name_l M (check_range_l M Z) hb ck
    obtain ⟨v,value⟩ := name_value_l (R := s.order) (z := s.carrier) (U := s.filter) name
    have base : Gval_d M s.carrier s.order s.carrier s.filter x v := ⟨b,n,accepted,ck,value⟩
    exact base.unique_l O₀ Z s.generic (jg x) ▸ value
  have LT := tail.poset C
  have tailOrder := image_cond_order_l (ZF.modelsKP Z) ZO.1 j.map j.inj j.full LT
  obtain ⟨pg,iso⟩ := prod.extension_l Z O₀ LT OP top s.generic accepted j.map checks
    (fun _ _ _ _ => Iff.rfl) tailOrder g
  obtain ⟨z,hz,topZ⟩ := Levy.top Z hw high
  obtain ⟨whole,comp⟩ := map.push_extension_l Z OP (Levy.poset Z high) hz topZ pg
  let W := Push_generic_d P U F (Prod_generic_d Z J j.map G)
  let t : InitialGeneric C w δ := ⟨β,K,P,U,high,ob,bδ,W,whole⟩
  refine ⟨t,rfl,⟨incl,?_⟩,?_,comp.symm_l.trans_l iso⟩
  · intro p hp
    constructor
    · intro gp
      have hpP := initial_carrier C s.levy high incl p hp
      obtain ⟨x,gx⟩ := g.inhabited
      obtain ⟨a,ha,eq⟩ := (j.full B x).mp (g.proper x gx).1
      have ga : G (j.map a) := eq.symm ▸ gx
      obtain ⟨d,da⟩ := (I).total p a
      have hd := (prod.pair d).mpr ⟨p,hp,a,ha,da⟩
      obtain ⟨r,hr,join⟩ := ordinary_join C s.levy high tail incl hw hp ha
      exact ⟨hpP,d,r,⟨hd,p,a,da,gp,ga⟩,(graph d r).mpr ⟨hd,p,a,da,join⟩,
        (high.order r p).mpr ⟨hr,hpP,fun x hx => (join x).mpr (.inl hx)⟩⟩
    · rintro ⟨_,d,r,⟨hd,q,a,da,gq,_⟩,dr,rp⟩
      obtain ⟨_,q',a',da',join⟩ := (graph d r).mp dr
      obtain ⟨eqQ,eqA⟩ := kpair_injective_l M da' da
      subst q' a'
      have ha := (prod.components_l Z hd da).2
      refine s.generic.upward q p gq hp ((s.levy.order q p).mpr ⟨(s.generic.proper q gq).1,hp,?_⟩)
      intro x hx
      exact (join_front tail ha join (old_front C s.levy hp hx)).mp (((high.order r p).mp rp).2.2 x hx)
  · have extE := ZE.1
    let P' := e.map P
    let J' := e.map J
    let F' := e.map F
    let U' := e.map U
    obtainₛ T, read := ⟪x ∈ P' | ∃ q ∈ H, ∃ a ∈ A, ∃ d ∈ J', ∃ y ∈ P',
      kpair_sat_l(d,q,a) ∧ entry_sat_l(d,y,F') ∧ entry_sat_l(y,x,U')⟫
    have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1
    have kp (d q a : M.Domain) : KPair_d M d q a ↔ KPair_d E (e.map d) (e.map q) (e.map a) :=
      image_kpair_iff_l (ZF.modelsKP Z) ZE.1 e.map e.inj e.full
    refine ⟨T,fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨hxP,q,hq,a,ha,d,hd,y,hy,qad,dy,yx⟩ := (read x).mp hx
      obtain ⟨p,hp,rfl⟩ := (e.full P x).mp hxP
      obtain ⟨q,gq,rfl⟩ := (oldRead q).mp hq
      obtain ⟨a',ha',rfl⟩ := (e.full B a).mp (tailSub a ha)
      obtain ⟨d,hd₀,rfl⟩ := (e.full J d).mp hd
      obtain ⟨y,hy,rfl⟩ := (e.full P y).mp hy
      exact ⟨p,⟨hp,d,y,⟨hd₀,q,a',(kp _ _ _).mpr qad,gq,(gmem a').mpr ha⟩,
        (edge _ _ _).mpr dy,(edge _ _ _).mpr yx⟩,rfl⟩
    · rintro ⟨p,⟨hp,d,y,⟨hd,q,a,pair,gq,ga⟩,dy,yp⟩,rfl⟩
      have hy := (map.domain d y dy).2.1
      exact (read (e.map p)).mpr ⟨e.mem.mpr hp,e.map q,(oldRead _).mpr ⟨q,gq,rfl⟩,
        e.map a,(gmem a).mp ga,e.map d,e.mem.mpr hd,e.map y,e.mem.mpr hy,(kp _ _ _).mp pair,
        (edge _ _ _).mp dy,(edge _ _ _).mp yp⟩

end Stage

#print axioms ordinary_tail_factor
#print axioms ordinary_tail_stage

end UltimateL.Sealing.Levy

