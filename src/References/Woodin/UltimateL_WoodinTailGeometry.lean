import UltimateL_BoundedLevyRows
import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension
import YesMetaZFC.Model.Forcing.TwoStep.ProductExtension

/-! # Exact finite-graph Lévy factors

Unlike a presentation by block sequences, the conditions here are the
particular finite graphs of the ordinary Lévy forcing used in §3.7.
The two graph components are literal restrictions to disjoint coordinates.

This is the reusable geometry from the repository’s main-branch `UltimateL_LevyOrdinaryTail` and two elementary initial-carrier lemmas, kept separate from the countable-tower clients.
-/

namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section InitialCarriers
variable {w α δ K₀ P₀ U₀ K P U : M.Domain}
    (low : Levy Z w α K₀ P₀ U₀) (high : Levy Z w δ K P U)
include low high

/-- Every finite condition at the shorter ordinal is literally a condition
at the larger ordinal. -/
private theorem initial_carrier (incl : M.MemberSubset α δ) :
    M.MemberSubset P₀ P := by
  intro p hp
  obtain ⟨fn,values⟩ := (low.conditions p).mp hp
  have vals : LevyValues w δ p := by
    intro x y ent
    obtain ⟨β,bα,n,nw,code,yβ⟩ := values x y ent
    exact ⟨β,incl β bα,n,nw,code,yβ⟩
  refine (high.conditions p).mpr ⟨⟨⟨fn.1.1,?_⟩,fn.2⟩,vals⟩
  intro x y ent
  obtain ⟨β,bα,n,nw,code⟩ := (low.positions x).mp (fn.1.2 x y ent).1
  exact ⟨(high.positions x).mpr ⟨β,incl β bα,n,nw,code⟩,
    incl y (fn.1.2 x y ent).2⟩


omit high in
/-- Weaker graphs stay at the same initial height. -/
private theorem initial_weaken {p q : M.Domain} (hp : M.mem p P₀) (sub : M.MemberSubset q p) :
    M.mem q P₀ := by
  obtain ⟨fn,v⟩ := (low.conditions p).mp hp
  refine (low.conditions q).mpr ⟨⟨pfn_subset_l I fn.1 sub,ZF.finite_subset_l I Z fn.2 sub⟩,?_⟩
  rintro x y ⟨a,pa,ha⟩
  exact v x y ⟨a,pa,sub a ha⟩


end InitialCarriers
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

section TailProducts

omit low high tail

variable {a k b Ka Pa Ua Kk Pk Uk Kb Pb Ub Bm Sm Br Sr Bf Sf : M.Domain}

private theorem front_mono {x K₁ K₂ : M.Domain} (sub : M.MemberSubset K₁ K₂) :
    FrontCell K₁ x → FrontCell K₂ x := by
  rintro ⟨p,hp,y,xy⟩
  exact ⟨p,sub p hp,y,xy⟩

/-- The full ordinary tail factors into its middle and last pieces by
literal graph union. In particular, at `b = k+1`, the second factor is
the single row at `k`. The ground union map is onto and reflects order. -/
theorem ordinary_tail_two_factors
    (base : Levy Z w a Ka Pa Ua) (middle : Levy Z w k Kk Pk Uk)
    (big : Levy Z w b Kb Pb Ub)
    (mid : OrdinaryTail Ka Pk Bm Sm) (row : OrdinaryTail Kk Pb Br Sr)
    (full : OrdinaryTail Ka Pb Bf Sf) (ok : M.IsOrdinal k)
    (ak : M.MemberSubset a k) (kb : M.MemberSubset k b) (hw : M.IsOmega w) :
    ∃ J V F, Prod_d Z Bm Sm Br Sr J V ∧ Cond_order_d M J V J ∧
      Dmap_d J V J Bf Sf Bf F ∧
      (∀ d r, Entry_d M d r F ↔ M.mem d J ∧ ∃ q t, KPair_d M d q t ∧ JoinGraphs q t r) ∧
      ∀ r, M.mem r Bf → ∃ d, Entry_d M d r F := by
  have zf := Z
  have coords : M.MemberSubset Ka Kk := by
    intro x hx
    obtain ⟨γ,hγ,n,hn,pair⟩ := (base.positions x).mp hx
    exact (middle.positions x).mpr ⟨γ,ak γ hγ,n,hn,pair⟩
  have combine q t (hq : M.mem q Bm) (ht : M.mem t Br) :
      ∃ r, M.mem r Bf ∧ JoinGraphs q t r := by
    obtain ⟨r,hr,join⟩ := ordinary_join C middle big row kb hw ((mid.conditions q).mp hq).1 ht
    refine ⟨r,(full.conditions r).mpr ⟨hr,fun x hx old => ?_⟩,join⟩
    exact ((join x).mp hx).elim
      (fun h => ((mid.conditions q).mp hq).2 x h old)
      (fun h => ((row.conditions t).mp ht).2 x h (front_mono coords old))
  obtain ⟨J,V,prod,OP⟩ := product_order_l Z (mid.poset C) (row.poset C)
  letₛ (point) F := ⟪d ∈ J ↦ r ∈ Bf | ∃ q t, KPair_d(d,q,t) ∧ JoinGraphs(q,t,r)⟫ using I with fn, graph
  case value =>
    intro d hd
    obtain ⟨q,hq,t,ht,qt⟩ := (prod.pair d).mp hd
    obtain ⟨r,hr,joined⟩ := combine q t hq ht
    refine ⟨r,hr,⟨q,t,qt,joined⟩,fun r' ⟨q',t',qt',joined'⟩ => ?_⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qt qt'
    exact join_unique C joined joined'
  have mapped d d' r r' (dr : Entry_d M d r F) (dr' : Entry_d M d' r' F) :
      Entry_d M r r' Sf ↔ Entry_d M d d' V := by
    obtain ⟨hd,q,t,qt,joined⟩ := (graph d r).mp dr
    obtain ⟨hd',q',t',qt',joined'⟩ := (graph d' r').mp dr'
    obtain ⟨hq,ht⟩ := prod.components_l Z hd qt
    obtain ⟨hq',ht'⟩ := prod.components_l Z hd' qt'
    have hr := fn.output_mem_of_pairMember dr
    have hr' := fn.output_mem_of_pairMember dr'
    have hqP := ((mid.conditions q).mp hq).1
    have hqP' := ((mid.conditions q').mp hq').1
    have hrP := ((full.conditions r).mp hr).1
    have hrP' := ((full.conditions r').mp hr').1
    have bigOrder : Entry_d M r r' Sf ↔ Entry_d M r r' Ub :=
      ⟨fun h => (big.order r r').mpr ⟨hrP,hrP',((full.order r r').mp h).2.2⟩,
        fun h => (full.order r r').mpr ⟨hr,hr',((big.order r r').mp h).2.2⟩⟩
    have midOrder : Entry_d M q q' Uk ↔ Entry_d M q q' Sm :=
      ⟨fun h => (mid.order q q').mpr ⟨hq,hq',((middle.order q q').mp h).2.2⟩,
        fun h => (middle.order q q').mpr ⟨hqP,hqP',((mid.order q q').mp h).2.2⟩⟩
    exact bigOrder.trans ((ordinary_join_order C middle big row hqP hqP' ht ht' hrP hrP' joined joined').trans
      ((and_congr midOrder Iff.rfl).trans (prod.pair_order_l Z hd hd' qt qt').symm))
  have onto r (hr : M.mem r Bf) : ∃ d, Entry_d M d r F := by
    obtain ⟨hrP,outside⟩ := (full.conditions r).mp hr
    obtain ⟨q,t,hq,ht,joined⟩ := ordinary_split C middle big row ok hrP
    have hqB := (mid.conditions q).mpr ⟨hq,fun x hx => outside x ((joined x).mpr (.inl hx))⟩
    obtain ⟨d,qt⟩ := (I).total q t
    have hd := (prod.pair d).mpr ⟨q,hqB,t,ht,qt⟩
    exact ⟨d,(graph d r).mpr ⟨hd,q,t,qt,joined⟩⟩
  have nz {x A : M.Domain} (hx : M.mem x A) : x ≠ A :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) A (eq ▸ hx)
  have map : Dmap_d J V J Bf Sf Bf F := dmap_of_order_l (full.poset C)
    (fun d hd _ => (fn.2.2 d hd).imp fun _ h => h.2)
    (fun _ _ dr => ⟨⟨fn.input_mem_of_pairMember dr,nz (fn.input_mem_of_pairMember dr)⟩,
      fn.output_mem_of_pairMember dr,nz (fn.output_mem_of_pairMember dr)⟩)
    fn.1.2 mapped (fun r hr _ => (onto r hr).imp fun _ h => ⟨r,h,(full.poset C).refl r hr⟩)
  exact ⟨J,V,F,prod,OP,map,graph,onto⟩


end TailProducts
end UltimateL.Intro.WeakCollapse.OrdinaryTailProof
