import UltimateL_WoodinGHLarsonConcreteCheck
import YesMetaZFC.SetTheory.Descriptive.Borel.Relabel
import YesMetaZFC.SetTheory.Card.Omega

/-! The soundness of the locally chosen Boolean cells. All conditions,
finite words, truth sets and the well-founded relation are internal.
This file does not construct the full forcing or its index map. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The actual order is strong-to-weak inclusion on nonempty conditions. -/
structure GhLarsonSetFilter (X P Q B Y G : M.Domain) : Prop where
  isFilter : GhLarsonFilterOn P Q B Y G
  condition : ∀ p, M.mem p P → M.MemberSubset p X ∧ ∃ x, M.mem x p
  strengthens : ∀ p q, M.mem p P → M.mem q P → Rd_entry_d p q Q → M.MemberSubset p q

variable {X P Q B Y G w τ y : M.Domain}

theorem gh_larson_set_filter_common (g : GhLarsonSetFilter X P Q B Y G) {p q : M.Domain}
    (pg : M.mem p G) (qg : M.mem q G) :
    ∃ r, M.mem r G ∧ M.MemberSubset r p ∧ M.MemberSubset r q := by
  obtain ⟨gP,_,_,_,dir,_⟩ := g.isFilter
  obtain ⟨r,rg,rp,rq⟩ := dir p pg q qg
  exact ⟨r,rg,g.strengthens r p (gP r rg) (gP p pg) rp,g.strengthens r q (gP r rg) (gP q qg) rq⟩

theorem gh_larson_set_filter_point (g : GhLarsonSetFilter X P Q B Y G) {p q : M.Domain}
    (pg : M.mem p G) (qg : M.mem q G) :
    ∃ x, M.mem x X ∧ M.mem x p ∧ M.mem x q := by
  obtain ⟨r,rg,rp,rq⟩ := gh_larson_set_filter_common g pg qg
  obtain ⟨rX,x,xr⟩ := g.condition r (g.isFilter.1 r rg)
  exact ⟨x,rX x xr,rp x xr,rq x xr⟩

set_predicate GhLarsonPrefixHit / ghLarsonPrefixHit_m (G y n) in M :=
  ⟪∃ p ∈ G, ∀ x ∈ p, ∀ i ∈ n, ∀ a,
    rd_entry0_sat_l(i,a,y) → rd_entry0_sat_l(i,a,x)⟫

include Z in
/-- For every internal finite prefix of the realized name, one selected
condition fixes the entire prefix. This is the model's ω induction,
not an external enumeration of the finite word. -/
theorem gh_larson_name_prefix_hit (hw : M.IsOmega w) (g : GhLarsonSetFilter X P Q B Y G)
    (yf : Fn0_d w w y) (value : GhLarsonValueOn w τ G y)
    (digits : ∀ p i a, M.mem p P → GhLarsonNamePair τ p i a →
      ∀ x, M.mem x p → Rd_entry_d i a x) :
    ∀ n, M.mem n w → GhLarsonPrefixHit G y n := by
  apply hw.induction (GhLarsonPrefixHit (M:=M) G y)
  · obtainₛ W,law := ⟪n ∈ w | GhLarsonPrefixHit(G,y,n)⟫
    exact ⟨W,law⟩
  · intro n empty
    obtain ⟨p,pg⟩ := g.isFilter.2.2.1
    exact ⟨p,pg,fun _ _ i hi _ _ => (empty i hi).elim⟩
  · rintro n nw ⟨p,pg,hp⟩ m suc
    obtain ⟨a,_,na⟩ := (fn0_function_l K yf).2.2 n nw
    obtain ⟨_,q,qg,qa⟩ := (value n a).mp na
    obtain ⟨r,rg,rp,rq⟩ := gh_larson_set_filter_common g pg qg
    refine ⟨r,rg,?_⟩
    intro x xr i im b ib
    rcases (suc i).mp im with h|eq
    · exact hp x (rp x xr) i h b ib
    · have en := Z.1.eq_of_same_members i n eq
      subst i
      have ab := (fn0_function_l K yf).1.2 n a b na ib
      exact ab ▸ digits q n a (g.isFilter.1 q qg) qa x (rq x xr)

include Z in
private theorem larson_word_agrees {n s x : M.Domain} (sf : Fn0_d n w s)
    (nw : M.mem n w) (xf : Fn0_d w w x) (yf : Fn0_d w w y) (hw : M.IsOmega w)
    (agree : ∀ i, M.mem i n → ∀ a, Rd_entry_d i a y → Rd_entry_d i a x) :
    M.MemberSubset s x ↔ M.MemberSubset s y := by
  constructor
  · intro sx u us
    obtain ⟨i,in',a,_,uia⟩ := sf.1 u us
    obtain ⟨b,_,ib⟩ := (fn0_function_l K yf).2.2 i ((hw.isOrdinal K).transitive n nw i in')
    have ab := (fn0_function_l K xf).1.2 i a b ⟨u,uia,sx u us⟩ (agree i in' b ib)
    obtain ⟨v,via,vy⟩ := ab.symm ▸ ib
    exact J.unique via uia ▸ vy
  · intro sy u us
    obtain ⟨i,in',a,_,uia⟩ := sf.1 u us
    obtain ⟨v,via,vx⟩ := agree i in' a ⟨u,uia,sy u us⟩
    exact J.unique via uia ▸ vx

/-- Actual well-founded graph syntax, with finite cylinders and unary
complement. There is no assumption that the address space is countable. -/
structure GhLarsonCylinderDiagram (S T H L F : M.Domain) : Prop where
  wf : Wf_rel_d T H
  leafFn : M.IsSetFunction J F
  leaf : ∀ a s, Rd_entry_d a s F → M.mem s S ∧ ¬ M.mem a L
  neg : ∀ a, M.mem a L → ∃ b, M.mem b T ∧ Rd_entry_d b a H ∧
    ∀ c, M.mem c T → Rd_entry_d c a H → c=b

set_predicate GhLarsonNodeSat / ghLarsonNodeSat_m (T H L F a x) in M using J :=
  ⟪∃ V, Bsem_d(T,H,L,F,x,V) ∧ a ∈ V⟫

set_predicate GhLarsonNodePositive / ghLarsonNodePositive_m (T H L F G a) in M using Z :=
  ⟪∃ p ∈ G, ∀ x ∈ p, GhLarsonNodeSat(T,H,L,F,a,x)⟫

def GhLarsonNodeNegative (T H L F G a : M.Domain) : Prop :=
  ∃ p, M.mem p G ∧ ∀ x, M.mem x p → ¬ GhLarsonNodeSat Z T H L F a x

/-- Hitting the first-true-child partition implies this weaker
condition: some selected condition fixes one true child, or it fixes
that all children are false. The no-first-child case is allowed. -/
def GhLarsonUnionHit (T H L F G a : M.Domain) : Prop :=
  ∃ p, M.mem p G ∧
    ((∀ x, M.mem x p → ¬∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ GhLarsonNodeSat Z T H L F b x) ∨
     ∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ ∀ x, M.mem x p → GhLarsonNodeSat Z T H L F b x)

private theorem larson_node_iff {T H L F a x V : M.Domain} (wf : Wf_rel_d T H)
    (ev : Bsem_d J T H L F x V) : GhLarsonNodeSat Z T H L F a x ↔ M.mem a V := by
  refine ⟨?_,fun av => ⟨V,ev,av⟩⟩
  rintro ⟨U,eu,au⟩
  obtain ⟨_,_,un⟩ := bsem_exists_unique_l J Z wf L F x
  exact ((un U eu).trans (un V ev).symm) ▸ au

private theorem larson_leaf_truth {S T H L F a s x : M.Domain}
    (graph : GhLarsonCylinderDiagram Z S T H L F) (ha : M.mem a T) (as' : Rd_entry_d a s F) :
    GhLarsonNodeSat Z T H L F a x ↔ M.MemberSubset s x := by
  obtain ⟨V,ev,_⟩ := bsem_exists_unique_l J Z graph.wf L F x
  exact (larson_node_iff Z graph.wf ev).trans (bsem_leaf_l J ev graph.leafFn ha (graph.leaf a s as').2 as')

private theorem larson_neg_truth {S T H L F a b x : M.Domain}
    (graph : GhLarsonCylinderDiagram Z S T H L F) (ha : M.mem a T) (an : M.mem a L)
    (noLeaf : ¬∃ s, Rd_entry_d a s F) (hb : M.mem b T) (ba : Rd_entry_d b a H)
    (only : ∀ c, M.mem c T → Rd_entry_d c a H → c=b) :
    GhLarsonNodeSat Z T H L F a x ↔ ¬ GhLarsonNodeSat Z T H L F b x := by
  obtain ⟨V,ev,_⟩ := bsem_exists_unique_l J Z graph.wf L F x
  exact (larson_node_iff Z graph.wf ev).trans
    ((bsem_neg_l J ev ha an noLeaf hb ba only).trans (not_congr (larson_node_iff Z graph.wf ev).symm))

private theorem larson_union_truth {S T H L F a x : M.Domain}
    (graph : GhLarsonCylinderDiagram Z S T H L F) (ha : M.mem a T) (noNeg : ¬M.mem a L)
    (noLeaf : ¬∃ s, Rd_entry_d a s F) :
    GhLarsonNodeSat Z T H L F a x ↔ ∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ GhLarsonNodeSat Z T H L F b x := by
  obtain ⟨V,ev,_⟩ := bsem_exists_unique_l J Z graph.wf L F x
  refine (larson_node_iff Z graph.wf ev).trans ((bsem_union_l J ev ha noNeg noLeaf).trans ?_)
  exact exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ =>
    (larson_node_iff Z graph.wf ev).symm

private theorem larson_positive_neg {T H L F a b : M.Domain}
    (g : GhLarsonSetFilter X P Q B Y G)
    (da : GhLarsonNodePositive Z T H L F G a ∨ GhLarsonNodeNegative Z T H L F G a)
    (db : GhLarsonNodePositive Z T H L F G b ∨ GhLarsonNodeNegative Z T H L F G b)
    (flip : ∀ x, GhLarsonNodeSat Z T H L F a x ↔ ¬ GhLarsonNodeSat Z T H L F b x) :
    GhLarsonNodePositive Z T H L F G a ↔ ¬ GhLarsonNodePositive Z T H L F G b := by
  constructor
  · rintro ⟨p,pg,ap⟩ ⟨q,qg,bq⟩
    obtain ⟨x,_,xp,xq⟩ := gh_larson_set_filter_point g pg qg
    exact (flip x).mp (ap x xp) (bq x xq)
  · intro bad
    rcases da with keep|⟨p,pg,ap⟩
    · exact keep
    rcases db with stop|⟨q,qg,bq⟩
    · exact (bad stop).elim
    obtain ⟨x,_,xp,xq⟩ := gh_larson_set_filter_point g pg qg
    exact (ap x xp ((flip x).mpr (bq x xq))).elim

private theorem larson_positive_union {T H L F a : M.Domain}
    (g : GhLarsonSetFilter X P Q B Y G) (hit : GhLarsonUnionHit Z T H L F G a)
    (join : ∀ x, GhLarsonNodeSat Z T H L F a x ↔
      ∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ GhLarsonNodeSat Z T H L F b x) :
    GhLarsonNodePositive Z T H L F G a ↔ ∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ GhLarsonNodePositive Z T H L F G b := by
  constructor
  · rintro ⟨p,pg,ap⟩
    obtain ⟨q,qg,none|⟨b,hb,ba,bq⟩⟩ := hit
    · obtain ⟨x,_,xp,xq⟩ := gh_larson_set_filter_point g pg qg
      exact (none x xq ((join x).mp (ap x xp))).elim
    · exact ⟨b,hb,ba,q,qg,bq⟩
  · rintro ⟨b,hb,ba,p,pg,bp⟩
    exact ⟨p,pg,fun x xp => (join x).mpr ⟨b,hb,ba,bp x xp⟩⟩

set_option maxHeartbeats 1800000 in
/-- The actual truth assignment of the name read by G equals the
positive labels selected by G. For an infinitary union the child
partition, not just the binary truth partition, supplies a child. -/
theorem gh_larson_boolean_truth_assignment {S T H L F : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w S) (graph : GhLarsonCylinderDiagram Z S T H L F)
    (g : GhLarsonSetFilter X P Q B Y G) (realX : ∀ x, M.mem x X → Fn0_d w w x)
    (yf : Fn0_d w w y) (value : GhLarsonValueOn w τ G y)
    (digits : ∀ p i a, M.mem p P → GhLarsonNamePair τ p i a → ∀ x, M.mem x p → Rd_entry_d i a x)
    (decisions : ∀ a, M.mem a T → GhLarsonNodePositive Z T H L F G a ∨ GhLarsonNodeNegative Z T H L F G a)
    (unions : ∀ a, M.mem a T → ¬M.mem a L → (¬∃ s, Rd_entry_d a s F) → GhLarsonUnionHit Z T H L F G a) :
    ∃ V, Bsem_d J T H L F y V ∧ ∀ a,
      M.mem a V ↔ M.mem a T ∧ GhLarsonNodePositive Z T H L F G a := by
  classical
  obtain ⟨V,ev,_⟩ := bsem_exists_unique_l J Z graph.wf L F y
  obtainₛ U,uU := ⟪a ∈ T | GhLarsonNodePositive(T,H,L,F,G,a)⟫
  have atPick a (ha : M.mem a T) : M.mem a U ↔ GhLarsonNodePositive Z T H L F G a :=
    (uU a).trans (and_iff_right ha)
  let φ : UnarySchema 2 := ⟨closedₛ .iff (.mem .newest (.bound 2)) (.mem .newest (.bound 1))⟩
  let ρ := (⟨fun _ => V,fun _ => V⟩ : Env M 1).push U
  have read a : φ.denote ρ a ↔ (M.mem a V ↔ M.mem a U) := by
    simp only [φ,schema_eval,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff]
    rfl
  have all := wf_rel_ind_l Z graph.wf φ ρ (fun a ha ih => (read a).mpr (by
    have ihPick b (hb : M.mem b T) (ba : Rd_entry_d b a H) :
        M.mem b V ↔ GhLarsonNodePositive Z T H L F G b :=
      ((read b).mp (ih b hb ba)).trans (atPick b hb)
    refine Iff.trans ?_ (atPick a ha).symm
    by_cases tagged : ∃ s, Rd_entry_d a s F
    · obtain ⟨s,as'⟩ := tagged
      obtain ⟨ss,noNeg⟩ := graph.leaf a s as'
      obtain ⟨n,nw,sf⟩ := (fs s).mp ss
      obtain ⟨p,pg,pread⟩ := gh_larson_name_prefix_hit Z hw g yf value digits n nw
      have law x (xp : M.mem x p) : GhLarsonNodeSat Z T H L F a x ↔ M.MemberSubset s y := by
        have xx := (g.condition p (g.isFilter.1 p pg)).1 x xp
        exact (larson_leaf_truth Z graph ha as').trans
          (larson_word_agrees Z (fn0_of_function_l K sf) nw (realX x xx) yf hw (pread x xp))
      refine (bsem_leaf_l J ev graph.leafFn ha noNeg as').trans ⟨?_,?_⟩
      · exact fun sy => ⟨p,pg,fun x xp => (law x xp).mpr sy⟩
      · rintro ⟨q,qg,qp⟩
        obtain ⟨x,_,xp,xq⟩ := gh_larson_set_filter_point g pg qg
        exact (law x xp).mp (qp x xq)
    · by_cases an : M.mem a L
      · obtain ⟨b,hb,ba,only⟩ := graph.neg a an
        exact (bsem_neg_l J ev ha an tagged hb ba only).trans
          ((not_congr (ihPick b hb ba)).trans
            (larson_positive_neg Z g (decisions a ha) (decisions b hb)
              (fun _ => larson_neg_truth Z graph ha an tagged hb ba only)).symm)
      · have sub :
            (∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ M.mem b V) ↔
            ∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ GhLarsonNodePositive Z T H L F G b :=
          exists_congr fun b => and_congr_right fun hb => and_congr_right fun ba => ihPick b hb ba
        exact (bsem_union_l J ev ha an tagged).trans (sub.trans
          (larson_positive_union Z g (unions a ha an tagged) (fun _ => larson_union_truth Z graph ha an tagged)).symm)))
  have subV : M.MemberSubset V T := by
    obtain ⟨_,_,_,_,vv⟩ := ev
    exact vv.1
  refine ⟨V,ev,fun a => ⟨?_,?_⟩⟩
  · intro av
    have ha := subV a av
    exact ⟨ha,(atPick a ha).mp (((read a).mp (all a ha)).mp av)⟩
  · rintro ⟨ha,ap⟩
    exact ((read a).mp (all a ha)).mpr ((atPick a ha).mpr ap)

#print axioms gh_larson_set_filter_common
#print axioms gh_larson_set_filter_point
#print axioms gh_larson_name_prefix_hit
#print axioms gh_larson_boolean_truth_assignment
end UltimateL.Intro.RankMarker
