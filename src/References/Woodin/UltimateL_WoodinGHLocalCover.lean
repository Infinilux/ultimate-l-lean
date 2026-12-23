import YesMetaZFC.SetTheory.Card.OrdinalCardinality
import UltimateL_Intro_Theta
import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.InnerModel.HOD.Presentation

/-! # Compressing a local cover in ZF

B is an internal set of permitted pieces. No wellordering of B, uniform
choice of presentations, or external well-foundedness is used. We keep
the pieces, not the disjoint first-hit fibres, in the resulting family.
-/
namespace UltimateL.Intro.RankMarker.LocalCover
open YesMetaZFC.SetTheory Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {R E B p θ α κ C r q x Y F : M.Domain}

set_predicate Hit / hit_m (p B q x) in M using Z, Z.1, J :=
  ⟪∃ Y ∈ B, ob_eval_sat_l(q,p,Y) ∧ x ∈ Y⟫

set_predicate First / first_m (p B q x) in M using Z, Z.1, J :=
  ⟪Hit(p,B,q,x) ∧ ∀ t ∈ q, ¬Hit(p,B,t,x)⟫

def Local (p E B : M.Domain) : Prop :=
  ∀ x, M.mem x E → ∃ Y, M.mem Y B ∧ Ob_d p Y ∧ M.mem x Y

def Cover (E B κ F : M.Domain) : Prop :=
  M.IsSetFunctionFromTo J F κ B ∧
    ∀ x, M.mem x E ↔ ∃ i, M.mem i κ ∧ ∃ Y, Rd_entry_d i Y F ∧ M.mem x Y

theorem first_unique {t : M.Domain} (a : First Z p B q x) (b : First Z p B t x) :
    q = t := by
  have ord {i} (h : Hit Z p B i x) : M.IsOrdinal i := by
    obtain ⟨_,_,ev,_⟩ := h
    exact ev.elim fun _ h => od_eval_ordinal_l J Z h.1
  rcases KP.ordinal_trichotomy_l K (ord a.1) (ord b.1) with eq | lt | gt
  · exact eq
  · exact (b.2 _ lt a.1).elim
  · exact (a.2 _ gt b.1).elim

include Z in
theorem first_codes (h : Local (M := M) p E B) :
    ∃ α C, M.IsOrdinal α ∧ M.MemberSubset C α ∧
      (∀ q, M.mem q C ↔ ∃ x, M.mem x E ∧ First Z p B q x) ∧
      ∀ x, M.mem x E → ∃ q, M.mem q C ∧ First Z p B q x := by
  obtainₛ T, ht := ⟪Y ∈ B | ∃ i, ob_eval_sat_l(i,p,Y)⟫ using J
  obtain ⟨α,ord,bound⟩ := ob_code_bound_l Z (A := p) (T := T)
    (fun Y hy => (ob_code_l J Z).mpr ((ht Y).mp hy).2)
  have choose x (xe : M.mem x E) : ∃ q, M.mem q α ∧ First Z p B q x := by
    obtain ⟨Y,yb,od,xy⟩ := h x xe
    obtain ⟨i,ia,ev⟩ := bound Y ((ht Y).mpr ⟨yb,(ob_code_l J Z).mp od⟩)
    obtainₛ D, hd := ⟪q ∈ α | Hit(p,B,q,x)⟫ using J
    obtain ⟨q,qd,min⟩ := KP.mem_minimal_exists_d K ⟨i,(hd i).mpr ⟨ia,Y,yb,ev,xy⟩⟩
    obtain ⟨qa,hit⟩ := (hd q).mp qd
    exact ⟨q,qa,hit,fun t tq H => min t ((hd t).mpr ⟨ord.transitive q qa t tq,H⟩) tq⟩
  obtainₛ C, hc := ⟪q ∈ α | ∃ x ∈ E, First(p,B,q,x)⟫ using J
  refine ⟨α,C,ord,fun q hq => ((hc q).mp hq).1,?_,?_⟩
  · intro q
    refine ⟨fun hq => ((hc q).mp hq).2,?_⟩
    rintro ⟨x,xe,f⟩
    obtain ⟨t,ta,g⟩ := choose x xe
    exact (hc q).mpr ⟨first_unique Z g f ▸ ta,x,xe,f⟩
  · intro x xe
    obtain ⟨q,qa,f⟩ := choose x xe
    exact ⟨q,(hc q).mpr ⟨qa,x,xe,f⟩,f⟩


set_predicate IndexAt / indexAt_m (p B r x i) in M using Z, Z.1, J :=
  ⟪∃ q, First(p,B,q,x) ∧ rd_entry0_sat_l(q,i,r)⟫

/-- The order type of *used* codes is small. A real outside E, or
one whose index lies above the cut, is sent to the same default. -/
theorem index_lt (th : Theta J R θ) (er : M.MemberSubset E R)
    (used : ∀ q, M.mem q C ↔ ∃ x, M.mem x E ∧ First Z p B q x)
    (rk : Or_subset_rank_d J C κ r) : M.mem κ θ := by
  apply Classical.byContradiction
  intro no
  have le : M.MemberSubset θ κ := by
    rcases KP.ordinal_trichotomy_l K th.1 rk.1 with h | h | h
    · exact fun _ ht => h ▸ ht
    · exact fun i hi => rk.1.transitive θ h i hi
    · exact (no h).elim
  have uniq {x i j} (a : IndexAt Z p B r x i) (b : IndexAt Z p B r x j) : i = j := by
    obtain ⟨q,f,qi⟩ := a
    obtain ⟨s,g,sj⟩ := b
    obtain rfl := first_unique Z f g
    exact rk.2.1.1.1.1.2 q i j qi sj
  obtain ⟨d,dt⟩ := th.2.1.1
  obtainₛ (point) g,fn,law := ⟪x ∈ R ↦ i ∈ θ | (i ∈ θ ∧ IndexAt(p,B,r,x,i)) ∨
    (i = d ∧ ¬ ∃ j ∈ θ, IndexAt(p,B,r,x,j))⟫ using J
  case value =>
    intro x _
    by_cases h : ∃ i, M.mem i θ ∧ IndexAt Z p B r x i
    · obtain ⟨i,it,hx⟩ := h
      refine ⟨i,it,Or.inl ⟨it,hx⟩,?_⟩
      rintro j (⟨_,hj⟩ | ⟨_,bad⟩)
      · exact uniq hx hj
      · exact (bad ⟨i,it,hx⟩).elim
    · refine ⟨d,dt,Or.inr ⟨rfl,h⟩,?_⟩
      rintro j (hj | ⟨e,_⟩)
      · exact (h ⟨j,hj⟩).elim
      · exact e.symm
  refine th.2.1.2 ⟨g,fn,?_⟩
  intro i it
  obtain ⟨q,qc,qi⟩ := rk.2.1.2 i (le i it)
  obtain ⟨x,xe,f⟩ := (used q).mp qc
  exact ⟨x,er x xe,(law x i).mpr ⟨er x xe,Or.inl ⟨it,q,f,qi⟩⟩⟩

theorem compress (th : Theta J R θ) (er : M.MemberSubset E R)
    (safe : ∀ Y, M.mem Y B → M.MemberSubset Y E) (h : Local (M := M) p E B) :
    ∃ κ F, M.mem κ θ ∧ Cover Z E B κ F ∧
      ∀ i Y, Rd_entry_d i Y F → Ob_d p Y := by
  obtain ⟨α,C,oa,sub,used,all⟩ := first_codes Z h
  obtain ⟨κ,r,rk⟩ := or_subset_rank_l J Z oa sub
  have kt := index_lt Z th er used rk
  obtainₛ (point) F,fn,law := ⟪i ∈ κ ↦ Y ∈ B | ∃ q, rd_entry0_sat_l(q,i,r) ∧
    ob_eval_sat_l(q,p,Y)⟫ using J
  case value =>
    intro i ik
    obtain ⟨q,qc,qi⟩ := rk.2.1.2 i ik
    obtain ⟨x,_,⟨Y,yb,ev,_⟩,_⟩ := (used q).mp qc
    refine ⟨Y,yb,⟨q,qi,ev⟩,?_⟩
    rintro T ⟨s,si,ev'⟩
    obtain rfl := rk.2.1.1.2 s q i si qi
    exact ob_eval_unique_l J Z ev ev'
  refine ⟨κ,F,kt,⟨fn,?_⟩,?_⟩
  · intro x
    constructor
    · intro xe
      obtain ⟨q,qc,⟨Y,_,ev,xy⟩,_⟩ := all x xe
      obtain ⟨i,ik,qi⟩ := rk.2.1.1.1.2.2 q qc
      exact ⟨i,ik,Y,(law i Y).mpr ⟨ik,q,qi,ev⟩,xy⟩
    · rintro ⟨i,_,Y,iy,xy⟩
      exact safe Y (fn.output_mem_of_pairMember iy) x xy
  · intro i Y iy
    obtain ⟨_,q,_,ev⟩ := (law i Y).mp iy
    exact (ob_code_l J Z).mpr ⟨q,ev⟩


theorem entry_ob (fn : M.IsSetFunction J F) (ofn : Ob_d p F)
    (oq : M.IsOrdinal q) (edge : Rd_entry_d q Y F) : Ob_d p Y := by
  let φ : UnarySchema 2 := ⟨closedₛ Formula.orderedPairMem kpair_convention_l
    (.bound 1) .newest (.bound 2)⟩
  let ρ : Env M 2 := ⟨Fin.cases q (fun _ => F),fun _ => F⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p oq) (fun _ => ofn))
  intro T
  have read : φ.denote ρ T ↔ Rd_entry_d q T F := by
    simp only [φ, schema_read, Formula.satisfies_orderedPairMem_iff J]
    rfl
  exact read.trans ⟨fun h => fn.2 _ _ _ h edge,fun e => e.symm ▸ edge⟩

theorem of_cover (ord : M.IsOrdinal κ) (c : Cover Z E B κ F) :
    Local (M := M) F E B := by
  intro x xe
  obtain ⟨i,ik,Y,iy,xy⟩ := (c.2 x).mp xe
  exact ⟨Y,c.1.output_mem_of_pairMember iy,
    entry_ob Z c.1.1 (ob_parameter_l Z F) (ord.mem ik) iy,xy⟩

theorem iff_local (th : Theta J R θ) (er : M.MemberSubset E R)
    (safe : ∀ Y, M.mem Y B → M.MemberSubset Y E) :
    (∃ κ F, M.mem κ θ ∧ Cover Z E B κ F) ↔ ∃ p, Local (M := M) p E B := by
  constructor
  · rintro ⟨κ,F,kt,c⟩
    exact ⟨F,of_cover Z (th.1.mem kt) c⟩
  · rintro ⟨p,h⟩
    obtain ⟨κ,F,kt,c,_⟩ := compress Z th er safe h
    exact ⟨κ,F,kt,c⟩

/-- All ordinals, even those above Θ, are allowed in the input. -/
theorem shorten (th : Theta J R θ) (er : M.MemberSubset E R)
    (safe : ∀ Y, M.mem Y B → M.MemberSubset Y E)
    (ord : M.IsOrdinal α) (c : Cover Z E B α F) :
    ∃ κ G, M.mem κ θ ∧ Cover Z E B κ G :=
  (iff_local Z th er safe).mpr ⟨F,of_cover Z ord c⟩

set_predicate Misses / misses_m (p B x) in M :=
  ⟪¬ ∃ Y ∈ B, Ob_d(p,Y) ∧ x ∈ Y⟫

include Z in
theorem residual (oe : Ob_d p E) (ob : Ob_d p B) :
    ∃ D, Ob_d p D ∧ ∀ x, M.mem x D ↔ M.mem x E ∧ Misses (M := M) p B x := by
  let φ : UnarySchema 2 := ⟨closedₛ misses_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases p (fun _ => B),fun _ => p⟩
  obtain ⟨D,od,law⟩ := oa_separation_l Z false p φ ρ
    (Fin.cases (oa_bracket_l.mpr (ob_parameter_l Z p)) (fun _ => oa_bracket_l.mpr ob))
    (oa_bracket_l.mpr oe)
  refine ⟨D,oa_bracket_l.mp od,fun x => (law x).trans (and_congr_right fun _ => ?_)⟩
  simp only [φ,schema_read,misses_sat_l]
  rfl

include Z in
/-- It suffices to hit each nonempty definable test once. There is no
requirement that the witnessing piece be included in that test. -/
theorem local_iff_tests (oe : Ob_d p E) (ob : Ob_d p B) :
    Local (M := M) p E B ↔
      ∀ D, Ob_d p D → M.MemberSubset D E → (∃ x, M.mem x D) →
        ∃ Y, M.mem Y B ∧ Ob_d p Y ∧ ∃ x, M.mem x D ∧ M.mem x Y := by
  constructor
  · rintro Dall D _ de ⟨x,xd⟩
    obtain ⟨Y,yb,oy,xy⟩ := Dall x (de x xd)
    exact ⟨Y,yb,oy,x,xd,xy⟩
  · intro tests x xe
    apply Classical.byContradiction
    intro missed
    obtain ⟨D,od,law⟩ := residual Z oe ob
    obtain ⟨Y,yb,oy,t,td,ty⟩ := tests D od (fun u hu => ((law u).mp hu).1)
      ⟨x,(law x).mpr ⟨xe,missed⟩⟩
    exact ((law t).mp td).2 ⟨Y,yb,oy,ty⟩


def Small (D : M.Domain) : Prop :=
  ∃ α, M.IsOrdinal α ∧ M.CardinalLessOrEqual J D α

def Singletons (E B : M.Domain) : Prop :=
  ∀ x, M.mem x E → ∃ Y, M.mem Y B ∧ ∀ z, M.mem z Y ↔ z = x

include Z in
theorem single_local (one : Singletons (M := M) E B) (xe : M.mem x E)
    (ox : Ob_d p x) : ∃ Y, M.mem Y B ∧ Ob_d p Y ∧ M.mem x Y := by
  obtain ⟨Y,yb,s⟩ := one x xe
  refine ⟨Y,yb,?_,(s x).mpr rfl⟩
  let φ : UnarySchema 1 := ⟨closedₛ Formula.isSingleton .newest (.bound 1)⟩
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  apply ob_closed_l Z p φ ρ (fun _ => ox)
  intro T
  simp only [φ,schema_read,Formula.satisfies_isSingleton_iff Z.1]
  exact ⟨fun h => Z.1.eq_of_same_members T Y fun z => (h z).trans (s z).symm,
    fun e => e.symm ▸ s⟩

theorem small_parameter {D} (sm : Small Z D) :
    ∃ t, ∀ x, M.mem x D → Ob_d t x := by
  obtain ⟨α,oa,t,fn,inj⟩ := sm
  refine ⟨t,fun x xd => ?_⟩
  obtain ⟨i,ia,xi⟩ := fn.2.2 x xd
  let φ : UnarySchema 2 := ⟨closedₛ Formula.orderedPairMem kpair_convention_l
    .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 2 := ⟨Fin.cases i (fun _ => t),fun _ => t⟩
  apply ob_closed_l Z t φ ρ (Fin.cases (ob_ordinal_l Z t (oa.mem ia))
    (fun _ => ob_parameter_l Z t))
  intro z
  have read : φ.denote ρ z ↔ Rd_entry_d z i t := by
    simp only [φ, schema_read, Formula.satisfies_orderedPairMem_iff J]
    rfl
  exact read.trans ⟨fun h => inj _ _ _ h xi,fun e => e.symm ▸ xi⟩

/-- Exceptions need no definable enumeration. An arbitrary internal
injection of them into the ordinals suffices, even with a large target. -/
theorem modulo_small {D} (th : Theta J R θ) (er : M.MemberSubset E R)
    (safe : ∀ Y, M.mem Y B → M.MemberSubset Y E)
    (one : Singletons (M := M) E B) (sm : Small Z D)
    (h : ∀ x, M.mem x E → Misses (M := M) p B x → M.mem x D) :
    ∃ κ F, M.mem κ θ ∧ Cover Z E B κ F := by
  obtain ⟨t,enum⟩ := small_parameter Z sm
  obtain ⟨a,pair⟩ := J.total p t
  obtain ⟨ap,at'⟩ := ob_pair_components_l Z a (ob_parameter_l Z a) pair
  apply (iff_local Z th er safe).mpr
  refine ⟨a,fun x xe => ?_⟩
  by_cases no : Misses (M := M) p B x
  · exact single_local Z one xe (ob_trans_l Z at' (enum x (h x xe no)))
  · obtain ⟨Y,yb,oy,xy⟩ := Classical.byContradiction
      (show ¬ ¬ (∃ Y, M.mem Y B ∧ Ob_d p Y ∧ M.mem x Y) from no)
    exact ⟨Y,yb,ob_trans_l Z ap oy,xy⟩

/-- The residual obstruction at each fixed parameter. -/
theorem obstruction (th : Theta J R θ) (er : M.MemberSubset E R)
    (safe : ∀ Y, M.mem Y B → M.MemberSubset Y E)
    (one : Singletons (M := M) E B)
    (bad : ¬ ∃ κ F, M.mem κ θ ∧ Cover Z E B κ F)
    (oe : Ob_d p E) (ob : Ob_d p B) :
    ∃ D, Ob_d p D ∧ M.MemberSubset D E ∧ ¬ Small Z D ∧
      (∀ x, M.mem x D → ¬ Ob_d p x) ∧
      ∀ Y, M.mem Y B → Ob_d p Y → ∀ x, M.mem x D → ¬ M.mem x Y := by
  obtain ⟨D,od,law⟩ := residual Z oe ob
  refine ⟨D,od,fun x xd => ((law x).mp xd).1,?_,?_,?_⟩
  · exact fun sm => bad (modulo_small Z th er safe one sm
      (p := p) (fun x xe miss => (law x).mpr ⟨xe,miss⟩))
  · intro x xd ox
    obtain ⟨xe,no⟩ := (law x).mp xd
    exact no (single_local Z one xe ox)
  · intro Y yb oy x xd xy
    exact ((law x).mp xd).2 ⟨Y,yb,oy,xy⟩

#print axioms compress
#print axioms iff_local
#print axioms shorten
#print axioms local_iff_tests
#print axioms modulo_small
#print axioms obstruction


/-- Reindex without changing a single member of the range. -/
theorem reindex {G} (c : Cover Z E B α F) (fn : M.IsSetFunctionFromTo J G κ α)
    (onto : M.IsSetSurjectiveOnto J G κ α) :
    ∃ H, Cover Z E B κ H ∧
      ∀ Y, (∃ i, M.mem i κ ∧ Rd_entry_d i Y H) ↔ ∃ q, M.mem q α ∧ Rd_entry_d q Y F := by
  obtainₛ (point) H,hf,law := ⟪i ∈ κ ↦ Y ∈ B |
    ∃ q, rd_entry0_sat_l(i,q,G) ∧ rd_entry0_sat_l(q,Y,F)⟫ using J
  case value =>
    intro i ik
    obtain ⟨q,qa,iq⟩ := fn.2.2 i ik
    obtain ⟨Y,yb,qy⟩ := c.1.2.2 q qa
    refine ⟨Y,yb,⟨q,iq,qy⟩,?_⟩
    rintro T ⟨a,ia,at'⟩
    obtain rfl := fn.1.2 i q a iq ia
    exact c.1.1.2 _ _ _ qy at'
  have same Y : (∃ i, M.mem i κ ∧ Rd_entry_d i Y H) ↔
      ∃ q, M.mem q α ∧ Rd_entry_d q Y F := by
    constructor
    · rintro ⟨i,_,iy⟩
      obtain ⟨_,q,iq,qy⟩ := (law i Y).mp iy
      exact ⟨q,fn.output_mem_of_pairMember iq,qy⟩
    · rintro ⟨q,qa,qy⟩
      obtain ⟨i,ik,iq⟩ := onto q qa
      exact ⟨i,ik,(law i Y).mpr ⟨ik,q,iq,qy⟩⟩
  refine ⟨H,⟨hf,fun x => (c.2 x).trans ?_⟩,same⟩
  constructor
  · rintro ⟨q,qa,Y,qy,xy⟩
    obtain ⟨i,ik,iy⟩ := (same Y).mpr ⟨q,qa,qy⟩
    exact ⟨i,ik,Y,iy,xy⟩
  · rintro ⟨i,ik,Y,iy,xy⟩
    obtain ⟨q,qa,qy⟩ := (same Y).mp ⟨i,ik,iy⟩
    exact ⟨q,qa,Y,qy,xy⟩

theorem cardinal_index (th : Theta J R θ) (at' : M.mem α θ) (c : Cover Z E B α F) :
    ∃ κ H, M.IsCardinal J κ ∧ M.mem κ θ ∧ Cover Z E B κ H ∧
      ∀ i Y, Rd_entry_d i Y H → ∃ q, M.mem q α ∧ Rd_entry_d q Y F := by
  obtain ⟨κ,⟨card,eq⟩,_⟩ := ZF.ordinalCardinal_existsUnique Z J (th.1.mem at')
  have kt : M.mem κ θ := by
    rcases KP.ordinal_trichotomy_l K card.1 (th.1.mem at') with e | h | h
    · exact e.symm ▸ at'
    · exact th.1.transitive α at' κ h
    · exact (card.2 α h (eq.symm Z J)).elim
  obtain ⟨G,b⟩ := eq
  obtain ⟨H,cover,same⟩ := reindex Z c b.1.1 b.2
  exact ⟨κ,H,card,kt,cover,fun i Y iy =>
    (same Y).mp ⟨i,cover.1.input_mem_of_pairMember iy,iy⟩⟩

#print axioms cardinal_index

end UltimateL.Intro.RankMarker.LocalCover
