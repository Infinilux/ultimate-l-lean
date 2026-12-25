import UltimateL_WoodinIssue30LocalReading
import UltimateL_WoodinWeakCollapseTrees

/-!
# Issue 30: a single canonical collapse per bound

Do not ask for coverage on every small order. The given trees are
kept unchanged. In the countable argument, force below an actual
condition, pass to its cone, and absorb that cone followed by the
canonical finite-sequence collapse into the same collapse. Its FullMap
sends *every* ground check to the corresponding check. Hence the
coverage of a real from the smaller extension reflects along that map
by the section rank. This is `force_cover_of_collapse`, not an assumption
about extensions adding no reals. The fixed first-order consequence
is transferred back to the original model, including all its orders.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

attribute [local simp] cr_force_cover_fields_m_freeClosed in
set_predicate Issue30Single / issue30Single_m (a:9) bound in M
    using Z, Z.1, I satisfies issue30Single_sat_l :=
  ⟪Formula.satisfies_isOmega_iff(a[0]) ∧
    (Formula.satisfies_isCardinal_iff(a[1]) ∧ a[0] ∈ a[1]) ∧
    fseq_space_sat_l(a[0] ,a[1] ,a[2]) ∧ cond_order_sat_l(a[2] ,a[3] ,a[2]) ∧
    (∀ p q, entry_sat_l(p,q,a[3]) ↔ p ∈ a[2] ∧ q ∈ a[2] ∧ q ⊆ p) ∧
    Formula.satisfies_isCartesianProduct_iff(a[5] ,a[0] ,a[4]) ∧
    fseq_space_sat_l(a[0] ,a[5] ,a[6]) ∧ tree_sat_l(a[6] ,a[7]) ∧ tree_sat_l(a[6] ,a[8]) ∧
    cr_force_cover_sat_l(a[2] ,a[3] ,a[0] ,a[5] ,a[6] ,a[7] ,a[8])⟫

attribute [local simp] cr_force_cover_fields_m_freeClosed in
set_predicate Issue30Every / issue30Every_m (a:9) bound in M
    using Z, Z.1, I satisfies issue30Every_sat_l :=
  ⟪∀ P U, Formula.satisfies_cardinalLessOrEqual_iff(P,a[1]) → cond_order_sat_l(P,U,P) →
    cr_force_cover_sat_l(P,U,a[0] ,a[5] ,a[6] ,a[7] ,a[8])⟫

/-- The same T and S work for all posets of size at most κ. No
external enumeration of this ground model appears in the statement. -/
theorem issue30_cover_of_one_collapse {w κ B D H Y F T S : M.Domain}
    (hw : M.IsOmega w) (big : M.IsUncountableCardinal I w κ)
    (space : Fseq_space_d I w κ B) (L : Cond_order_d M B D B)
    (order : ∀ p q, Entry_d M p q D ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (letters : M.IsCartesianProduct I Y w H) (words : Fseq_space_d I w Y F)
    (pos : Tree_d F T) (neg : Tree_d F S)
    (cover : Cr_force_cover_d (M:=M) B D w Y F T S) :
    ∀ P U, M.CardinalLessOrEqual I P κ → Cond_order_d M P U P →
        Cr_force_cover_d (M:=M) P U w Y F T S := by
  let ρ : Env M 9 := ⟨fun i => [w,κ,B,D,H,Y,F,T,S].get i,fun _ => w⟩
  have input := (issue30Single_sat_l C ρ).mpr
    ⟨hw,big,space,L,order,letters,words,pos,neg,cover⟩
  apply (issue30Every_sat_l C ρ).mp
  apply FirstOrderSemantics.countable_consequence_l (Γ:=ZFC) issue30Single_m issue30Every_m
    issue30Single_m_freeClosed issue30Every_m_freeClosed _ C ρ input
  intro N CN enum onto η h
  obtain ⟨wn,bn,sn,on,ord,ln,fn,tn,un,cn⟩ := (issue30Single_sat_l CN η).mp h
  refine (issue30Every_sat_l CN η).mpr ?_
  intro P U size O
  exact force_cover_of_collapse CN ⟨enum,onto⟩ O wn bn size sn on ord ln fn tn un cn

/-- Local hypothesis for the tree-production step: one forcing,
one ground answer set, one pair per sufficiently high κ. -/
def Issue30CollapsePairs (δ w R A : M.Domain) : Prop :=
  ∀ k, M.mem k δ → ∃ κ, M.IsUncountableCardinal I w κ ∧ M.mem k κ ∧
    ∃ B D, Fseq_space_d I w κ B ∧ Cond_order_d M B D B ∧
      (∀ p q, Entry_d M p q D ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) ∧
      ∃ H Y F T S, GroundPair Z w R A H Y F T S ∧ Cr_force_cover_d (M:=M) B D w Y F T S

/-- Even the existential quantifier over a pair of trees for an
arbitrary small poset is discharged by the canonical probes. -/
theorem issue30_local_of_collapse {δ w R A : M.Domain}
    (probes : Issue30CollapsePairs C δ w R A) :
    ∀ k, M.mem k δ → ∃ γ, M.IsCardinal I γ ∧ M.mem k γ ∧
      ∃ H Y F T S, GroundPair Z w R A H Y F T S ∧
        ∀ P U, M.CardinalLess I P γ → Cond_order_d M P U P →
          Cr_force_cover_d (M:=M) P U w Y F T S := by
  intro k hk
  obtain ⟨κ,big,gt,B,D,space,L,order,H,Y,F,T,S,pair,cover⟩ := probes k hk
  refine ⟨κ,big.1,gt,H,Y,F,T,S,pair,?_⟩
  exact fun P U small O => issue30_cover_of_one_collapse C pair.1.1 big space L order
    pair.2.1 pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2.1 cover P U small.1 O

theorem issue30_pair_of_collapse {δ w R A : M.Domain}
    (ord : M.IsOrdinal δ) (wd : M.mem w δ) (probes : Issue30CollapsePairs C δ w R A) :
    ∃ Ω Q K V W, M.IsOrdinal Ω ∧ GroundPair Z w R A Ω Q K V W ∧
      ∀ P U, M.CardinalLess I P δ → Cond_order_d M P U P →
        QComplements (M:=M) P U w Q K V W :=
  issue30_cofinal_strict_pair C ord wd (issue30_local_of_collapse C probes)

#print axioms issue30_cover_of_one_collapse
#print axioms issue30_local_of_collapse
#print axioms issue30_pair_of_collapse
end UltimateL.Intro.WeakCollapse
