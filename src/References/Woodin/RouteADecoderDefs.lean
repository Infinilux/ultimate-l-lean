import YesMetaZFC.Model.SetTheory.Internal.OrdinalFoldSource
import YesMetaZFC.Model.SetTheory.Internal.SyntaxSource
/- Exact project definitions from cff81c52, reduced imports for the standalone check. -/
namespace UltimateL.RouteAOriginal.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate GhPairLess / ghPairLess_m (p q) in M using I :=
  ⟪∃ x y u v m n, OrderedPairConvention.Interpretation.satisfies_code_iff(p, x, y) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q, u, v) ∧
    Formula.satisfies_isOrdinalMaximum_iff(x, y, m) ∧
    Formula.satisfies_isOrdinalMaximum_iff(u, v, n) ∧
    (m ∈ n ∨ (Formula.satisfies_extensionalEq_iff_eq(m, n) ∧
      (x ∈ u ∨ (Formula.satisfies_extensionalEq_iff_eq(x, u) ∧ y ∈ v))))⟫

private set_predicate GhPairOrder / ghPairOrder_m (a X R) in M using I :=
  ⟪Formula.satisfies_isCartesianProduct_iff(X, a, a) ∧
    (Formula.satisfies_isRelation_iff(R) ∧
      ∀ p q, Formula.satisfies_orderedPairMem_iff(p, q, R) → p ∈ X ∧ q ∈ X) ∧
    (∀ p q, Formula.satisfies_orderedPairMem_iff(p, q, R) ↔ p ∈ X ∧ q ∈ X ∧ GhPairLess(p, q))⟫

set_predicate GhPairCert / ghPairCert_m (T a b c) in M using I :=
  ⟪a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ ∃ t ∈ T, ∃ p ∈ T, ∃ X ∈ T, ∃ R ∈ T, ∃ D ∈ T, ∃ F ∈ T,
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,a,b) ∧
    Formula.satisfies_isOrdinal_iff(t) ∧ GhPairOrder(t,X,R) ∧ p ∈ X ∧
    Formula.satisfies_isPredecessorSet_iff(D,R,X,p) ∧
    Formula.satisfies_isWellOrderCollapseFunction_iff(F,R,X,D) ∧ Formula.satisfies_isRange_iff(c,F)⟫

set_predicate GhPairBelow / ghPairBelow_m (U T c) in M using I :=
  ⟪∀ a b, GhPairCert(U,a,b,c) → GhPairCert(T,a,b,c) ∧
    ∀ d e, GhPairCert(U,d,e,b) → GhPairCert(T,d,e,b)⟫
end

theorem gh_pair_cert_up {T U a b c : M.Domain} (tu : M.MemberSubset T U)
    (h : GhPairCert J T a b c) : GhPairCert J U a b c := by
  obtain ⟨at',bt,ct,t,tt,p,pt,X,xt,R,rt,D,dt,F,ft,m⟩ := h
  exact ⟨tu a at',tu b bt,tu c ct,t,tu t tt,p,tu p pt,X,tu X xt,R,tu R rt,D,tu D dt,F,tu F ft,m⟩

def GhStepTape (T F H c : M.Domain) : Prop :=
  (∃ b a, Oc_read_d J F H b a ∧ GhPairCert J T b a c) ∨
    (¬ ∃ b a, Oc_read_d J F H b a) ∧ ∀ x, ¬ M.mem x c

def GhSeqTape (T w F c : M.Domain) : Prop :=
  ∃ n b H, M.mem H T ∧ M.mem n w ∧ M.IsOrdinalValuedSequence J F n ∧
    M.IsSequenceOfLength J H n ∧
    (∀ i, M.mem i n → ∀ y, Rd_entry_d i y H →
      ∃ L, M.IsRestrictionOf J L H i ∧ GhStepTape Z T F L y) ∧
    GhStepTape Z T F H b ∧ GhPairCert J T n b c

def GhNodeTape (T c z : M.Domain) : Prop :=
  ∃ k p i j t, KPair_d M c k p ∧ KPair_d M p i j ∧
    GhPairCert J T i j t ∧ GhPairCert J T k t z

def GhSyntaxTape (T w a z : M.Domain) : Prop :=
  ∃ n F k G c, M.mem n T ∧ M.mem F T ∧ M.mem G T ∧ Sformula_d J w a n F k ∧
    Sc_rows_d J w n F G ∧ (∀ r y, Rd_entry_d r y G → ∃ d, Rd_entry_d r d F ∧ GhNodeTape Z T d y) ∧
    GhSeqTape Z T w G c ∧ GhPairCert J T c k z

end UltimateL.RouteAOriginal.RankMarker
