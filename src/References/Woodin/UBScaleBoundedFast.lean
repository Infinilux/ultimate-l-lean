import UBScaleStability
import YesMetaZFC.SetTheory.Stationary.CountableSharpGenericHull
import YesMetaZFC.Tactic.DSL
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_predicate SourcePairOK / sourcePairOK_m (w A P U) in M using Z, Z.1, I, (ZF.modelsKP Z) :=
  ⟪∃ H Y F T S, KP.ord0_sat_l(H) ∧ Formula.satisfies_isCartesianProduct_iff(Y,w,H) ∧
    fseq_space_sat_l(w,Y,F) ∧ tree_sat_l(F,T) ∧ tree_sat_l(F,S) ∧
    (∀ x, fn0_sat_l(w,w,x) → (tp_projection_sat_l(w,w,Y,F,T,x) ↔ x ∈ A) ∧
      (tp_projection_sat_l(w,w,Y,F,S,x) ↔ x ∉ A)) ∧
    cr_force_cover_sat_l(P,U,w,Y,F,T,S)⟫
set_predicate AllTreeTests / allTreeTests_m (w A) in M using Z, Z.1 :=
  ⟪∀ P U, cond_order_sat_l(P,U,P) → SourcePairOK(w,A,P,U)⟫
set_predicate SourceFail / sourceFail_m (w A c) in M using Z, Z.1, I, (ZF.modelsKP Z) :=
  ⟪KP.ord0_sat_l(c) ∧ ∃ d ∈ c, KP.ord0_sat_l(d) ∧
    ∃ P U f, fn0_sat_l(d,P,f) ∧
    Formula.satisfies_isSurjectiveOnto_iff(f,d,P) ∧
    cond_order_sat_l(P,U,P) ∧ ¬ SourcePairOK(w,A,P,U)⟫
include Z in
theorem bounded_failure_increasing {w A a c : M.Domain}
    (co : M.IsOrdinal c) (ac : M.mem a c)
    (h : SourceFail Z w A a) : SourceFail Z w A c := by
  obtain ⟨_,d,da,od,P,U,f,fn,surj,order,bad⟩ := h
  exact ⟨co,d,co.transitive a ac d da,od,P,U,f,fn,surj,order,bad⟩
variable (C : M.Models ZFC)
include Z C in
theorem failure_some_iff_not_tree_tests (w A : M.Domain) :
    (∃ c, SourceFail Z w A c) ↔ ¬ AllTreeTests Z w A := by
  constructor
  · rintro ⟨c,_,d,dc,od,P,U,f,fn,surj,order,bad⟩ h
    exact bad (h P U order)
  · intro notall
    apply Classical.byContradiction
    intro none
    apply notall
    intro P U order
    apply Classical.byContradiction
    intro bad
    obtain ⟨d,f,od,fn,onto⟩ := ZFC.ordinal_enum_l C I P
    obtain ⟨c,co,succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) od
    exact none ⟨c,co,d,succ.predecessor_mem,od,P,U,f,fn0_of_function_l (ZF.modelsKP Z) fn,onto,order,bad⟩
include Z C in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem actual_ub_test_stabilizes (w R : M.Domain) :
    ∃ b, M.IsOrdinal b ∧ ∀ c, M.IsOrdinal c → M.mem b c → ∀ A, M.MemberSubset A R →
      (¬ SourceFail Z w A c ↔ AllTreeTests Z w A) := by
  obtain ⟨X,power⟩ := ZF.exists_powerSet Z R
  let φ : BinarySchema 1 := ⟨closedₛ[sourceFail_m_freeClosed _ _ _ rfl rfl rfl] sourceFail_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  have read x a : φ.denote ρ x a ↔ SourceFail Z w x a := by
    simp only [φ,schema_eval,sourceFail_sat_l Z]
    rfl
  obtain ⟨b,bo,stable⟩ := monotone_failure_stabilizes Z φ ρ X
    (fun x a _ f => ((read x a).mp f).1)
    (fun x a c _ co ac f => (read x c).mpr
      (bounded_failure_increasing Z co ac ((read x a).mp f)))
  refine ⟨b,bo,?_⟩
  intro c co bc A ar
  constructor
  · intro notfail
    apply Classical.byContradiction
    intro notall
    obtain ⟨d,bd⟩ := (failure_some_iff_not_tree_tests Z C w A).mpr notall
    exact notfail ((read A c).mp
      ((stable c co bc A ((power A).mpr ar)).mpr ⟨d,(read A d).mpr bd⟩))
  · intro all fail
    exact (failure_some_iff_not_tree_tests Z C w A).mp ⟨c,fail⟩ all
#print axioms bounded_failure_increasing
#print axioms failure_some_iff_not_tree_tests
#print axioms actual_ub_test_stabilizes
end UltimateL.HODSeat.UBScaleSource
