import UltimateL_WoodinGHLarsonVariableWitness

/-! Quotient membership for one point, with no chosen transversal. The
coordinate incidence relation is an actual set of the ambient model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonPointAt / ghLarsonPointAt_m (T f d) in M :=
  ⟪∃ p, rd_entry0_sat_l(d,p,f) ∧ rd_entry0_sat_l(d,p,T)⟫

set_predicate GhLarsonPointLarge / ghLarsonPointLarge_m (U T f) in M :=
  ⟪∃ A ∈ U, ∀ d ∈ A, GhLarsonPointAt(T,f,d)⟫

set_predicate GhLarsonPointClass / ghLarsonPointClass_m (U T q a) in M :=
  ⟪∃ f, rd_entry0_sat_l(f,a,q) ∧ GhLarsonPointLarge(U,T,f)⟫

include Z in
theorem gh_larson_point_large_invariant
    {D U κ T f f' : M.Domain} (base : FilterZF.Base_d (ℳ:=M) D U)
    (ff : Fn0_d D κ f) (eq : Rp_eq_d κ U f f') :
    GhLarsonPointLarge (M:=M) U T f → GhLarsonPointLarge (M:=M) U T f' := by
  rintro ⟨A,au,hit⟩
  obtain ⟨B,bu,match'⟩ := eq
  obtain ⟨C,cu,ca,cb⟩ := base.meet A B au bu
  refine ⟨C,cu,fun d dc => ?_⟩
  obtain ⟨p,dp,pt⟩ := hit d (ca d dc)
  obtain ⟨q,_,dq,dq'⟩ := match' d (cb d dc)
  obtain rfl := (fn0_function_l K ff).1.2 d p q dp dq
  exact ⟨p,dq',pt⟩

include Z in
theorem gh_larson_quotient_point_exists
    {D U κ T P H X q : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (reps : ∀ f, M.mem f H → Fn0_d D κ f) :
    ∃ F, (∀ a, M.mem a F → M.mem a P) ∧
      ∀ f a, Rd_entry_d f a q →
        (M.mem a F ↔ M.mem a P ∧ GhLarsonPointLarge (M:=M) U T f) := by
  obtainₛ F,ff := ⟪a ∈ P | GhLarsonPointClass(U,T,q,a)⟫
  refine ⟨F,fun a af => ((ff a).mp af).1,fun f a fa => ?_⟩
  constructor
  · intro af
    obtain ⟨ap,f',f'a,large⟩ := (ff a).mp af
    have eq := (qdata.read f' f a a f'a fa).1.mp rfl
    exact ⟨ap,gh_larson_point_large_invariant Z base
      (reps f' (qdata.function.input_mem_of_pairMember f'a)) eq large⟩
  · rintro ⟨ap,hit⟩
    exact (ff a).mpr ⟨ap,f,fa,hit⟩

#print axioms gh_larson_point_large_invariant
#print axioms gh_larson_quotient_point_exists
end UltimateL.Intro.RankMarker
