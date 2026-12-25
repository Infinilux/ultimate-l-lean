import UltimateL_WoodinGHRealParameter
import UltimateL_WoodinGHVoteObFiber
import UltimateL_WoodinGHEscapeRelations
import UltimateL_WoodinGHLarsonThinPowersets
import UltimateL_WoodinSTTraceAntecedent
import YesMetaZFC.SetTheory.Card.Cantor
import YesMetaZFC.SetTheory.OrdinalChoice
import YesMetaZFC.SetTheory.InnerModel.HOD.Presentation

/-! In the actual real-generated situation, identify the obstruction to
the real-uniformization branch of Steel--Trang Theorem 1. No assertion
that the absence of a largest Suslin cardinal implies AD_R is used here.
The graph and all ordinal-definition codes are *internal* sets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R A S B a D : M.Domain}

include Z in
/-- AD and internal DC make the OD(a) part of any family of reals
countable. The ordinal bounds and the injection into ω belong to M. -/
theorem gh_st_ob_countable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (br : M.MemberSubset B R) (all : ∀ y, M.mem y B → Ob_d a y) :
    M.CardinalLessOrEqual J B w := by
  obtain ⟨κ,ok,cover⟩ := ob_code_bound_l Z all
  let φ : BinarySchema 2 := ⟨closedₛ .conj (.mem .newest (.bound 2))
    (ob_eval_m .newest (.bound 3) (.bound 1))⟩
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => a),fun _ => a⟩
  have read y q : φ.denote ρ y q ↔ M.mem q κ ∧ Ob_eval_d J q a y := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,ob_eval_sat_l J Z.1]
    rfl
  obtain ⟨F,fn,get⟩ := ZF.ordinal_uniformize_l Z φ ρ ok (D:=B)
    (fun y yb => (cover y yb).imp (fun q h => (read y q).mpr h))
    (fun y q _ h => ((read y q).mp h).1)
  refine gh_larson_AD_wellorderable_real_codes_countable Z real ad dc ok
    ⟨F,fn0_function_l K fn,?_⟩ (ZF.exists_inclusionInjection Z J br)
  intro y t q yq tq
  exact ob_eval_unique_l J Z ((read y q).mp (get y q yq)).2 ((read t q).mp (get t q tq)).2

include Z in
theorem gh_st_baire_uncountable (real : Baire_d J w R) :
    ¬ M.CardinalLessOrEqual J R w := by
  rintro ⟨_,inj⟩
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z w
  obtain ⟨_,enc⟩ := gh_larson_subsets_of_omega_into_reals Z real fun p pp => (pow p).mp pp
  have cantor := ZF.cardinalLess_powerSet Z J pow
  exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z J cantor.1
    (ZF.exists_compositionInjection Z J enc inj))

/-- C(p,y) says y is not definable from A,p and ordinal parameters.
The ordinal evaluation predicate uses codes of M, not an external list
of standard formulas. -/
set_predicate GhSTAvoid / ghSTAvoid_m (R A C) in M using Z, J, Z.1 :=
  ⟪∀ p y, rd_entry0_sat_l(p,y,C) ↔
    p ∈ R ∧ y ∈ R ∧ ¬∃ q, GhValue(q,A,p,y)⟫

include Z in
theorem gh_st_avoid_relation (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (whole : ∀ y, La_d S y) :
    ∃ C, M.IsSetRelationOn J C R ∧ GhSTAvoid Z R A C ∧
      (∀ p, M.mem p R → ∃ B, M.CardinalLessOrEqual J B w ∧
        ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ Rd_entry_d p y C) ∧
      GhTotalPairs (M:=M) R C ∧ ¬ GhChoiceGraph Z R C := by
  obtainₛ C,rel,read := ⟪p,y ∈ R | ¬∃ q, GhValue(q,A,p,y)⟫ using J
  have count p (pr : M.mem p R) : ∃ B, M.CardinalLessOrEqual J B w ∧
      ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ Rd_entry_d p y C := by
    obtainₛ B,row := ⟪y ∈ R | ¬ rd_entry0_sat_l(p,y,C)⟫
    obtain ⟨a,pair⟩ := J.total A p
    refine ⟨B,gh_st_ob_countable Z (a:=a) real ad dc (fun y h => ((row y).mp h).1) ?_,row⟩
    intro y yb
    obtain ⟨yr,miss⟩ := (row y).mp yb
    obtain ⟨q,b,ab,val⟩ : ∃ q, GhValue Z q A p y :=
      Classical.byContradiction fun no => miss ((read p y).mpr ⟨pr,yr,no⟩)
    obtain rfl := kpair_unique_l M Z.1 pair ab
    exact (ob_code_l J Z).mpr ⟨q,val⟩
  refine ⟨C,rel,read,count,?_,?_⟩
  · intro p pr
    obtain ⟨B,tiny,row⟩ := count p pr
    apply Classical.byContradiction
    intro empty
    have eq : R=B := Z.1.eq_of_same_members R B fun y =>
      ⟨fun yr => (row y).mpr ⟨yr,fun h => empty ⟨y,yr,h⟩⟩,fun yb => ((row y).mp yb).1⟩
    exact gh_st_baire_uncountable Z real (eq.symm ▸ tiny)
  rintro ⟨F,fn,pick⟩
  obtain ⟨q,p,_,pr,a,pair,val⟩ := gh_one_real_parameter Z real ar seed (whole F)
  obtain ⟨y,_,py⟩ := fn.2.2 p pr
  have op := (ob_pair_components_l Z a (ob_parameter_l Z a) pair).2
  have oy := gh_ob_entry Z fn.1 op ((ob_code_l J Z).mpr ⟨q,val⟩) py
  obtain ⟨t,ev⟩ := (ob_code_l J Z).mp oy
  exact ((read p y).mp (pick p y py)).2.2 ⟨t,a,pair,ev⟩

/-- Apply the diagonal to the literal UB-generated N. The parameter
A is N's actual generator, not an arbitrary outside code. -/
theorem gh_st_trace_unselectable : GhTraced fun {N} W R => ∀ w,
    Baire_d (kp_pair_l (ZF.modelsKP W)) w R →
    ∃ A S C, N.MemberSubset A R ∧ Seed (M:=N) A R S ∧ (∀ y, La_d S y) ∧
      GhSTAvoid W R A C ∧ GhTotalPairs (M:=N) R C ∧ ¬ GhChoiceGraph W R C := by
  intro V C cnt pc tr v R A S outer sub ub t D w real
  let W := la_model_zf_l S D t.transitive
  let B : (relativeModel D S).Domain := ⟨A,t.contains_left D⟩
  obtain ⟨ad,_,z,_,nr,_,dc,_⟩ := gh_traced_local_ad_plus_checked V C cnt pc tr outer sub ub t
  obtain rfl : z=w := nr.1.eq_l W.1 real.1
  obtain ⟨s,hs⟩ := seed_exists W B (t.real D)
  have eqs : s.val=S := (hs.image D W (la_inner_l D t.transitive)).unique D t
  have all : ∀ y : (relativeModel D S).Domain, La_d s y := by
    have eq : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : (relativeModel D S).Domain) := Subtype.ext eqs
    rw [eq]
    exact la_model_all_l D t.transitive
  have ar : (relativeModel D S).MemberSubset B (t.real D) := fun y h => sub y.val h
  obtain ⟨G,_,avoid,_,total,miss⟩ := gh_st_avoid_relation W real ad dc ar hs all
  exact ⟨B,s,G,ar,hs,all,avoid,total,miss⟩

#print axioms gh_st_ob_countable
#print axioms gh_st_baire_uncountable
#print axioms gh_st_avoid_relation
#print axioms gh_st_trace_unselectable
end UltimateL.Intro.RankMarker
