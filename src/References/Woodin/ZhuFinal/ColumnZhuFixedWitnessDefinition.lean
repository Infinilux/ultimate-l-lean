import UBDerivedGroundMixedParams
import UltimateL_WoodinGHFamilyAlternatives
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 3000000

/-- The literal original three-real decoder, not a substitute root
condition. This object-language truth is evaluated in the indicated
real universe and uses the original syntax. -/
noncomputable def zhuFixedWitness_m {n} (E R x f g:Term n):Formula 1 n :=
  .conj (Formula.subset E R) (rt_lower_m (ghTraceReal decode decode_closed) E R (fun i=>[x,f,g].get i))

theorem zhuFixedWitness_m_freeClosed {n} (E R x f g:Term n)
    (hE:E.freeSupport=[]) (hR:R.freeSupport=[]) (hx:x.freeSupport=[])
    (hf:f.freeSupport=[]) (hg:g.freeSupport=[]):
    (zhuFixedWitness_m E R x f g).FreeClosed:=by
  refine ⟨?_,rt_lower_closed_l _ E R _ hE hR (Fin.cases hx (Fin.cases hf (Fin.cases hg (fun i=>i.elim0))))⟩
  exact (Formula.subset_freeClosed_iff ..).mpr ⟨hE,hR⟩

def ZhuFixedWitness (E R x f g:M.Domain):Prop :=
  M.MemberSubset E R ∧ GhFixedGoal x f g E R

theorem zhuFixedWitness_sat_l (hE:Extensional M) {n} (ρ:Env M n) (E R x f g:Term n):
    Formula.satisfies ρ (zhuFixedWitness_m E R x f g)↔
      ZhuFixedWitness (E.eval ρ) (R.eval ρ) (x.eval ρ) (f.eval ρ) (g.eval ρ) := by
  simp only [zhuFixedWitness_m,Formula.satisfies_conj_iff]
  have eq:(fun i:Fin 3=>([x,f,g].get i).eval ρ)=fun i=>[x.eval ρ,f.eval ρ,g.eval ρ].get i:=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  exact and_congr (Formula.satisfies_subset_iff ρ E R) ((rt_lower_sat_l hE _ ρ E R _).trans (Iff.of_eq (congrArg (Rt_truth_d (E.eval ρ) (R.eval ρ) (ghTraceReal decode decode_closed)) eq)))

attribute [local simp] zhuFixedWitness_m_freeClosed

/-- Choose the first actual ordinal evaluation code, rather than
asserting that an arbitrary determinacy model has an OD-real witness.
The parameter O may still include the genuine high ordinal code. -/
set_predicate ZhuLeastWitness / zhuLeastWitness_m (O R x f g q E) in M using Z,Z.1,J,K :=
  ⟪KP.ord0_sat_l(q)∧ob_eval_sat_l(q,O,E)∧zhuFixedWitness_sat_l(E,R,x,f,g)∧
    ∀r∈q,∀B,ob_eval_sat_l(r,O,B)→¬zhuFixedWitness_sat_l(B,R,x,f,g)⟫

set_predicate ZhuWitnessBit / zhuWitnessBit_m (O R x f g u) in M using Z,Z.1,J :=
  ⟪∃q E,ZhuLeastWitness(O,R,x,f,g,q,E)∧u∈E⟫

/-- This minimum exists whenever one witness is OD from the specified
mixed parameter. All minimizations are object-model ordinal minima. -/
theorem zhu_least_witness {O R x f g E:M.Domain}
    (od:Ob_d O E) (hit:ZhuFixedWitness E R x f g):
    ∃ q B,ZhuLeastWitness Z O R x f g q B := by
  obtain ⟨s,ev⟩ := (ob_code_l J Z).mp od
  have os:M.IsOrdinal s := ev.elim (fun _ h=>od_eval_ordinal_l J Z h.1)
  let body : Formula 1 6 := .existsE (.conj (ob_eval_m (.bound 1) (.bound 2) .newest)
      (zhuFixedWitness_m .newest (.bound 3) (.bound 4) (.bound 5) (.bound 6)))
  have closed : body.FreeClosed := ⟨ob_eval_m_freeClosed _ _ _ rfl rfl rfl,
    zhuFixedWitness_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩
  let φ:UnarySchema 5 := ⟨Definitional.ClosedFormula.of_open body closed⟩
  let ρ:Env M 5 := ⟨fun i=>[O,R,x,f,g].get i,fun _=>O⟩
  have read r : φ.denote ρ r ↔ ∃ B,Ob_eval_d J r O B∧ZhuFixedWitness B R x f g := by
    simp only [φ,body,schema_eval,Definitional.ClosedFormula.erase_of_open,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      ob_eval_sat_l J Z.1,zhuFixedWitness_sat_l Z.1]
    rfl
  obtain ⟨q,oq,yes,least⟩:=ZF.ordinal_min_l Z φ ρ os ((read s).mpr ⟨E,ev,hit⟩)
  obtain ⟨B,qb,h⟩:=(read q).mp yes
  exact ⟨q,B,oq,qb,h,fun r rq Y ry hy=>least r rq ((read r).mpr ⟨Y,ry,hy⟩)⟩

theorem zhu_least_witness_unique {O R x f g q E r B:M.Domain}
    (a:ZhuLeastWitness Z O R x f g q E) (b:ZhuLeastWitness Z O R x f g r B):
    q=r∧E=B := by
  rcases KP.ordinal_trichotomy_l K a.1 b.1 with eq|lt|gt
  · subst r
    exact ⟨rfl,ob_eval_unique_l J Z a.2.1 b.2.1⟩
  · exact (b.2.2.2 q lt E a.2.1 a.2.2.1).elim
  · exact (a.2.2.2 r gt B b.2.1 b.2.2.1).elim

theorem zhu_witness_bit_exact {O R x f g q E:M.Domain}
    (a:ZhuLeastWitness Z O R x f g q E):
    ∀u,ZhuWitnessBit Z O R x f g u↔M.mem u E :=by
  intro u
  exact ⟨fun ⟨r,B,b,ub⟩=>(zhu_least_witness_unique Z a b).2.symm▸ub,
    fun ue=>⟨q,E,a,ue⟩⟩

#print axioms zhuFixedWitness_sat_l
#print axioms zhu_least_witness
#print axioms zhu_least_witness_unique
#print axioms zhu_witness_bit_exact
end UltimateL.RouteCol
