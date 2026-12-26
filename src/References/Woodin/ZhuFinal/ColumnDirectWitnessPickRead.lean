import ColumnDirectWitnessPickSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

noncomputable def vpWitnessPickSchema {n} (p:Formula 1 (n+1)) (cl:p.FreeClosed):BinarySchema (n+3):=
  ⟨Definitional.ClosedFormula.of_open (vpWitnessPickFormula p) (vpWitnessPick_closed cl)⟩
def vpWitnessPickEnv {n} (A o tsec:M.Domain) (fs:Fin n→M.Domain):Env M (n+3):=
  ⟨fin_cases A (fin_cases o (fin_cases tsec fs)),fun _=>o⟩

include Z in
theorem vp_witness_pick_read {n} {p:Formula 1 (n+1)} (cl:p.FreeClosed)
    (A o tsec d y:M.Domain) (fs:Fin n→M.Domain):
    (vpWitnessPickSchema p cl).denote (vpWitnessPickEnv A o tsec fs) d y↔
      (M.mem d A∧VpLocalWitness p tsec fs d y)∨(¬M.mem d A∧y=o) := by
  let ρ:Env M (n+5):=((vpWitnessPickEnv A o tsec fs).push d).push y
  simp only [vpWitnessPickSchema,schema_eval,Definitional.ClosedFormula.erase_of_open]
  change Formula.satisfies ρ (vpWitnessPickFormula p)↔_
  simp only [vpWitnessPickFormula,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
  change (M.mem d A ∧ Formula.satisfies ρ ((factorDirectFormula (vpLocalWitnessForm p)).bind (vpWitnessSlots n)))∨(¬M.mem d A∧y=o) ↔_
  refine or_congr (and_congr_right fun _=>?_) Iff.rfl
  let η:Env M (n+3):=((⟨fin_cases tsec fs,fun _=>o⟩:Env M (n+1)).push d).push y
  have vars : ∀i,(vpWitnessSlots n i).eval ρ=η.bound i:=by
    intro i
    refine Fin.cases rfl (Fin.cases rfl (fun i=>?_)) i
    rfl
  rw [Formula.satisfies_bind_closed_l ⟨_,factorDirectFormula_closed (vpLocalWitnessForm_closed cl)⟩ ρ (.bound 3) (vpWitnessSlots n)]
  exact (Formula.closed_env_l _ (factorDirectFormula_closed (vpLocalWitnessForm_closed cl)) (funext vars)).trans
    (factorDirectFormula_read Z (vpLocalWitnessForm_closed cl) (fin_cases tsec fs) d y)

#print axioms vp_witness_pick_read
end UltimateL.RouteCol

