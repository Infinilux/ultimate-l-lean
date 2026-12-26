import ColumnZhuStableTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

def stableBitArgs:Fin 4→Term 5:=fun i=>([.bound 1,.newest,.bound 3,.bound 4]:List (Term 5)).get i
theorem stableBitArgs_closed:∀i,(stableBitArgs i).freeSupport=[]:=by decide

def stableBitFormula (φ:Formula 1 4):Formula 1 4:=
  .existsE (.conj (φ.bind stableBitArgs) (.mem (.bound 2) .newest))

theorem stableBitFormula_closed (φ:Formula 1 4)(cl:φ.FreeClosed):
    (stableBitFormula φ).FreeClosed:=
  ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _ stableBitArgs_closed _).mpr cl,⟨rfl,rfl⟩⟩

def stableBitEnv (ρ:Env M 4) (E:M.Domain):Env M 4:=
  ⟨fun i=>[ρ.bound 0,E,ρ.bound 2,ρ.bound 3].get i,ρ.free⟩

theorem stableBitFormula_read (φ:Formula 1 4) (ρ:Env M 4):
    Formula.satisfies ρ (stableBitFormula φ)↔
    ∃E,Formula.satisfies (stableBitEnv ρ E) φ∧M.mem (ρ.bound 1) E:=by
  simp only [stableBitFormula,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_bind,
    Formula.satisfies_mem_iff]
  apply exists_congr;intro E
  have eq:Definitional.Env.substitute (ρ.push E) stableBitArgs=stableBitEnv ρ E:=by
    apply congrArg (fun h=>(⟨h,ρ.free⟩:Env M 4))
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))) i
  rw [eq]
  rfl

def stableBitSetArgs:Fin 8→Term 8:=fun i=>
  ([.bound 1,.bound 2,.bound 3,.bound 4,.bound 5,.bound 6,.bound 7,.newest]:List (Term 8)).get i

theorem stableBitSetArgs_closed:∀i,(stableBitSetArgs i).freeSupport=[]:=by decide

include Z in
/-- Actual old separation. It builds the candidate trace from the
one fixed p's forcing relation; no input old set with these bits and
no choice of a ground representative is needed. -/
theorem zhu_stable_forced_bit_set (φ:Formula 1 4)(cl:φ.FreeClosed)
    {P L b p τ a β R:M.Domain}:
    ∃E,M.MemberSubset E R∧∀r,M.mem r E↔M.mem r R∧
      ZhuStableForce (stableBitFormula φ) P L b p τ a β r:=by
  let F:=zhuStableForceFormula (stableBitFormula φ)
  have fc:=zhuStableForceFormula_closed _ (stableBitFormula_closed φ cl)
  let sch:UnarySchema 7:=⟨Definitional.ClosedFormula.of_open (F.bind stableBitSetArgs)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed _ stableBitSetArgs_closed _).mpr fc)⟩
  let ρ:Env M 7:=⟨fun i=>[P,L,b,p,τ,a,β].get i,fun _=>P⟩
  have read r:sch.denote ρ r↔ZhuStableForce (stableBitFormula φ) P L b p τ a β r:=by
    simp only [sch,schema_eval,Definitional.ClosedFormula.erase_of_open,Formula.satisfies_bind,
      F,zhuStableForceFormula_read Z _ (stableBitFormula_closed φ cl)]
    rfl
  obtain ⟨E,er⟩:=ZF.separation_exists_d Z sch ρ R
  exact ⟨E,fun r h=>((er r).mp h).1,fun r=>(er r).trans (and_congr_right (fun _=>read r))⟩

#print axioms stableBitFormula_read
#print axioms zhu_stable_forced_bit_set
end UltimateL.RouteCol
