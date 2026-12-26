import ColumnZhuStableNamed
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

def ZhuStableLeast (φ:Formula 1 4) (P L b p τ a R x f g β E:M.Domain):Prop:=
  ZhuStableCandidate φ P L b p τ a R x f g β E∧
  ∀γ,M.mem γ β→∀B,¬ZhuStableCandidate φ P L b p τ a R x f g γ B

def stableMinArgs : Fin 12→Term 14 := fun i=>
  ([.bound 2,.bound 3,.bound 4,.bound 5,.bound 6,.bound 7,.bound 8,
    .bound 9,.bound 10,.bound 11,.bound 1,.bound 0]:List (Term 14)).get i

theorem stableMinArgs_closed : ∀i,(stableMinArgs i).freeSupport=[]:=by decide

def stableMinFormula (ψ:Formula 1 12):Formula 1 12:=
  .conj ψ (Formula.forallMem (.bound 10) (.forallE (.neg (ψ.bind stableMinArgs))))

theorem stableMinFormula_closed (ψ:Formula 1 12) (cl:ψ.FreeClosed):
    (stableMinFormula ψ).FreeClosed:=by
  have body := (Definitional.Formula.freeClosed_bind_iff_of_closed _ stableMinArgs_closed _).mpr cl
  change ψ.FreeClosed ∧ _
  exact ⟨cl,⟨rfl,rfl⟩,body⟩

noncomputable def zhuStableLeastFormula (φ:Formula 1 4):Formula 1 12:=
  stableMinFormula (zhuStableCandidateFormula φ)

theorem zhuStableLeastFormula_closed (φ:Formula 1 4) (hc:φ.FreeClosed):
    (zhuStableLeastFormula φ).FreeClosed:=
  stableMinFormula_closed _ (zhuStableCandidateFormula_closed φ hc)

#print axioms zhuStableLeastFormula_closed
end UltimateL.RouteCol
