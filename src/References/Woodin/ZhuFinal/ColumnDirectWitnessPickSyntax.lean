import ColumnDirectLocalTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

def vpWitnessSlots (n:Nat):Fin (n+3)→Term (n+5):=
  Fin.cases .newest (Fin.cases (.bound 1) (fun i=>.bound i.succ.succ.succ.succ))

noncomputable def vpWitnessPickFormula {n} (p:Formula 1 (n+1)):Formula 1 (n+5):=
  .disj (.conj (.mem (.bound 1) (.bound 2))
    ((factorDirectFormula (vpLocalWitnessForm p)).bind (vpWitnessSlots n)))
    (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 3)))

theorem vpWitnessPick_closed {n} {p:Formula 1 (n+1)} (cl:p.FreeClosed):(vpWitnessPickFormula p).FreeClosed:=by
  have sl:∀i,(vpWitnessSlots n i).freeSupport=[]:=Fin.cases rfl (Fin.cases rfl (fun _=>rfl))
  have hh:((factorDirectFormula (vpLocalWitnessForm p)).bind (vpWitnessSlots n)).FreeClosed:=
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ sl _).mpr (factorDirectFormula_closed (vpLocalWitnessForm_closed cl))
  exact ⟨⟨⟨rfl,rfl⟩,hh⟩,⟨⟨rfl,rfl⟩,fun i=>Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0)) i⟩⟩


end UltimateL.RouteCol

