import ColumnLCFDLocalFunctionCode
import ColumnLCFDLocalMixedReflection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Extend the one fixed atom packet by further literal base data, while
retaining all old formula interpretations. -/
noncomputable def parameter_deck_formula (φ:Formula 1 4) (cl:φ.FreeClosed):Formula 1 4:=
  .existsE (.existsE (.conj (kpair0_m (.bound 5) (.bound 1) .newest)
    (pred_m (⟨Definitional.ClosedFormula.of_open φ cl⟩:UnarySchema 3) (fun i=>[.bound 3,.bound 4,.bound 1].get i) (.bound 2))))

theorem parameter_deck_closed (φ:Formula 1 4) (cl:φ.FreeClosed):
    (parameter_deck_formula φ cl).FreeClosed:=by
  simp only [parameter_deck_formula,Definitional.Formula.FreeClosed]
  exact ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,
    pred_m_freeClosed _ _ _ (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))) rfl⟩

include Z in
theorem parameter_deck_read {D old ext y H c:M.Domain}
    (pack:KPair_d M D old ext) (φ:Formula 1 4) (cl:φ.FreeClosed):
    Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env M 4) (parameter_deck_formula φ cl)↔
      Formula.satisfies (⟨fun i=>[y,H,c,old].get i,fun _=>old⟩:Env M 4) φ:=by
  simp only [parameter_deck_formula,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    kpair0_sat_l Z.1,pred_sat_l]
  constructor
  · rintro ⟨old',ext',pk,sat⟩
    obtain ⟨rfl,rfl⟩:=I.injective pack pk
    simp only [schema_eval,Definitional.ClosedFormula.erase_of_open] at sat
    exact (Formula.closed_env_l φ cl (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))).mp sat
  · intro sat
    refine ⟨old,ext,pack,?_⟩
    simp only [schema_eval,Definitional.ClosedFormula.erase_of_open]
    exact (Formula.closed_env_l φ cl (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))).mpr sat

#print axioms parameter_deck_read
end UltimateL.RouteCol.LCFD
