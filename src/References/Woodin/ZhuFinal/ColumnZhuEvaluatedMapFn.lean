import ColumnZhuEvaluatedMapReads
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4000000

theorem zhu_evaluated_map_fn {w η C A j p a b p' a' b':M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C A Φ}(map:ZhuEvaluatedMap CM S j)(hw:M.IsOmega w)
    (pp:Rd_entry_d p p' j)(aa:Rd_entry_d a a' j)(bb:Rd_entry_d b b' j):
    Fn0_d a b p↔Fn0_d a' b' p':=by
  let φ:Formula 1 3:=fn0_m (.bound 1) (.bound 2) (.bound 0)
  let ρ:Env M 3:=⟨fun i=>[p,a,b].get i,fun _=>p⟩
  let ρ':Env M 3:=⟨fun i=>[p',a',b'].get i,fun _=>p'⟩
  exact (fn0_sat_l Z.1 ρ (.bound (1:Fin 3)) (.bound 2) (.bound 0)).symm.trans
    ((zhu_evaluated_map_delta CM map hw φ (fn0_m_freeClosed _ _ _ rfl rfl rfl) (fn0_delta_l ..)
      (by decide) ρ ρ' (Fin.cases pp (Fin.cases aa (Fin.cases bb (fun i=>i.elim0))))).trans
    (fn0_sat_l Z.1 ρ' (.bound (1:Fin 3)) (.bound 2) (.bound 0)))

#print axioms zhu_evaluated_map_fn
end UltimateL.RouteCol
