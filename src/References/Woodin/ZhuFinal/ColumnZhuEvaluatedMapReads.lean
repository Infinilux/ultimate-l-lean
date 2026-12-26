import ColumnZhuEvaluatedMap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4000000

theorem zhu_evaluated_map_restrict {w η C A j a b:M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C A Φ}(map:ZhuEvaluatedMap CM S j)
    (ab:Rd_entry_d a b j):
    ∃ f,M.IsSetInjectionFromTo I f a b∧
      ∀u v,Rd_entry_d u v f↔M.mem u a∧Rd_entry_d u v j:=by
  have aW:=map.inj.1.input_mem_of_pairMember ab
  obtainₛ (point) f,ff,fr:=⟪u∈a ↦ v∈b | rd_entry0_sat_l(u,v,j)⟫ using I
  case value =>
    intro u ua
    obtain ⟨v,vu,uv⟩:=map.inj.1.2.2 u (S.W0tr a aW u ua)
    exact ⟨v,(zhu_evaluated_map_mem CM map uv ab).mp ua,uv,fun v' uv'=>map.inj.1.1.2 u v v' uv uv'⟩
  exact ⟨f,⟨ff,fun u u' v uv u'v=>map.inj.2 u u' v ((fr u v).mp uv).2 ((fr u' v).mp u'v).2⟩,fr⟩

theorem zhu_evaluated_map_pair {w η C A j p a b p' a' b':M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C A Φ}(map:ZhuEvaluatedMap CM S j)(hw:M.IsOmega w)
    (pp:Rd_entry_d p p' j)(aa:Rd_entry_d a a' j)(bb:Rd_entry_d b b' j):
    KPair_d M p a b↔KPair_d M p' a' b':=by
  let φ:Formula 1 3:=kpair0_m (.bound 0) (.bound 1) (.bound 2)
  let ρ:Env M 3:=⟨fun i=>[p,a,b].get i,fun _=>p⟩
  let ρ':Env M 3:=⟨fun i=>[p',a',b'].get i,fun _=>p'⟩
  exact (kpair0_sat_l Z.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).symm.trans
    ((zhu_evaluated_map_delta CM map hw φ (kpair0_m_freeClosed _ _ _ rfl rfl rfl) (kpair0_delta_l ..)
      (by decide) ρ ρ' (Fin.cases pp (Fin.cases aa (Fin.cases bb (fun i=>i.elim0))))).trans
    (kpair0_sat_l Z.1 ρ' (.bound (0:Fin 3)) (.bound 1) (.bound 2)))

theorem zhu_evaluated_map_entry {w η C A j p a b p' a' b':M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C A Φ}(map:ZhuEvaluatedMap CM S j)(hw:M.IsOmega w)
    (pp:Rd_entry_d p p' j)(aa:Rd_entry_d a a' j)(bb:Rd_entry_d b b' j):
    Rd_entry_d a b p↔Rd_entry_d a' b' p':=by
  let φ:Formula 1 3:=rd_entry0_m (.bound 1) (.bound 2) (.bound 0)
  let ρ:Env M 3:=⟨fun i=>[p,a,b].get i,fun _=>p⟩
  let ρ':Env M 3:=⟨fun i=>[p',a',b'].get i,fun _=>p'⟩
  exact (rd_entry0_sat_l Z.1 ρ (.bound (1:Fin 3)) (.bound 2) (.bound 0)).symm.trans
    ((zhu_evaluated_map_delta CM map hw φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (rd_entry0_delta_l ..)
      (by decide) ρ ρ' (Fin.cases pp (Fin.cases aa (Fin.cases bb (fun i=>i.elim0))))).trans
    (rd_entry0_sat_l Z.1 ρ' (.bound (1:Fin 3)) (.bound 2) (.bound 0)))

#print axioms zhu_evaluated_map_restrict
#print axioms zhu_evaluated_map_pair
#print axioms zhu_evaluated_map_entry
end UltimateL.RouteCol
