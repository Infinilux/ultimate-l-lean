import ColumnZhuClassCollect
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem zhu_local_truth_read {n} {p:Formula 1 n} (cl:p.FreeClosed)
    {tsec S d T:M.Domain} {fs:Fin n→M.Domain}
    (tread:∀d T,Rd_entry_d d T tsec→Seed (M:=M) S d T)
    (tfun:M.IsSetFunction J tsec) (dt:Rd_entry_d d T tsec)
    (local':∀i u,Rd_entry_d d u (fs i)→ZhuLocal S d u)
    (tr:M.TransitiveSet T) :
    VpLocalTruth p tsec fs d ↔
      ∃u:Fin n→(relativeModel Z T).Domain,(∀i,Rd_entry_d d (u i).val (fs i))∧
        Formula.satisfies (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env (relativeModel Z T) n) p := by
  have seed:=tread d T dt
  constructor
  · rintro ⟨v,vr,yes⟩
    have eq:=tfun.2 d (v 0) T (vr 0) dt
    let u:Fin n→(relativeModel Z T).Domain:=fun i=>⟨v i.succ,(zhu_local_read Z seed).mp (local' i (v i.succ) (vr i.succ))⟩
    have read:Formula.satisfies (⟨v,fun _=>d⟩:Env M (n+1)) (vpLocalForm p)↔
        Formula.satisfies (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env (relativeModel Z T) n) p :=
      la_rel_sat_l (ZF.models_kpi_l Z) T tr p cl _ _ _ _ eq (fun _=>rfl)
    exact ⟨u,fun i=>vr i.succ,read.mp yes⟩
  · rintro ⟨u,ur,yes⟩
    let v:Fin (n+1)→M.Domain:=fin_cases T (fun i=>(u i).val)
    refine ⟨v,Fin.cases dt ur,?_⟩
    exact (la_rel_sat_l (ZF.models_kpi_l Z) T tr p cl _ _ _ _ rfl (fun _=>rfl)).mpr yes

include Z in
theorem zhu_local_witness_local {n} {p:Formula 1 (n+1)}
    {S tsec d y:M.Domain} {fs:Fin n→M.Domain}
    (tread:∀d T,Rd_entry_d d T tsec→Seed (M:=M) S d T)
    (yes:VpLocalWitness p tsec fs d y):
    ZhuLocal S d y := by
  obtain ⟨u,ur,hit⟩:=yes
  have seed:=tread d (u 0) (ur 0)
  let ρ : Env M (n+2) := (⟨u,fun _=>d⟩:Env M (n+1)).push y
  change Formula.satisfies ρ (vpLocalWitnessForm p) at hit
  have h : Formula.satisfies ρ (la_m (.bound 1) .newest) := by
    unfold vpLocalWitnessForm at hit
    exact (Formula.satisfies_conj_iff ρ _ _).mp hit |>.1
  have la:La_d (u 0) y := (la_sat_l K ρ (.bound 1) .newest).mp h
  exact (zhu_local_read Z seed).mpr la

#print axioms zhu_local_truth_read
#print axioms zhu_local_witness_local
end UltimateL.RouteCol
