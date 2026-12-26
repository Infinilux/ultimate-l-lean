import ColumnDirectClassModel
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

noncomputable def vpLocalForm {n:Nat} (p:Formula 1 n):Formula 1 (n+1):=
  la_rel_m p .newest (fun i=>.bound i.succ)
theorem vpLocalForm_closed {n} {p:Formula 1 n} (cl:p.FreeClosed):(vpLocalForm p).FreeClosed:=
  la_rel_closed_l p cl _ _ rfl (fun _=>rfl)

noncomputable def vpLocalWitnessForm {n} (p:Formula 1 (n+1)):Formula 1 (n+2):=
  .conj (la_m (.bound 1) .newest) (la_rel_m p (.bound 1) (Fin.cases .newest (fun i=>.bound i.succ.succ)))
theorem vpLocalWitnessForm_closed {n} {p:Formula 1 (n+1)} (cl:p.FreeClosed):(vpLocalWitnessForm p).FreeClosed:=
  ⟨la_m_freeClosed _ _ rfl rfl,la_rel_closed_l p cl _ _ rfl (Fin.cases rfl (fun _=>rfl))⟩

def VpLocalTruth {n} (p:Formula 1 n) (tsec:M.Domain) (fs:Fin n→M.Domain) (d:M.Domain):Prop :=
  GroundTruthAt (vpLocalForm p) (fin_cases tsec fs) d

def VpLocalWitness {n} (p:Formula 1 (n+1)) (tsec:M.Domain) (fs:Fin n→M.Domain) (d y:M.Domain):Prop :=
  GroundDirectAt (vpLocalWitnessForm p) (fin_cases tsec fs) d y

include Z in
theorem vp_local_truth_read {n} {p:Formula 1 n} (cl:p.FreeClosed)
    {tsec cf x D A d T:M.Domain} {fs:Fin n→M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (tread:∀d T,Rd_entry_d d T tsec→VpPacketSeed cf x d T)
    (tfun:M.IsSetFunction J tsec) (dt:Rd_entry_d d T tsec)
    (local':∀i u,Rd_entry_d d u (fs i)→VpPacketLocal cf x d u)
    (tr:M.TransitiveSet T) :
    VpLocalTruth p tsec fs d ↔
      ∃u:Fin n→(relativeModel Z T).Domain,(∀i,Rd_entry_d d (u i).val (fs i))∧
        Formula.satisfies (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env (relativeModel Z T) n) p := by
  obtain ⟨S,k,ds,pp,tc⟩:=tread d T dt
  have seed:Seed (M:=M) S x T:=⟨k,pp,tc⟩
  constructor
  · rintro ⟨v,vr,yes⟩
    have eq:=tfun.2 d (v 0) T (vr 0) dt
    let u:Fin n→(relativeModel Z T).Domain:=fun i=>⟨v i.succ,(vp_direct_local_read Z cfFn ds seed).mp (local' i (v i.succ) (vr i.succ))⟩
    have read:Formula.satisfies (⟨v,fun _=>d⟩:Env M (n+1)) (vpLocalForm p)↔
        Formula.satisfies (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env (relativeModel Z T) n) p :=
      la_rel_sat_l (ZF.models_kpi_l Z) T tr p cl _ _ _ _ eq (fun _=>rfl)
    exact ⟨u,fun i=>vr i.succ,read.mp yes⟩
  · rintro ⟨u,ur,yes⟩
    let v:Fin (n+1)→M.Domain:=fin_cases T (fun i=>(u i).val)
    refine ⟨v,Fin.cases dt ur,?_⟩
    exact (la_rel_sat_l (ZF.models_kpi_l Z) T tr p cl _ _ _ _ rfl (fun _=>rfl)).mpr yes

theorem vp_local_exists_read {n} {p:Formula 1 (n+1)} (_cl:p.FreeClosed)
    (tsec:M.Domain) (fs:Fin n→M.Domain) (d:M.Domain):
    VpLocalTruth (.existsE p) tsec fs d↔∃y,VpLocalWitness p tsec fs d y := by
  unfold VpLocalTruth VpLocalWitness GroundTruthAt GroundDirectAt
  simp only [vpLocalForm,la_rel_m,Formula.satisfies_exists_iff,vpLocalWitnessForm,Formula.satisfies_conj_iff]
  constructor
  · rintro ⟨u,ur,y,la,body⟩
    exact ⟨y,u,ur,la,body⟩
  · rintro ⟨y,u,ur,la,body⟩
    exact ⟨u,ur,y,la,body⟩

include Z in
theorem vp_local_witness_local {n} {p:Formula 1 (n+1)}
    {cf x D A tsec d y:M.Domain} {fs:Fin n→M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (tread:∀d T,Rd_entry_d d T tsec→VpPacketSeed cf x d T)
    (yes:VpLocalWitness p tsec fs d y):
    VpPacketLocal cf x d y := by
  obtain ⟨u,ur,hit⟩:=yes
  obtain ⟨S,k,ds,pp,tc⟩:=tread d (u 0) (ur 0)
  let ρ : Env M (n+2) := (⟨u,fun _=>d⟩:Env M (n+1)).push y
  change Formula.satisfies ρ (vpLocalWitnessForm p) at hit
  have h : Formula.satisfies ρ (la_m (.bound 1) .newest) := by
    unfold vpLocalWitnessForm at hit
    exact (Formula.satisfies_conj_iff ρ _ _).mp hit |>.1
  have la:La_d (u 0) y := (la_sat_l K ρ (.bound 1) .newest).mp h
  exact (vp_direct_local_read Z cfFn ds ⟨k,pp,tc⟩).mpr la

#print axioms vp_local_truth_read
#print axioms vp_local_exists_read
#print axioms vp_local_witness_local
end UltimateL.RouteCol

