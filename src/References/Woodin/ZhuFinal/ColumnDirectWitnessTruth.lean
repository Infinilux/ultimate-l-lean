import ColumnDirectClassWitness
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

include Z in
theorem vp_local_witness_truth {n} {p:Formula 1 (n+1)} (cl:p.FreeClosed)
    {cf x D A tsec d T g:M.Domain} (fs:Fin n→M.Domain)
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (tread:∀d T,Rd_entry_d d T tsec→VpPacketSeed cf x d T)
    (tfun:M.IsSetFunction J tsec) (dt:Rd_entry_d d T tsec)
    (local':∀i y,Rd_entry_d d y (fs i)→VpPacketLocal cf x d y)
    (gLocal:∀y,Rd_entry_d d y g→VpPacketLocal cf x d y):
    VpLocalTruth p tsec (fin_cases g fs) d↔∃y,Rd_entry_d d y g∧VpLocalWitness p tsec fs d y := by
  obtain ⟨S,k,ds,pp,tc⟩:=tread d T dt
  have seed:Seed (M:=M) S x T:=⟨k,pp,tc⟩
  let N:=relativeModel Z T
  let ff:FreeVarId→N.Domain:=fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩
  have local2 (i:Fin (n+1)) y (dy:Rd_entry_d d y (fin_cases g fs i)):VpPacketLocal cf x d y:=by
    refine Fin.cases (fun dy=>gLocal y dy) (fun j dy=>local' j y dy) i dy
  have read:=vp_local_truth_read Z cl cfFn tread tfun dt local2 tc.1
  constructor
  · intro yes
    obtain ⟨u,ur,body⟩:=read.mp yes
    let v:Fin (n+1)→M.Domain:=fin_cases T (fun i=>(u i.succ).val)
    let ρ:Env M (n+2):=(⟨v,fun _=>d⟩:Env M (n+1)).push (u 0).val
    have h : Formula.satisfies ρ (la_rel_m p (.bound 1) (Fin.cases .newest (fun i=>.bound i.succ.succ))):=
      (la_rel_sat_l (ZF.models_kpi_l Z) T tc.1 p cl ⟨u,ff⟩ ρ _ _ rfl
        (Fin.cases rfl (fun _=>rfl))).mpr body
    have ly:Formula.satisfies ρ (la_m (.bound 1) .newest):=(la_sat_l K ρ _ _).mpr (u 0).property
    refine ⟨(u 0).val,ur 0,v,Fin.cases dt (fun i=>ur i.succ),?_⟩
    exact (Formula.satisfies_conj_iff ρ _ _).mpr ⟨ly,h⟩
  · rintro ⟨y,dy,v,vr,yes⟩
    have eq:=tfun.2 d (v 0) T (vr 0) dt
    let u:Fin (n+1)→N.Domain:=fin_cases
      ⟨y,(vp_direct_local_read Z cfFn ds seed).mp (gLocal y dy)⟩
      (fun i=>⟨v i.succ,(vp_direct_local_read Z cfFn ds seed).mp (local' i (v i.succ) (vr i.succ))⟩)
    let ρ:Env M (n+2):=(⟨v,fun _=>d⟩:Env M (n+1)).push y
    change Formula.satisfies ρ (vpLocalWitnessForm p) at yes
    have body:Formula.satisfies ρ (la_rel_m p (.bound 1) (Fin.cases .newest (fun i=>.bound i.succ.succ))):=by
      unfold vpLocalWitnessForm at yes
      exact (Formula.satisfies_conj_iff ρ _ _).mp yes |>.2
    have sat : Formula.satisfies (⟨u,ff⟩:Env N (n+1)) p :=
      (la_rel_sat_l (ZF.models_kpi_l Z) T tc.1 p cl (⟨u,ff⟩:Env N (n+1)) ρ
        (.bound 1) (Fin.cases .newest (fun i=>.bound i.succ.succ)) eq (Fin.cases rfl (fun _=>rfl))).mp body
    exact read.mpr ⟨u,Fin.cases dy (fun i=>vr i.succ),sat⟩

#print axioms vp_local_witness_truth
end UltimateL.RouteCol

