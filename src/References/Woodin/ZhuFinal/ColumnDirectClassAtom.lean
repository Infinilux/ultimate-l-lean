import ColumnDirectLocalFrame
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

include Z in
theorem vp_class_common_functions {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U)
    {n} (fs:Fin n→M.Domain) (sec:∀i,VpClassSection cf x D (fs i)):
    ∃V,∀i,Fn0_d D V (fs i) := by
  have supply i:=vp_class_value_exists Z base (sec i)
  let ss:Fin n→M.Domain:=fun i=>Classical.choose (supply i)
  obtain ⟨V,C,F,X,Q,h,B,vt,ov,sys,car,rr⟩:=vp_class_common_system Z base fs ss (fun i=>Classical.choose_spec (supply i))
  exact ⟨V,fun i=>((sys.secs (fs i)).mp (sys.read.bounds (fs i) (ss i) (rr i)).1).1⟩

include Z in
theorem vp_class_delta_los_model {w cf x D A a U o tsec:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U) (frm:VpLocalFrame cf x D tsec)
    {n} {p:Formula 1 n} (de:p.IsDelta0) (cl:p.FreeClosed)
    (fs:Fin n→M.Domain) (ss:Fin n→(vpClassModel Z base).Domain)
    (vals:∀i,VpClassValue Z cf x D a U o (fs i) (ss i).val)
    (free:FreeVarId→(vpClassModel Z base).Domain):
    GroundLarge (M.mem · U) (VpLocalTruth p tsec fs)↔
      Formula.satisfies (⟨ss,free⟩:Env (vpClassModel Z base) n) p := by
  have sec i:=vp_class_value_section Z (vals i)
  have h:=vp_class_los_delta Z base de cl fs (fun i=>(ss i).val) vals
    (P:=fun u=>Formula.satisfies (⟨u,fun _=>o⟩:Env M n) p)
    (fun u fr=>Formula.closed_env_l p cl (ρ:=⟨u,fr⟩) (η:=⟨u,fun _=>o⟩) rfl)
  have large : GroundLarge (M.mem · U) (GroundTruthAt p fs)↔
      GroundLarge (M.mem · U) (fun d=>∃u:Fin n→M.Domain,(∀i,Rd_entry_d d (u i) (fs i))∧Formula.satisfies (⟨u,fun _=>o⟩:Env M n) p):=
    large_truth_congr (fun P pu=>base.ultra.1.1 P pu) (fun d dd=>exists_congr fun u=>and_congr_right fun _=>
      Formula.closed_env_l p cl (ρ:=⟨u,fun _=>d⟩) (η:=⟨u,fun _=>o⟩) rfl)
  let e:=vpClassMap Z base
  have im := delta0_image_l e.map e.inj e.full de (⟨ss,free⟩:Env (vpClassModel Z base) n)
  refine (large_truth_congr (fun P pu=>base.ultra.1.1 P pu) (fun d dd=>vp_local_delta_ground Z base.cfFn frm dd de cl fs sec)).trans
    (large.trans (h.trans ?_))
  exact (Formula.closed_env_l p cl (ρ:=⟨fun i=>(ss i).val,fun _=>o⟩) (η:=image_env_l e.map ⟨ss,free⟩) rfl).trans im.symm

include Z in
theorem vp_class_local_witness_read {w cf x D A a U o tsec d g:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U) (frm:VpLocalFrame cf x D tsec)
    {n} {p:Formula 1 (n+1)} (cl:p.FreeClosed) (fs:Fin n→M.Domain)
    (fsec:∀i,VpClassSection cf x D (fs i)) (gsec:VpClassSection cf x D g) (dd:M.mem d D):
    VpLocalTruth p tsec (fin_cases g fs) d↔∃y,Rd_entry_d d y g∧VpLocalWitness p tsec fs d y := by
  obtain ⟨T,dt,tf,tr⟩:=vp_local_frame_at Z frm dd
  have loc i y (dy:Rd_entry_d d y (fs i)):VpPacketLocal cf x d y:=by
    obtain ⟨V,fn,lc⟩:=fsec i
    exact lc d y dy
  obtain ⟨V,fn,lc⟩:=gsec
  exact vp_local_witness_truth Z cl fs base.cfFn frm.read tf dt loc (lc d)

#print axioms vp_class_delta_los_model
#print axioms vp_class_local_witness_read
end UltimateL.RouteCol

