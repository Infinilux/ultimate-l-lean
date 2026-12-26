import ColumnZhuLocalWitnessRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem zhu_local_frame_at {R S tsec d:M.Domain} (frm:ZhuLocalFrame R S tsec) (dd:M.mem d R):
    ∃T,Rd_entry_d d T tsec∧M.IsSetFunction J tsec∧M.TransitiveSet T := by
  obtain ⟨V,fn,loc⟩:=frm.sec
  obtain ⟨T,_,dt⟩:=fn.2.1 d dd
  obtain ⟨k,pp,tc⟩:=frm.read d T dt
  exact ⟨T,dt,(fn0_function_l K fn).1,tc.1⟩

include Z in
theorem zhu_local_form_congr {R S tsec d:M.Domain}
    (frm:ZhuLocalFrame R S tsec) (dd:M.mem d R)
    {n} {p q:Formula 1 n} (pc:p.FreeClosed) (qc:q.FreeClosed)
    (fs:Fin n→M.Domain) (fsec:∀i,ZhuSection R S (fs i))
    (law:∀{N:Structure.{0}} (ρ:Env N n),Formula.satisfies ρ p↔Formula.satisfies ρ q):
    VpLocalTruth p tsec fs d↔VpLocalTruth q tsec fs d := by
  obtain ⟨T,dt,tf,tr⟩:=zhu_local_frame_at Z frm dd
  have loc i y (dy:Rd_entry_d d y (fs i)):ZhuLocal S d y:=by
    obtain ⟨V,fn,lc⟩:=fsec i
    exact lc d y dy
  rw [zhu_local_truth_read Z pc frm.read tf dt loc tr,
    zhu_local_truth_read Z qc frm.read tf dt loc tr]
  exact exists_congr fun u=>and_congr_right fun _=>law _

include Z in
theorem zhu_local_delta_ground {R S tsec d:M.Domain}
    (frm:ZhuLocalFrame R S tsec) (dd:M.mem d R)
    {n} {p:Formula 1 n} (de:p.IsDelta0) (cl:p.FreeClosed)
    (fs:Fin n→M.Domain) (fsec:∀i,ZhuSection R S (fs i)):
    VpLocalTruth p tsec fs d↔GroundTruthAt p fs d := by
  obtain ⟨T,dt,tf,tr⟩:=zhu_local_frame_at Z frm dd
  obtain ⟨k,pp,tc⟩:=frm.read d T dt
  have seed:Seed (M:=M) S d T:=⟨k,pp,tc⟩
  let N:=relativeModel Z T
  let e:FullMap N M:=⟨Subtype.val,(la_inner_l Z tr).inj,(la_inner_l Z tr).full⟩
  have loc i y (dy:Rd_entry_d d y (fs i)):ZhuLocal S d y:=by
    obtain ⟨V,fn,lc⟩:=fsec i
    exact lc d y dy
  rw [zhu_local_truth_read Z cl frm.read tf dt loc tr]
  constructor
  · rintro ⟨u,ur,yes⟩
    have z:= (delta0_image_l e.map e.inj e.full de
      (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env N n)).mp yes
    exact ⟨fun i=>(u i).val,ur,(Formula.closed_env_l p cl (ρ:=image_env_l e.map (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env N n)) (η:=⟨fun i=>(u i).val,fun _=>d⟩) rfl).mp z⟩
  · rintro ⟨u,ur,yes⟩
    let v:Fin n→N.Domain:=fun i=>⟨u i,(zhu_local_read Z seed).mp (loc i (u i) (ur i))⟩
    exact ⟨v,ur,(delta0_image_l e.map e.inj e.full de
      (⟨v,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env N n)).mpr
      ((Formula.closed_env_l p cl (ρ:=image_env_l e.map (⟨v,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env N n)) (η:=⟨u,fun _=>d⟩) rfl).mpr yes)⟩

#print axioms zhu_local_frame_at
#print axioms zhu_local_form_congr
#print axioms zhu_local_delta_ground
end UltimateL.RouteCol
