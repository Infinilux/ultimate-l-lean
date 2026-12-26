import ColumnDirectFullCore
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

structure VpLocalFrame (cf x D tsec:M.Domain):Prop where
  sec:VpClassSection cf x D tsec
  read:∀d T,Rd_entry_d d T tsec→VpPacketSeed cf x d T

include Z in
theorem vp_local_frame_at {cf x D tsec d:M.Domain} (frm:VpLocalFrame cf x D tsec) (dd:M.mem d D):
    ∃T,Rd_entry_d d T tsec∧M.IsSetFunction J tsec∧M.TransitiveSet T := by
  obtain ⟨V,fn,loc⟩:=frm.sec
  obtain ⟨T,_,dt⟩:=fn.2.1 d dd
  obtain ⟨S,k,ds,pp,tc⟩:=frm.read d T dt
  exact ⟨T,dt,(fn0_function_l K fn).1,tc.1⟩

include Z in
theorem vp_local_form_congr {cf x D A tsec d:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (frm:VpLocalFrame cf x D tsec) (dd:M.mem d D)
    {n} {p q:Formula 1 n} (pc:p.FreeClosed) (qc:q.FreeClosed)
    (fs:Fin n→M.Domain) (fsec:∀i,VpClassSection cf x D (fs i))
    (law:∀{N:Structure.{0}} (ρ:Env N n),Formula.satisfies ρ p↔Formula.satisfies ρ q):
    VpLocalTruth p tsec fs d↔VpLocalTruth q tsec fs d := by
  obtain ⟨T,dt,tf,tr⟩:=vp_local_frame_at Z frm dd
  have loc i y (dy:Rd_entry_d d y (fs i)):VpPacketLocal cf x d y:=by
    obtain ⟨V,fn,lc⟩:=fsec i
    exact lc d y dy
  rw [vp_local_truth_read Z pc cfFn frm.read tf dt loc tr,
    vp_local_truth_read Z qc cfFn frm.read tf dt loc tr]
  exact exists_congr fun u=>and_congr_right fun _=>law _

include Z in
theorem vp_local_delta_ground {cf x D A tsec d:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (frm:VpLocalFrame cf x D tsec) (dd:M.mem d D)
    {n} {p:Formula 1 n} (de:p.IsDelta0) (cl:p.FreeClosed)
    (fs:Fin n→M.Domain) (fsec:∀i,VpClassSection cf x D (fs i)):
    VpLocalTruth p tsec fs d↔GroundTruthAt p fs d := by
  obtain ⟨T,dt,tf,tr⟩:=vp_local_frame_at Z frm dd
  obtain ⟨S,k,ds,pp,tc⟩:=frm.read d T dt
  have seed:Seed (M:=M) S x T:=⟨k,pp,tc⟩
  let N:=relativeModel Z T
  let e:FullMap N M:=⟨Subtype.val,(la_inner_l Z tr).inj,(la_inner_l Z tr).full⟩
  have loc i y (dy:Rd_entry_d d y (fs i)):VpPacketLocal cf x d y:=by
    obtain ⟨V,fn,lc⟩:=fsec i
    exact lc d y dy
  rw [vp_local_truth_read Z cl cfFn frm.read tf dt loc tr]
  constructor
  · rintro ⟨u,ur,yes⟩
    have z:= (delta0_image_l e.map e.inj e.full de
      (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env N n)).mp yes
    exact ⟨fun i=>(u i).val,ur,(Formula.closed_env_l p cl (ρ:=image_env_l e.map (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env N n)) (η:=⟨fun i=>(u i).val,fun _=>d⟩) rfl).mp z⟩
  · rintro ⟨u,ur,yes⟩
    let v:Fin n→N.Domain:=fun i=>⟨u i,(vp_direct_local_read Z cfFn ds seed).mp (loc i (u i) (ur i))⟩
    exact ⟨v,ur,(delta0_image_l e.map e.inj e.full de
      (⟨v,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env N n)).mpr
      ((Formula.closed_env_l p cl (ρ:=image_env_l e.map (⟨v,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env N n)) (η:=⟨u,fun _=>d⟩) rfl).mpr yes)⟩

#print axioms vp_local_form_congr
#print axioms vp_local_delta_ground
end UltimateL.RouteCol

