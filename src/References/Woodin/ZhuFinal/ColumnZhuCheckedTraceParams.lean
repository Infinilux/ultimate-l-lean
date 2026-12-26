import ColumnZhuAmbientStableStart
import UBEffectiveFrameLow
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5500000

structure ZhuCheckedTraceParams {w U z:M.Domain}(d:ZhuCheckedCertDeck Z w U z) where
  H:M.Domain
  h:M.Domain
  R:M.Domain
  packet:M.Domain
  tr:M.TransitiveSet H
  rud:Rd_closed_d H
  wh:M.mem w H
  hf:M.IsSetFunctionFromTo J h w H
  ho:M.IsSetSurjectiveOnto J h w H
  pack:Rt_tuple_d (fun i:Fin 11=>[w,H,h,R,d.NP,d.one,d.C,d.F,d.T,d.cr,d.cd].get i) packet

include Z in
theorem zhu_checked_trace_params_exists {w U z H h R:M.Domain}(d:ZhuCheckedCertDeck Z w U z)
    (tr:M.TransitiveSet H)(rud:Rd_closed_d H)(wh:M.mem w H)(hf:M.IsSetFunctionFromTo J h w H)(ho:M.IsSetSurjectiveOnto J h w H):
    ∃p:ZhuCheckedTraceParams Z d,p.H=H∧p.h=h∧p.R=R:=by
  obtain ⟨a,ap⟩:=rt_tuple_exists_l K (fun i:Fin 11=>[w,H,h,R,d.NP,d.one,d.C,d.F,d.T,d.cr,d.cd].get i)
  exact ⟨⟨H,h,R,a,tr,rud,wh,hf,ho,ap⟩,rfl,rfl,rfl⟩

noncomputable def ZhuCheckedTraceParams.genericImage {w U z:M.Domain}{d:ZhuCheckedCertDeck Z w U z}
    (p:ZhuCheckedTraceParams Z d)(j:FullMap M E){r:E.Domain}
    (rr:E.IsSetFunctionFromTo JE r (j.map w) (j.map w)):ZhuTraceFrame ZE (d.image Z ZE j rr):=
  ⟨j.map p.H,j.map p.h,j.map p.R,
    ⟨image_omega_kp_l j.map j.inj j.full Z KE d.hw,image_transitive_l j.map j.full p.tr,
      eff_rud_closed_image ZE Z j p.rud,j.mem.mpr p.wh,
      image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full p.hf,
      fun a ah=>by
        obtain ⟨b,bh,rfl⟩:=(j.full p.H a).mp ah
        obtain ⟨i,iw,ib⟩:=p.ho b bh
        exact ⟨j.map i,j.mem.mpr iw,(image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) ZE.1 ..).mp ib⟩,
      rr⟩⟩

theorem zhu_trace_tuple_image (j:FullMap M E) {n:Nat}{a:Fin (n+1)→M.Domain}{p:M.Domain}
    (pack:Rt_tuple_d a p):Rt_tuple_d (fun i=>j.map (a i)) (j.map p):=by
  induction n generalizing p with
  | zero=>exact congrArg j.map pack
  | succ n ih=>
    obtain ⟨t,pr,tr⟩:=pack
    exact ⟨j.map t,image_kpair_l j.map j.full pr,ih tr⟩

theorem zhu_checked_trace_packet_image {w U z:M.Domain}{d:ZhuCheckedCertDeck Z w U z}
    (p:ZhuCheckedTraceParams Z d)(j:FullMap M E){r:E.Domain}
    (rr:E.IsSetFunctionFromTo JE r (j.map w) (j.map w)):
    Rt_tuple_d ((p.genericImage Z ZE j rr).fields ZE) (j.map p.packet):=by
  have eq:(p.genericImage Z ZE j rr).fields ZE=fun i:Fin 11=>j.map ([w,p.H,p.h,p.R,d.NP,d.one,d.C,d.F,d.T,d.cr,d.cd].get i):=by
    funext i
    exact Fin.cases (motive:=fun k:Fin 11=>(p.genericImage Z ZE j rr).fields ZE k=
      j.map ([w,p.H,p.h,p.R,d.NP,d.one,d.C,d.F,d.T,d.cr,d.cd].get k)) rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))))))) i
  exact eq.symm▸zhu_trace_tuple_image j p.pack

#print axioms zhu_checked_trace_params_exists
#print axioms ZhuCheckedTraceParams.genericImage
#print axioms zhu_checked_trace_packet_image
end UltimateL.RouteCol
