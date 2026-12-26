import UBEffectiveQOriginalTrace
import ColumnZhuGTGSourceInner
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000

include Z in
/-- Read the actual whole-collapse source query's SAME 30 witnesses
and reconstruct the native fixed ground deck. The chosen trace
packet is literally the original one by uniqueness. The only
separate facts are the genuine Rstar closure and join laws. -/
theorem zhu_gtg_source_deck {v:Fin 30→M.Domain}{Rstar packet:M.Domain}
    (read:ZhuGTGSourceInnerRead Z v Rstar packet)
    (join:∀a b,M.mem a Rstar→M.mem b Rstar→∃u,M.mem u Rstar∧RelLe (v 19) a u∧RelLe (v 19) b u)
    (closure:∀u U a,M.mem u Rstar→Seed (M:=M) (v 19) u U→La_d U a→Fn0_d (v 0) (v 0) a→M.mem a Rstar):
    let a:Fin 18→M.Domain:=fun i=>v ⟨i.val,by omega⟩
    ∃d:ZhuGTGGroundDeck M Z,
      d.w=v 0∧d.U=v 18∧d.z=v 19∧d.cert.lam=v 20∧d.cert.P=v 21∧d.cert.Q=v 22∧
      d.cert.C=v 9∧d.cert.F=v 10∧d.cert.T=v 11∧d.cert.NP=v 7∧d.cert.one=v 8∧
      d.cert.cr=v 12∧d.cert.cd=v 13∧d.tr.H=v 1∧d.tr.h=v 2∧d.tr.R=Rstar∧
      d.P=v 25∧d.L=v 26∧d.τ=v 27∧d.tr.packet=v 28∧
      d.b=v 3∧d.p=v 14∧d.x=v 15∧d.f=v 16∧d.g=v 17∧
      Rt_tuple_d a (v 24)∧ZhuStableInnerPins Z a d.stable∧
      ZhuDeckLeast zhuCertTraceFormula d.stable (v 23) (v 29)∧
      ZhuEarlierForce d.P d.L d.b d.p d.τ d.tr.packet∧
      EffLiteralQSource Z d.w d.tr.R d.z d.tr.H d.tr.h d.b (v 5) (v 4) (v 6) d.P d.L d.τ∧
      ZhuGTGTraceLaw Z d.w d.tr.H d.tr.h d.tr.R d.b (v 4) (v 5) (v 6) d.P d.L d.τ d.p:=by
  intro a
  obtain ⟨ap,pack,cert,tr,trace,least,earlier,frame,tests,reals⟩:=read
  obtain ⟨d,dw,dU,dz,dL,dP,dQ,dC,dF,dT,dNP,dOne,dcr,dcd,dH,dh,dR,dq,dv,dt,pins⟩:=
    zhu_gtg_ground_deck_read Z (a:=a) cert tr
  have db:d.b=v 3:=pins.b
  have dp:d.p=v 14:=pins.p
  have dx:d.x=v 15:=pins.x
  have df:d.f=v 16:=pins.f
  have dg:d.g=v 17:=pins.g
  have raw:Rt_tuple_d (zhuStableTraceSlots a Rstar) d.tr.packet:=by
    have t:Rt_tuple_d (zhuStableTraceSlots a d.tr.R) d.tr.packet:=pins.trace
    rw [dR] at t
    exact t
  have t' : Rt_tuple_d (zhuStableTraceSlots a Rstar) (v 28):=trace
  have dpack:d.tr.packet=v 28:=rt_tuple_unique_l Z.1 raw t'
  have le:ZhuDeckLeast zhuCertTraceFormula d.stable (v 23) (v 29):=by
    change ZhuStableLeast zhuCertTraceFormula d.P d.L d.b d.p d.τ d.tr.packet d.tr.R d.x d.f d.g (v 23) (v 29)
    rw [dq,dv,db,dp,dt,dpack,dR,dx,df,dg]
    exact least
  have er:ZhuEarlierForce d.P d.L d.b d.p d.τ d.tr.packet:=by
    rw [dq,dv,db,dp,dt,dpack]
    exact earlier
  have hw0:M.IsOmega (a 0):=dw ▸ d.cert.hw
  have hw:M.IsOmega (v 0):=hw0
  have typed:∀r,M.mem r Rstar→M.IsSetFunctionFromTo J r (v 0) (v 0):=
    fun r rr=>fn0_function_l K (reals.1 r rr)
  have dw' : d.w=v 0:=dw
  have dH' : d.tr.H=v 1:=dH
  have dh' : d.tr.h=v 2:=dh
  have src0:=eff_Q_literal_source_of_frame Z hw typed reals.2 frame join closure tests tr
  have src:EffLiteralQSource Z d.w d.tr.R d.z d.tr.H d.tr.h d.b (v 5) (v 4) (v 6) d.P d.L d.τ:=by
    simpa only [dw',dR,dz,dH',dh',db,dq,dv,dt] using src0
  have tr0:ZhuGTGTraceLaw Z d.w d.tr.H d.tr.h d.tr.R d.b (v 4) (v 5) (v 6) d.P d.L d.τ d.p:=by
    simpa only [dw',dH',dh',dR,db,dq,dv,dt,dp] using tr
  exact ⟨d,dw,dU,dz,dL,dP,dQ,dC,dF,dT,dNP,dOne,dcr,dcd,dH,dh,dR,dq,dv,dt,dpack,db,dp,dx,df,dg,
    ap,pins,le,er,src,tr0⟩

#print axioms zhu_gtg_source_deck
end UltimateL.RouteCol
