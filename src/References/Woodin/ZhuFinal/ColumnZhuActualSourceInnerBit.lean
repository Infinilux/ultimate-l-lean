import ColumnZhuGTGFullSourceBit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000

/-- The actual original full upper model, not merely its checked
ground reals, reads the exact stable candidate X from the fixed
inner source packet. One actual analytic generic through p0
certifies the stable minimum. -/
theorem zhu_actual_source_inner_bit
    (count:∃f:Nat→M.Domain,Function.Surjective f)
    {v:Fin 30→M.Domain}{R source:M.Domain}
    (read:ZhuGTGSourceInnerRead Z v R source):
    ∀u,Formula.satisfies (⟨fun i=>[R,v 24,u].get i,fun _=>R⟩:Env M 3) zhuStableInnerFormula↔M.mem u (v 29):=by
  obtain ⟨dp,sp,cl,tr,pk,least,_,_,_,_⟩:=read
  let b:Fin 18→M.Domain:=fun i=>v ⟨i.val,by omega⟩
  obtain ⟨d,dw,dU,dz,dL,dP,dQ,dC,dF,dT,dN,done,dcr,dcd,dH,dh,dR,dq,dv,dt,pins⟩:=
    zhu_gtg_ground_deck_read Z (a:=b) cl tr
  have db:d.b=v 3:=pins.b
  have pp:d.p=v 14:=pins.p
  have dx:d.x=v 15:=pins.x
  have df:d.f=v 16:=pins.f
  have dg:d.g=v 17:=pins.g
  have pack:Rt_tuple_d (zhuStableTraceSlots b R) d.tr.packet:=dR ▸ pins.trace
  have ep:d.tr.packet=v 28:=rt_tuple_unique_l Z.1 pack pk
  have le:ZhuDeckLeast zhuCertTraceFormula d.stable (v 23) (v 29):=by
    change ZhuStableLeast zhuCertTraceFormula d.P d.L d.b d.p d.τ d.tr.packet d.tr.R d.x d.f d.g (v 23) (v 29)
    rw [dq,dv,db,pp,dt,ep,dR,dx,df,dg];exact least
  obtain ⟨enum,onto⟩:=count
  obtain ⟨G2,g2,pg⟩:=internal_generic_l d.ord enum onto d.pp
    (fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) d.P (eq ▸ d.pp))
  obtain ⟨j,jg,_⟩:=zhu_actual_checked_map Z d.ord g2
  obtain ⟨y,yv⟩:=name_value_l (R:=d.L) (z:=d.P) (U:=G2) d.nt
  have bg:=g2.upward d.p d.b pg d.bp (d.top d.p d.pp)
  let V:=preserves_zf_l d.ord Z g2
  have hit:=zhu_stable_force_truth Z _ zhuCertTraceFormula_closed d.ord g2 bg pg j jg yv le.1.2.2
  have pk0:=zhu_trace_tuple_image j d.tr.pack
  obtain ⟨_,_,⟨_,⟨_,_,_,yp,_,_,_,_⟩,_⟩,_,_⟩:=
    (zhu_cert_trace_body_pinned V pk0).mp ((Formula.closed_env_l _ zhuCertTraceFormula_closed (by rfl)).mp hit)
  let s:=d.genericDeck Z g2 j jg y yv yp.1
  have bad:=zhu_bad_rank_pack_image Z V j d.cert.hw d.cert.badEq
  intro u
  rw [←dR]
  exact zhu_stable_inner_actual_bit Z d.stable s pg bad dp pins le u d.tr.R

#print axioms zhu_actual_source_inner_bit
end UltimateL.RouteCol
