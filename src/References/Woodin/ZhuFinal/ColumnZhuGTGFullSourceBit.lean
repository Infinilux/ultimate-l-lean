import ColumnZhuOriginalWindowActual
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 8500000
set_option maxRecDepth 7000

/-- The full original source continuation has the same literal old
sign as the inaccessible window: the actual upper least itself
forces the typed analytic name and determines the whole trace X. -/
theorem zhu_gtg_full_source_bit {w η U P L r o packet deck source:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo I η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (ground:∀a,Gval_d M P L P G a (e.map a))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    (pair:KPair_d M packet η deck)
    (a:Fin 7→M.Domain)(ap:Rt_tuple_d a source)(a0:a 0=deck)
    (v:Fin 30→(extension_l M Z P L P G).Domain)
    (read:ZhuGTGSourceInnerRead (preserves_zf_l (prod.order_l Z) Z gen) v R (e.map source))
    {G2:(extension_l M Z P L P G).Domain→Prop}
    (gen2:Generic_d (extension_l M Z P L P G) (v 25) (v 26) (v 25) G2)(pg2:G2 (v 14)):
    ∀u,ZhuStableContinuationQuery Z w packet u↔(extension_l M Z P L P G).mem (e.map u) (v 29):=by
  let E:=extension_l M Z P L P G
  let ZE:=preserves_zf_l (prod.order_l Z) Z gen
  obtain ⟨dp,sp,cl,tr,pk,least,_,_,_,_⟩:=read
  let b:Fin 18→E.Domain:=fun i=>v ⟨i.val,by omega⟩
  obtain ⟨d,dw,dU,dz,dL,dP,dQ,dC,dF,dT,dN,done,dcr,dcd,dH,dh,dR,dq,dv,dt,pins⟩:=
    zhu_gtg_ground_deck_read ZE (a:=b) cl tr
  have db:d.b=v 3:=pins.b
  have pp:d.p=v 14:=pins.p
  have dx:d.x=v 15:=pins.x
  have df:d.f=v 16:=pins.f
  have dg:d.g=v 17:=pins.g
  have pack:Rt_tuple_d (zhuStableTraceSlots b R) d.tr.packet:=dR ▸ pins.trace
  have ep:d.tr.packet=v 28:=rt_tuple_unique_l ZE.1 pack pk
  have le:ZhuDeckLeast zhuCertTraceFormula d.stable (v 23) (v 29):=by
    change ZhuStableLeast zhuCertTraceFormula d.P d.L d.b d.p d.τ d.tr.packet d.tr.R d.x d.f d.g (v 23) (v 29)
    rw [dq,dv,db,pp,dt,ep,dR,dx,df,dg];exact least
  have g2:Generic_d E d.P d.L d.P G2:=by rw [dq,dv];exact gen2
  have pg:G2 d.p:=pp.symm ▸ pg2
  obtain ⟨j,jg,_⟩:=zhu_actual_checked_map ZE d.ord g2
  obtain ⟨y,yv⟩:=name_value_l (R:=d.L) (z:=d.P) (U:=G2) d.nt
  have bg:=g2.upward d.p d.b pg d.bp (d.top d.p d.pp)
  let V:=preserves_zf_l d.ord ZE g2
  have hit:=zhu_stable_force_truth ZE _ zhuCertTraceFormula_closed d.ord g2 bg pg j jg yv le.1.2.2
  have pk0:=zhu_trace_tuple_image j d.tr.pack
  obtain ⟨_,_,⟨_,⟨_,_,_,yp,_,_,_,_⟩,_⟩,_,_⟩:=
    (zhu_cert_trace_body_pinned V pk0).mp ((Formula.closed_env_l _ zhuCertTraceFormula_closed (by rfl)).mp hit)
  let s:=d.genericDeck ZE g2 j jg y yv yp.1
  have bad:=zhu_bad_rank_pack_image ZE V j d.cert.hw d.cert.badEq
  have eq:(fun i:Fin 7=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i)=(fun i=>e.map (a i)):=
    rt_tuple_inj_l sp (zhu_trace_tuple_image e ap)
  have de:v 24=e.map deck:=(congrFun eq 0).trans (congrArg e.map a0)
  intro u
  refine (zhu_stable_continuation_truth Z hw empty heights prod rp gen e ground rv pair).trans ?_
  rw [←dR,←de]
  exact zhu_stable_inner_actual_bit ZE d.stable s pg bad dp pins le (e.map u) d.tr.R

#print axioms zhu_gtg_full_source_bit
end UltimateL.RouteCol
