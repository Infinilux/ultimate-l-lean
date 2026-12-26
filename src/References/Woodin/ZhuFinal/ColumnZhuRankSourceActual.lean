import ColumnZhuRankSourceCapture
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N:Structure.{0}}(Z:M.Models ZF)(CN:N.Models ZFC)
local_alias "W" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8500000
set_option maxRecDepth 7000

/-- Obtain the actual native lower-rank TOP source and all checked
literal continuation signs directly from a single fixed upper source
read. All reconstructed fields are captured via the genuine V_m range;
the NAME and p0 are the exact upper ones. -/
theorem zhu_gtg_rank_source_actual {w η U P L r o packet deck source:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo J η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (ground:∀a,Gval_d M P L P G a (e.map a))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    (pair:KPair_d M packet η deck)
    (j:FullMap (extension_l M Z P L P G) N)
    {m D:N.Domain}(reg:N.IsRegularCardinal I m)(str:N.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(range:∀a,N.mem a D↔∃b,j.map b=a)
    (a:Fin 7→M.Domain)(ap:Rt_tuple_d a source)(a0:a 0=deck)
    (v:Fin 30→N.Domain)(vD:∀i,N.mem (v i) D)
    (read:ZhuGTGSourceInnerRead W v (j.map R) (j.map (e.map source)))
    (above:N.mem (v 0) m)
    {S k l n U0 B0 α β:N.Domain}
    (rows:VpPairPacket W (v 18) S k∧VpPairPacket W k (v 20) l∧
      VpPairPacket W l U0 n∧VpPairPacket W n B0 (v 8))
    (rowD:N.mem S D∧N.mem k D∧N.mem l D∧N.mem n D∧N.mem U0 D∧N.mem B0 D)
    (pins:EffQLowPins (v 19) (v 1) (v 2) α β)(aD:N.mem α D)(bD:N.mem β D)
    {G2:N.Domain→Prop}(gen2:Generic_d N (v 25) (v 26) (v 25) G2)(pg2:G2 (v 14)):
    ZhuGTGSourceTop Z w η source∧∀u,ZhuStableContinuationQuery Z w packet u↔N.mem (j.map (e.map u)) (v 29):=by
  let ZE:=preserves_zf_l (prod.order_l Z) Z gen
  obtain ⟨u,ue,⟨s⟩⟩:=zhu_gtg_rank_source_capture ZE W j range v vD read rows rowD pins aD bD
  have srcpk:Rt_tuple_d (fun i=>e.map (a i)) (e.map source):=zhu_trace_tuple_image e ap
  have eq:(fun i:Fin 7=>[u 24,s.d.U,s.d.z,s.d.cert.lam,s.d.cert.P,s.d.cert.Q,u 23].get i)=
      (fun i=>e.map (a i)):=rt_tuple_inj_l s.sp srcpk
  have de:u 24=e.map deck:=(congrFun eq 0).trans (congrArg e.map a0)
  have above0:N.mem (j.map s.d.w) m:=by rw [s.wEq,ue];exact above
  obtain ⟨pEq,lEq,τEq,ppEq,bEq,tEq⟩:=s.posetEq
  have pe:j.map s.d.P=v 25:=(congrArg j.map pEq).trans (ue 25)
  have le:j.map s.d.L=v 26:=(congrArg j.map lEq).trans (ue 26)
  have ppe:j.map s.d.p=v 14:=(congrArg j.map ppEq).trans (ue 14)
  have gg:Generic_d N (j.map s.d.P) (j.map s.d.L) (j.map s.d.P) G2:=by rw [pe,le];exact gen2
  have pg:G2 (j.map s.d.p):=ppe.symm ▸ pg2
  have sp:Rt_tuple_d (fun i:Fin 7=>[e.map deck,s.d.U,s.d.z,s.d.cert.lam,s.d.cert.P,s.d.cert.Q,u 23].get i)
      (e.map source):=de ▸ s.sp
  have dp:Rt_tuple_d (zhuGTGDeckFields ZE s.d (u 4) (u 5) (u 6)) (e.map deck):=de ▸ s.dp
  obtain ⟨top,bit⟩:=zhu_gtg_rank_continuation Z CN hw empty heights prod rp gen e ground rv pair j reg str rank range
    s.d above0 s.rEq s.cl s.tl s.frame s.tests s.typed dp sp s.least s.earlier gg pg
  exact ⟨top,fun x=>(bit x).trans (ue 29 ▸ Iff.rfl)⟩

#print axioms zhu_gtg_rank_source_actual
end UltimateL.RouteCol
