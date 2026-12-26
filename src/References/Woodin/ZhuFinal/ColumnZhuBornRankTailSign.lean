import ColumnZhuPrefixRankPreservation
import ColumnZhuUniformRankContinuation
import ColumnZhuRankReadConsequence
import ColumnZhuGroundCertRankDown

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 7500

/-- The rank sign on an actual born real implies the same fixed
inner sign in its actual tail continuation.  All variable witness
slots are read in the real tail extension by the fixed uniform
rank theorem.  The fixed certificate is descended from the actual
tail source, not assumed invariant under an arbitrary forcing. -/
theorem zhu_born_rank_tail_sign
    {w μ η U P L r o x:M.Domain} {sign:Bool}
    (hw:M.IsOmega w) (empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo I η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (eg:∀a,Gval_d M P L P G a (e.map a))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    (count:∃f:Nat→(extension_l M Z P L P G).Domain,Function.Surjective f)
    (reg:M.IsRegularCardinal I μ)(str:M.IsStrongLimitCardinal I μ)(wm:M.mem w μ)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (read:ZhuRankQueryRead Z μ w (s 8) x sign)
    (ηD:M.mem η read.V)(UD:M.mem U read.V)(PD:M.mem P read.V)(LD:M.mem L read.V)
    (ad:∀i,M.mem (a i) read.V)(sd:∀i,M.mem (s i) read.V)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))
    (sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (outer:KPair_d M (s 8) η (s 0))
    {S k l n U0 B0 α β:M.Domain}
    (rows:VpPairPacket Z (s 1) S k∧VpPairPacket Z k (s 3) l∧
      VpPairPacket Z l U0 n∧VpPairPacket Z n B0 (a 8))
    (rowD:M.mem S read.V∧M.mem k read.V∧M.mem l read.V∧M.mem n read.V∧M.mem U0 read.V∧M.mem B0 read.V)
    (ze:∀x,¬M.mem x (s 2))
    (pins:EffQLowPins (s 2) (a 1) (a 2) α β)(aD:M.mem α read.V)(bD:M.mem β read.V)
    (source:Formula.satisfies (⟨fun i=>[R,e.map (s 7)].get i,fun _=>R⟩:
      Env (extension_l M Z P L P G) 2) zhuGTGSourceInner):
    if sign then Formula.satisfies (⟨fun i=>[R,e.map (s 0),e.map x].get i,fun _=>R⟩:
      Env (extension_l M Z P L P G) 3) zhuStableInnerFormula
    else ¬Formula.satisfies (⟨fun i=>[R,e.map (s 0),e.map x].get i,fun _=>R⟩:
      Env (extension_l M Z P L P G) 3) zhuStableInnerFormula:=by
  let E:=extension_l M Z P L P G
  let EZ:=preserves_zf_l (prod.order_l Z) Z gen
  obtain ⟨v,src⟩:=(zhuGTGSourceInner_read EZ _).mp source
  have eqS:(fun i:Fin 7=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i)=
      (fun i=>e.map (s ⟨i.val,by omega⟩)):=rt_tuple_inj_l src.2.1 (zhu_trace_tuple_image e sp)
  have dEq:v 24=e.map (s 0):=congrFun eqS 0
  have eqA:(fun i:Fin 18=>v ⟨i.val,by omega⟩)=(fun i=>e.map (a i)):=
    rt_tuple_inj_l (dEq ▸ src.1) (zhu_trace_tuple_image e dp)
  have rw18:v 18=e.map (s 1):=congrFun eqS 1
  have rw19:v 19=e.map (s 2):=congrFun eqS 2
  have rw20:v 20=e.map (s 3):=congrFun eqS 3
  have rw21:v 21=e.map (s 4):=congrFun eqS 4
  have rw22:v 22=e.map (s 5):=congrFun eqS 5
  have cert:=src.2.2.1
  rw [rw18,rw19,rw20,rw21,rw22] at cert
  have eqCert:ZhuGTGCertLaw EZ (e.map (s 1)) (e.map (a 0)) (e.map (s 2)) (e.map (s 3)) (e.map (s 4)) (e.map (s 5))
      (e.map (a 9)) (e.map (a 10)) (e.map (a 11)) (e.map (a 7)) (e.map (a 8)) (e.map (a 12)) (e.map (a 13)):=by
    simpa only [show v 0=e.map (a 0) from congrFun eqA 0,
      show v 9=e.map (a 9) from congrFun eqA 9,show v 10=e.map (a 10) from congrFun eqA 10,
      show v 11=e.map (a 11) from congrFun eqA 11,show v 7=e.map (a 7) from congrFun eqA 7,
      show v 8=e.map (a 8) from congrFun eqA 8,show v 12=e.map (a 12) from congrFun eqA 12,
      show v 13=e.map (a 13) from congrFun eqA 13] using cert
  have cl:=zhu_gtg_cert_law_fixed_down Z EZ e
    ⟨vp_pair_packet_image EZ Z e rows.1,vp_pair_packet_image EZ Z e rows.2.1,
      vp_pair_packet_image EZ Z e rows.2.2.1,vp_pair_packet_image EZ Z e rows.2.2.2⟩ ze eqCert
  have top:ZhuGTGSourceTop Z w η (s 7):=
    (zhu_gtg_source_top_truth Z hw empty heights prod rp gen e eg rv).mpr source
  obtain ⟨dn,DZ,out,oa,os,sgn⟩:=
    zhu_gtg_uniform_rank_continuation CM hw empty heights prod rp gen
      (preserves_zfc_l (prod.order_l Z) CM gen) e eg rv count reg str wm read.rank ηD UD PD LD
      a s ad sd we dp sp outer cl rows rowD ze pins aD bD top
  exact zhu_rank_read_consequence Z read dn DZ ⟨w,out.wo⟩ (out.s 8) rfl (os 8)
    (fun v=>Formula.satisfies (⟨fun i=>[R,e.map (s 0),e.map v].get i,fun _=>R⟩:Env E 3) zhuStableInnerFormula) sgn

#print axioms zhu_born_rank_tail_sign
end UltimateL.RouteCol
