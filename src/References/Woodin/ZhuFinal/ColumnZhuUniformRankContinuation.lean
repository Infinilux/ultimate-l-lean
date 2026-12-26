import ColumnZhuUniformRankValues
import ColumnZhuGTGFullSourceBit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 10000000
set_option maxRecDepth 7500

/-- Fixed-m continuation adequacy in ANY genuine small-prefix ground
with the same literal checked source TOP packet. Actual variable
source fields are recovered inside the very same true V_m rank.
The output sign is the actual full continuation INNER formula, which
can be carried by the literal same-Rstar tail factor isomorphism. -/
theorem zhu_gtg_uniform_rank_continuation {w η U P L r o m D:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo I η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (CN:(extension_l M Z P L P G).Models ZFC)
    (e:FullMap M (extension_l M Z P L P G))
    (eg:∀a,Gval_d M P L P G a (e.map a))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    (count:∃f:Nat→(extension_l M Z P L P G).Domain,Function.Surjective f)
    (reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)(wm:M.mem w m)
    (rank:V_d I m D)(ηD:M.mem η D)(UD:M.mem U D)(PD:M.mem P D)(LD:M.mem L D)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (ad:∀i,M.mem (a i) D)(sd:∀i,M.mem (s i) D)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))
    (sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (outer:KPair_d M (s 8) η (s 0))
    (cl:ZhuGTGCertLaw Z (s 1) (a 0) (s 2) (s 3) (s 4) (s 5)
      (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13))
    {S k l n U0 B0 α β:M.Domain}
    (rows:VpPairPacket Z (s 1) S k ∧ VpPairPacket Z k (s 3) l ∧
      VpPairPacket Z l U0 n ∧ VpPairPacket Z n B0 (a 8))
    (rowD:M.mem S D∧M.mem k D∧M.mem l D∧M.mem n D∧M.mem U0 D∧M.mem B0 D)
    (ze:∀x,¬M.mem x (s 2))
    (pins:EffQLowPins (s 2) (a 1) (a 2) α β)(aD:M.mem α D)(bD:M.mem β D)
    (top:ZhuGTGSourceTop Z w η (s 7)):
    ∃dn:Nonempty {x // M.mem x D},∃DZ:(rt_model_l D dn).Models ZF,
      ∃out:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ,
      (∀i,(out.a i).val=a i)∧(∀i,(out.s i).val=s i)∧
      ∀u:(rt_model_l D dn).Domain,ZhuStableContinuationQuery DZ ⟨w,out.wo⟩ (out.s 8) u↔
        Formula.satisfies (⟨fun i=>[R,e.map (s 0),e.map u.val].get i,fun _=>R⟩:
          Env (extension_l M Z P L P G) 3) zhuStableInnerFormula:=by
  let E:=extension_l M Z P L P G
  let ZE:=preserves_zf_l (prod.order_l Z) Z gen
  have inner:Formula.satisfies (⟨fun i=>[R,e.map (s 7)].get i,fun _=>R⟩:Env E 2) zhuGTGSourceInner:=
    (zhu_gtg_source_top_truth Z hw empty heights prod rp gen e eg rv).mp top
  obtain ⟨v,read⟩:=(zhuGTGSourceInner_read ZE _).mp inner
  have sp0:=zhu_trace_tuple_image e sp
  have eqS:(fun i:Fin 7=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i)=
      (fun i=>e.map (s ⟨i.val,by omega⟩)):=rt_tuple_inj_l read.2.1 sp0
  have dEq:v 24=e.map (s 0):=congrFun eqS 0
  have eqA:(fun i:Fin 18=>v ⟨i.val,by omega⟩)=(fun i=>e.map (a i)):=
    rt_tuple_inj_l (dEq ▸ read.1) (zhu_trace_tuple_image e dp)
  have wv:v 0=e.map w:=(congrFun eqA 0).trans (congrArg e.map we)
  have row1:VpPairPacket ZE (v 18) (e.map S) (e.map k)∧VpPairPacket ZE (e.map k) (v 20) (e.map l)∧
      VpPairPacket ZE (e.map l) (e.map U0) (e.map n)∧VpPairPacket ZE (e.map n) (e.map B0) (v 8):=by
    have v18:v 18=e.map (s 1):=congrFun eqS 1
    have v20:v 20=e.map (s 3):=congrFun eqS 3
    have v8:v 8=e.map (a 8):=congrFun eqA 8
    rw [v18,v20,v8]
    exact ⟨vp_pair_packet_image ZE Z e rows.1,vp_pair_packet_image ZE Z e rows.2.1,
      vp_pair_packet_image ZE Z e rows.2.2.1,vp_pair_packet_image ZE Z e rows.2.2.2⟩
  have pins1:EffQLowPins (v 19) (v 1) (v 2) (e.map α) (e.map β):=by
    have vz:v 19=e.map (s 2):=congrFun eqS 2
    have vh:v 1=e.map (a 1):=congrFun eqA 1
    have vf:v 2=e.map (a 2):=congrFun eqA 2
    rw [vz,vh,vf];exact eff_Q_low_pins_image Z ZE e pins
  obtain ⟨V,vr,checks,vD⟩:=zhu_gtg_uniform_rank_values CM hw heights prod rp gen e eg rv reg str wm rank ηD UD PD LD
    (sd 7) v read
  let tr:=read.2.2.2.1
  have ord:Cond_order_d E (v 25) (v 26) (v 25):=tr.2.2.2.2.2.2.1
  have pp:E.mem (v 14) (v 25):=tr.2.2.2.2.2.2.2.2.1
  obtain ⟨enum,onto⟩:=count
  obtain ⟨G2,gen2,pg2⟩:=internal_generic_l ord enum onto pp (fun eq=>KP.mem_irrefl_d (ZF.modelsKP ZE) (v 25) (eq ▸ pp))
  obtain ⟨dn,DZ,out,oa,os,rankSign⟩:=zhu_gtg_original_window_actual CM hw empty heights prod rp gen CN e eg rv reg str wm rank ηD UD PD LD
    a s ad sd we dp sp outer cl rows rowD ze vr v vD read wv row1
    ⟨checks S rowD.1,checks k rowD.2.1,checks l rowD.2.2.1,checks n rowD.2.2.2.1,
      checks U0 rowD.2.2.2.2.1,checks B0 rowD.2.2.2.2.2⟩ pins1 (checks α aD) (checks β bD) gen2 pg2
  have fullSign:=zhu_gtg_full_source_bit Z hw empty heights prod rp gen e eg rv outer
    (fun i:Fin 7=>s ⟨i.val,by omega⟩) sp rfl v read gen2 pg2
  refine ⟨dn,DZ,out,oa,os,fun u=>?_⟩
  exact (rankSign u).trans ((fullSign u.val).symm.trans
    (zhu_stable_continuation_truth Z hw empty heights prod rp gen e eg rv outer))

#print axioms zhu_gtg_uniform_rank_continuation
end UltimateL.RouteCol
