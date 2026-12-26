import ColumnZhuOriginalWindowActual
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000

/-- Fix the actual source first, THEN select the genuine original
inaccessible high window containing all finite source fields. This
uses only actual cofinal inaccessibles and ordinary ordinal coverage
of the SAME real-collapse extension. -/
theorem zhu_gtg_original_window_chosen {w η U P L r o δ Baire:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)(od:M.IsOrdinal δ)
    (heights:M.IsSetFunctionFromTo I η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (CN:(extension_l M Z P L P G).Models ZFC)
    (e:FullMap M (extension_l M Z P L P G))
    (eg:∀a,Gval_d M P L P G a (e.map a))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    (larg:∀a,M.IsOrdinal a→∃m,M.mem a m∧M.IsRegularCardinal I m∧M.IsStrongLimitCardinal I m)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))
    (sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (outer:KPair_d M (s 8) η (s 0))
    (cl:ZhuGTGCertLaw Z (s 1) (a 0) (s 2) (s 3) (s 4) (s 5)
      (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13))
    (ze:∀x,¬M.mem x (s 2))
    (v:Fin 30→(extension_l M Z P L P G).Domain)
    (read:ZhuGTGSourceInnerRead (ZFC.models_zf_l CN) v R (e.map (s 7)))
    (wv:v 0=e.map w)
    {G2:(extension_l M Z P L P G).Domain→Prop}
    (gen2:Generic_d (extension_l M Z P L P G) (v 25) (v 26) (v 25) G2)(pg2:G2 (v 14)):
    ∃m D,M.mem w m∧M.mem δ m∧M.IsRegularCardinal I m∧M.IsStrongLimitCardinal I m∧
      V_d I m D∧M.mem Baire D∧
      ∃dn:Nonempty {x // M.mem x D},∃DZ:(rt_model_l D dn).Models ZF,
      ∃out:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ,
      (∀i,(out.a i).val=a i)∧(∀i,(out.s i).val=s i)∧
      ∀u:(rt_model_l D dn).Domain,ZhuStableContinuationQuery DZ ⟨w,out.wo⟩ (out.s 8) u↔
        (extension_l M Z P L P G).mem (e.map u.val) (v 29):=by
  let E:=extension_l M Z P L P G
  let ZE:=ZFC.models_zf_l CN
  obtain ⟨U0,B0,rows,_,_,_,_,_,_,_,_,_,_,_,_⟩:=cl.1
  obtain ⟨S,k,l,n,r0,r1,r2,r3⟩:=rows
  have gr:VpPairPacket Z (s 1) S k∧VpPairPacket Z k (s 3) l∧VpPairPacket Z l U0 n∧
      VpPairPacket Z n B0 (a 8):=⟨r0,r1,r2,r3⟩
  have uc:=read.2.2.1
  obtain ⟨U1,B1,rows1,_,_,_,_,_,_,_,_,_,_,_,_⟩:=uc.1
  obtain ⟨S1,k1,l1,n1,t0,t1,t2,t3⟩:=rows1
  have er:VpPairPacket ZE (v 18) S1 k1∧VpPairPacket ZE k1 (v 20) l1∧
      VpPairPacket ZE l1 U1 n1∧VpPairPacket ZE n1 B1 (v 8):=⟨t0,t1,t2,t3⟩
  have frame:=read.2.2.2.2.2.2.2.1
  obtain ⟨α,β,pins⟩:=eff_Q_low_pins_exists frame.2.2.2.2.2.2.2
  let c:Fin 11→M.Domain:=fun i=>[η,U,P,L,S,k,l,n,U0,B0,Baire].get i
  let d:Fin 38→M.Domain:=fun i=>if h:i.val<18 then a ⟨i.val,h⟩ else
    if h':i.val<27 then s ⟨i.val-18,by omega⟩ else c ⟨i.val-27,by omega⟩
  let q:Fin 8→E.Domain:=fun i=>[S1,k1,l1,n1,U1,B1,α,β].get i
  let f:Fin 38→E.Domain:=fun i=>if h:i.val<30 then v ⟨i.val,h⟩ else q ⟨i.val-30,by omega⟩
  have all:∀x,E.IsOrdinal x→∃y,e.map y=x:=by
    intro x ox
    obtain ⟨p,pg⟩:=gen.inhabited
    obtain ⟨k,kc,_,_,ord⟩:=check_map_ordinals_l (prod.order_l Z) Z gen pg
    obtain ⟨y,_,eq⟩:=(ord x).mp ox
    have ke:k y=e.map y:=(gval_check_map_l (prod.order_l Z) Z gen pg k kc y (e.map y)).mp (eg y)
    exact ⟨y,ke.symm.trans eq⟩
  obtain ⟨m,D,V,wm,δm,_,reg,str,rank,vr,gm,em⟩:=
    zhu_gtg_choose_window CM CN e all larg hw od (hw.isOrdinal K) d f
  have ad i:M.mem (a i) D:=by
    have h:=gm ⟨i.val,by omega⟩
    change M.mem (if p:i.val<18 then a ⟨i.val,p⟩ else _) D at h
    rw [dite_eq_left i.isLt] at h
    exact h
  have sd i:M.mem (s i) D:=by
    have h:=gm ⟨i.val+18,by omega⟩
    change M.mem (if p:i.val+18<18 then _ else if p':i.val+18<27 then s ⟨i.val+18-18,by omega⟩ else _) D at h
    rw [dite_eq_right (by omega),dite_eq_left (by omega)] at h
    have eq:(⟨i.val+18-18,by omega⟩:Fin 9)=i:=Fin.ext (by change i.val+18-18=i.val; omega)
    exact eq ▸ h
  have cd i:M.mem (c i) D:=by
    have h:=gm ⟨i.val+27,by omega⟩
    change M.mem (if p:i.val+27<18 then _ else if p':i.val+27<27 then _ else c ⟨i.val+27-27,by omega⟩) D at h
    rw [dite_eq_right (by omega),dite_eq_right (by omega)] at h
    have eq:(⟨i.val+27-27,by omega⟩:Fin 11)=i:=Fin.ext (by change i.val+27-27=i.val; omega)
    exact eq ▸ h
  have vd i:E.mem (v i) V:=by
    have h:=em ⟨i.val,by omega⟩
    change E.mem (if p:i.val<30 then v ⟨i.val,p⟩ else _) V at h
    rw [dite_eq_left i.isLt] at h
    exact h
  have qd i:E.mem (q i) V:=by
    have h:=em ⟨i.val+30,by omega⟩
    change E.mem (if p:i.val+30<30 then _ else q ⟨i.val+30-30,by omega⟩) V at h
    rw [dite_eq_right (by omega)] at h
    have eq:(⟨i.val+30-30,by omega⟩:Fin 8)=i:=Fin.ext (by change i.val+30-30=i.val; omega)
    exact eq ▸ h
  obtain ⟨dn,DZ,out,oa,os,sign⟩:=zhu_gtg_original_window_actual CM hw empty heights prod rp gen CN e eg rv reg str wm rank
    (cd 0) (cd 1) (cd 2) (cd 3) a s ad sd we dp sp outer cl gr
    ⟨cd 4,cd 5,cd 6,cd 7,cd 8,cd 9⟩ ze vr v vd read wv er
    ⟨qd 0,qd 1,qd 2,qd 3,qd 4,qd 5⟩ pins (qd 6) (qd 7) gen2 pg2
  exact ⟨m,D,wm,δm,reg,str,rank,cd 10,dn,DZ,out,oa,os,sign⟩
#print axioms zhu_gtg_original_window_chosen
end UltimateL.RouteCol
