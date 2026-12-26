import ColumnZhuNativeFiniteBirth
import ColumnZhuInitialGroundPins
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {W Y:Structure.{0}}(CW:W.Models ZFC)(ZY:Y.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

/-- Actual initial packet birth in ONE nonempty native product prefix.
The fixed high seed and certificate already occur in W; only the
real code of p0, the three original real parameters, and an optional
positive anchor use the bounded symmetric-real birth. The eventual
new cofinal Woodin sequence can be paired with the SAME deck. -/
theorem zhu_gtg_native_source_birth {w η U P L r code o n1:W.Domain}
    (hw:W.IsOmega w)(heights:W.IsSetFunctionFromTo I η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    (empty:∀x,¬W.mem x o)(n1w:W.mem n1 w)(n1s:W.SuccessorOf n1 o)
    {G:W.Domain→Prop}(gen:Generic_d W P L P G)
    (e:FullMap W (extension_l W Z P L P G))
    (eg:∀a,Gval_d W P L P G a (e.map a))
    {R0:(extension_l W Z P L P G).Domain}(rv:Qval_d W P L P G r R0)
    (t:FullMap (extension_l W Z P L P G) Y)(onto:Function.Surjective t.map)
    (u:FullMap W Y)(comm:∀a,t.map (e.map a)=u.map a)
    (all:∀a,Y.IsOrdinal a→∃b,W.IsOrdinal b∧u.map b=a)
    {R source:Y.Domain}(re:t.map R0=R)
    (p:ZhuInitialGroundPins Z w code)
    (v:Fin 30→Y.Domain)(read:ZhuGTGSourceInnerRead ZY v R source)
    (first:∀j:Fin 14,u.map (p.fields Z j)=v ⟨j.val,by omega⟩)
    (uc:u.map code=v 18)(uz:u.map p.z=v 19)(ul:u.map p.cert.lam=v 20)
    (up:u.map p.cert.P=v 21)(uq:u.map p.cert.Q=v 22)
    (xr:Y.mem (v 15) R)(fr:Y.mem (v 16) R)(gr:Y.mem (v 17) R)
    (ob:Y.IsOrdinal (v 23))
    {anchor:Y.Domain}(ar:Y.mem anchor R):
    ∃n C L0 b,W.mem n w∧n≠o∧
      ∃stage:Fp_stage_d Z w η n C L0 b,
      let W' := extension_l W Z C L0 C (fun p=>W.mem p C∧G p)
      ∃gen0:Generic_d W C L0 C (fun p=>W.mem p C∧G p),
      ∃j:FullMap W W',∃f:FullMap W' (extension_l W Z P L P G),
        (∀a,Gval_d W C L0 C (fun p=>W.mem p C∧G p) a (j.map a))∧
        (∀a,f.map (j.map a)=e.map a)∧
        (∀a,Y.IsOrdinal a→∃b,W'.IsOrdinal b∧t.map (f.map b)=a)∧
        ∃(a:Fin 18→W'.Domain)(deck source0 β0 root:W'.Domain),
          (∀i,t.map (f.map (a i))=v ⟨i.val,by omega⟩)∧
          Rt_tuple_d a deck∧t.map (f.map deck)=v 24∧
          t.map (f.map β0)=v 23∧W'.IsOrdinal β0∧
          Rt_tuple_d (fun i:Fin 7=>[deck,j.map code,j.map p.z,j.map p.cert.lam,j.map p.cert.P,j.map p.cert.Q,β0].get i) source0∧
          t.map (f.map source0)=source∧
          (∀i:Fin 14,a ⟨i.val,by omega⟩=j.map (p.fields Z i))∧
          t.map (f.map root)=anchor∧
          ZhuGTGCertLaw (preserves_zf_l (stage.stage.order_l Z) Z gen0) (j.map code) (a 0) (j.map p.z)
            (j.map p.cert.lam) (j.map p.cert.P) (j.map p.cert.Q)
            (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13)∧
          EffQLowPins (j.map p.z) (a 1) (a 2) (j.map p.α) (j.map p.β):=by
  let E:=extension_l W Z P L P G
  let ZE:=preserves_zf_l (prod.order_l Z) Z gen
  let trace:=read.2.2.2.1
  let law:=trace.2.2.2.2.2.1
  have pp:Y.mem (v 14) (v 25):=trace.2.2.2.2.2.2.2.2.1
  have hp:EffAnalyticOnly ZY (v 0) R (v 1) (v 3) (v 4) (v 14)∧EffOldTreeCode (v 0) R (v 3) (v 5) (v 6) (v 14):=
    (law.1 _).mp pp
  obtain ⟨c,cr,codeRead⟩:=hp.2
  let list:Fin 5→Y.Domain:=fun j=>[c,v 15,v 16,v 17,anchor].get j
  have listR:∀i,Y.mem (list i) R:=Fin.cases cr (Fin.cases xr (Fin.cases fr (Fin.cases gr (Fin.cases ar (fun i=>i.elim0)))))
  let vs:Fin 5→E.Domain:=fun j=>(onto (list j)).choose
  have ve i:t.map (vs i)=list i:=(onto (list i)).choose_spec
  obtain ⟨R1,rv1,readR⟩:=rp.value_l Z hw heights prod gen
  have R1e:R1=R0:=qval_unique_l rv1 rv
  have vb i:Rp_value_d Z w η P L G (vs i):=(readR _).mp
    (R1e.symm ▸ t.mem.mp (re.symm ▸ ve i ▸ listR i))
  obtain ⟨n,C,L0,b,nw,ne,stage,gen0,j,f,jg,fcomm,fa,fc⟩:=
    zhu_native_finite_birth CW hw heights prod empty n1w n1s gen e eg (z:=p.z) vs vb
  let W' := extension_l W Z C L0 C (fun p=>W.mem p C∧G p)
  let Z0:=preserves_zf_l (stage.stage.order_l Z) Z gen0
  let K0:=ZF.modelsKP Z0
  let k:=f.composed t
  have kc w':k.map (j.map w')=u.map w':=(congrArg t.map (fcomm w')).trans (comm w')
  have kAll a (oa:Y.IsOrdinal a):∃b:W'.Domain,W'.IsOrdinal b∧k.map b=a:=by
    obtain ⟨b,be⟩:=onto a
    have ob0:E.IsOrdinal b:=(KP.kp_ord_image_l (ZF.modelsKP ZE) (ZF.modelsKP ZY) t.map t.inj t.full).mpr (be.symm ▸ oa)
    obtain ⟨c,oc,ce⟩:=fa b ob0
    exact ⟨c,oc,(congrArg t.map ce).trans be⟩
  have vals q:∃b:W'.Domain,k.map b=list q:=by
    obtain ⟨x,ex⟩:=fc q
    exact ⟨x,(congrArg t.map ex).trans (ve q)⟩
  obtain ⟨c0,ce⟩:=vals 0
  let a:Fin 18→Y.Domain:=fun i=>v ⟨i.val,by omega⟩
  have pre (q:Fin 18)(ne:q≠14):∃b:W'.Domain,k.map b=a q:=by
    by_cases h:q.val<14
    · exact ⟨j.map (p.fields Z ⟨q.val,h⟩),(kc _).trans (first ⟨q.val,h⟩)⟩
    · have cases:q=15∨q=16∨q=17:=by omega
      rcases cases with rfl|rfl|rfl
      · exact vals 1
      · exact vals 2
      · exact vals 3
  have wEq:k.map (j.map w)=a 0:=(kc w).trans (first 0)
  have FEq:k.map (j.map p.F)=a 3:=(kc p.F).trans (first 3)
  have iEq:k.map (j.map p.idx)=a 5:=(kc p.idx).trans (first 5)
  have oEq:k.map (j.map p.o)=a 6:=(kc p.o).trans (first 6)
  obtain ⟨outer,outerPair⟩:=(kp_pair_l (ZF.modelsKP ZY)).total (u.map η) (v 24)
  have pair:KPair_d Y outer (k.map (j.map η)) (v 24):=(kc η).symm ▸ outerPair
  have ce0:k.map c0=c:=ce
  obtain ⟨a0,deck,tmp,ae,dp,_,de,_⟩:=zhu_stable_packet_capture Z0 ZY k wEq FEq iEq oEq hp.1.1.1
    (ce0.symm ▸ codeRead) pre read.1 pair
  obtain ⟨βW,βOrd,βe⟩:=all (v 23) ob
  let β0:=j.map βW
  have β0e:k.map β0=v 23:=(kc βW).trans βe
  have β0o:W'.IsOrdinal β0:=(KP.kp_ord_image_l K K0 j.map j.inj j.full).mp βOrd
  let aS:Fin 7→W'.Domain:=fun i=>[deck,j.map code,j.map p.z,j.map p.cert.lam,j.map p.cert.P,j.map p.cert.Q,β0].get i
  obtain ⟨source0,sp⟩:=rt_tuple_exists_l K0 aS
  have sq:(fun i=>k.map (aS i))=(fun i:Fin 7=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i):=
    funext (Fin.cases de (Fin.cases ((kc code).trans uc) (Fin.cases ((kc p.z).trans uz)
      (Fin.cases ((kc p.cert.lam).trans ul) (Fin.cases ((kc p.cert.P).trans up)
      (Fin.cases ((kc p.cert.Q).trans uq) (Fin.cases β0e (fun i=>i.elim0))))))))
  have sourceEq:k.map source0=source:=rt_tuple_unique_l ZY.1 (sq ▸ zhu_trace_tuple_image k sp) read.2.1
  have lowEq (i:Fin 14):a0 ⟨i.val,by omega⟩=j.map (p.fields Z i):=
    k.inj ((ae _).trans (((kc _).trans (first i)).symm))
  obtain ⟨root,rootEq⟩:=vals 4
  have rootE:k.map root=anchor:=rootEq
  have jall a (oa:W'.IsOrdinal a):∃b,W.IsOrdinal b∧j.map b=a:=by
    obtain ⟨q,qg⟩:=gen0.inhabited
    obtain ⟨em,ec,_,_,ord⟩:=check_map_ordinals_l (stage.stage.order_l Z) Z gen0 qg
    obtain ⟨b,bo,be⟩:=(ord a).mp oa
    have je:em b=j.map b:=(gval_check_map_l (stage.stage.order_l Z) Z gen0 qg em ec b (j.map b)).mp (jg b)
    exact ⟨b,bo,je.symm.trans be⟩
  let d0:=zhu_checked_cert_full_image Z Z0 j p.cert jall
  have oneN:∃x,W.mem x p.cert.one:=Classical.byContradiction fun h=>p.cert.ne
    ((Z.1.eq_of_same_members p.z p.cert.one fun a=>⟨fun az=>(p.ze a az).elim,fun ao=>(h ⟨_,ao⟩).elim⟩))
  obtain ⟨x,xo⟩:=oneN
  have cl:=zhu_gtg_cert_law Z0 d0 ⟨j.map x,j.mem.mpr xo⟩
  have cert:ZhuGTGCertLaw Z0 (j.map code) (a0 0) (j.map p.z) (j.map p.cert.lam) (j.map p.cert.P) (j.map p.cert.Q)
      (a0 9) (a0 10) (a0 11) (a0 7) (a0 8) (a0 12) (a0 13):=by
    rw [show a0 0=j.map w from lowEq 0,
      show a0 9=j.map p.cert.C from lowEq 9,show a0 10=j.map p.cert.F from lowEq 10,
      show a0 11=j.map p.cert.T from lowEq 11,show a0 7=j.map p.cert.NP from lowEq 7,
      show a0 8=j.map p.cert.one from lowEq 8,show a0 12=j.map p.cert.cr from lowEq 12,
      show a0 13=j.map p.cert.cd from lowEq 13]
    exact cl
  have lp:EffQLowPins (j.map p.z) (a0 1) (a0 2) (j.map p.α) (j.map p.β):=by
    rw [show a0 1=j.map p.H from lowEq 1,show a0 2=j.map p.h from lowEq 2]
    exact eff_Q_low_pins_image Z Z0 j p.low
  exact ⟨n,C,L0,b,nw,ne,stage,gen0,j,f,jg,fcomm,kAll,a0,deck,source0,β0,root,ae,dp,de,β0e,β0o,sp,sourceEq,lowEq,rootE,cert,lp⟩
#print axioms zhu_gtg_native_source_birth
end UltimateL.RouteCol
