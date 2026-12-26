import ColumnZhuNativeSourceBirth
import ColumnZhuBoundedRealDeck
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.WeakCollapse
open UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {W X:Structure.{0}}(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
variable {w lam Kp P L:W.Domain}{Gval:X.Domain}(j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) Gval)
local_alias "Y" => extension_l W Z P L P (fun p=>X.mem (j.map p) Gval)
variable (e:FullMap W Y)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e

include ZX in
/-- Direct standard bounded-stage version. The very same literal source
is born in the native standard Levy restriction; no comparison of
separately constructed product or prefix generic names is required. -/
theorem zhu_gtg_standard_source_birth
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)(high:Levy Z w lam Kp P L)
    (gen:Generic_d W P L P G)
    (eg:∀a,Gval_d W P L P G a (e.map a))
    (r:FullMap Y X)(rg:∀a y,Gval_d W P L P G a y→r.map y=j.map a)
    {R source:Y.Domain}
    (bounded:∀x,X.mem x (r.map R)↔VpNativeBoundedReal Z j w lam Gval x)
    {η code:W.Domain}(p:ZhuInitialGroundPins Z w code)
    (v:Fin 30→Y.Domain)(read:ZhuGTGSourceInnerRead (preserves_zf_l (Levy.poset Z high) Z gen) v R source)
    (first:∀i:Fin 14,e.map (p.fields Z i)=v ⟨i.val,by omega⟩)
    (uc:e.map code=v 18)(uz:e.map p.z=v 19)(ul:e.map p.cert.lam=v 20)
    (up:e.map p.cert.P=v 21)(uq:e.map p.cert.Q=v 22)
    (xr:Y.mem (v 15) R)(fr:Y.mem (v 16) R)(gr:Y.mem (v 17) R)
    (ob:Y.IsOrdinal (v 23))
    {anchor:Y.Domain}(ar:Y.mem anchor R):
    ∃s:Stage,
      ∃(a:Fin 18→s.model.Domain)(deck source0 β0 root:s.model.Domain),
          (∀i,s.i.map (a i)=v ⟨i.val,by omega⟩)∧
          Rt_tuple_d a deck∧s.i.map deck=v 24∧
          s.i.map β0=v 23∧s.model.IsOrdinal β0∧
          Rt_tuple_d (fun i:Fin 7=>[deck,s.j.map code,s.j.map p.z,s.j.map p.cert.lam,s.j.map p.cert.P,s.j.map p.cert.Q,β0].get i) source0∧
          s.i.map source0=source∧
          (∀i:Fin 14,a ⟨i.val,by omega⟩=s.j.map (p.fields Z i))∧
          s.i.map root=anchor∧
          ZhuGTGCertLaw (ZFC.models_zf_l s.zfc) (s.j.map code) (a 0) (s.j.map p.z)
            (s.j.map p.cert.lam) (s.j.map p.cert.P) (s.j.map p.cert.Q)
            (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13)∧
          EffQLowPins (s.j.map p.z) (a 1) (a 2) (s.j.map p.α) (s.j.map p.β):=by
  let ZY:=preserves_zf_l (Levy.poset Z high) Z gen
  let trace:=read.2.2.2.1
  let law:=trace.2.2.2.2.2.1
  have pp:Y.mem (v 14) (v 25):=trace.2.2.2.2.2.2.2.2.1
  have hp:EffAnalyticOnly ZY (v 0) R (v 1) (v 3) (v 4) (v 14)∧EffOldTreeCode (v 0) R (v 3) (v 5) (v 6) (v 14):=
    (law.1 _).mp pp
  obtain ⟨c,cr,codeRead⟩:=hp.2
  let list:Fin 5→Y.Domain:=fun i=>[c,v 15,v 16,v 17,anchor].get i
  have listR:∀i,Y.mem (list i) R:=Fin.cases cr (Fin.cases xr (Fin.cases fr (Fin.cases gr (Fin.cases ar (fun i=>i.elim0)))))
  have wEq:e.map w=v 0:=first 0
  have real i:Fn0_d (j.map w) (j.map w) (r.map (list i)):=by
    have fn:Fn0_d (e.map w) (e.map w) (list i):=wEq.symm ▸ read.2.2.2.2.2.2.2.2.2.1 _ (listR i)
    have eq:r.map (e.map w)=j.map w:=rg w _ (eg w)
    exact eq ▸ image_fn0_weak_l (ZF.modelsKP ZY) ZX.1 r.map r.inj r.full fn
  have born i:VpNativeBoundedReal Z j w lam Gval (r.map (list i)):=(bounded _).mp (r.mem.mpr (listR i))
  obtain ⟨s0,_,_,_⟩:=vp_native_bound_stage_of_real CW ZX j e hw ol high gen eg r rg (real 4) (born 4)
  obtain ⟨s,_,cap⟩:=zhu_bounded_real_deck CW ZX j e hw ol high gen eg r rg s0 (fun i=>r.map (list i)) real born
  let W':=s.model
  let Z0:=ZFC.models_zf_l s.zfc
  let K0:=ZF.modelsKP Z0
  let k:=s.i
  have kc a:k.map (s.j.map a)=e.map a:=s.square a
  have vals i:∃b:W'.Domain,k.map b=list i:=by
    obtain ⟨b,be,_⟩:=cap i
    exact ⟨b,r.inj be⟩
  obtain ⟨c0,ce⟩:=vals 0
  let a:Fin 18→Y.Domain:=fun i=>v ⟨i.val,by omega⟩
  have pre (q:Fin 18)(ne:q≠14):∃b:W'.Domain,k.map b=a q:=by
    by_cases h:q.val<14
    · exact ⟨s.j.map (p.fields Z ⟨q.val,h⟩),(kc _).trans (first ⟨q.val,h⟩)⟩
    · have cases:q=15∨q=16∨q=17:=by omega
      rcases cases with rfl|rfl|rfl
      · exact vals 1
      · exact vals 2
      · exact vals 3
  have wEq:k.map (s.j.map w)=a 0:=(kc w).trans (first 0)
  have FEq:k.map (s.j.map p.F)=a 3:=(kc p.F).trans (first 3)
  have iEq:k.map (s.j.map p.idx)=a 5:=(kc p.idx).trans (first 5)
  have oEq:k.map (s.j.map p.o)=a 6:=(kc p.o).trans (first 6)
  obtain ⟨outer,outerPair⟩:=(kp_pair_l (ZF.modelsKP ZY)).total (e.map η) (v 24)
  have pair:KPair_d Y outer (k.map (s.j.map η)) (v 24):=(kc η).symm ▸ outerPair
  have ce0:k.map c0=c:=ce
  obtain ⟨a0,deck,tmp,ae,dp,_,de,_⟩:=zhu_stable_packet_capture Z0 ZY k wEq FEq iEq oEq hp.1.1.1
    (ce0.symm ▸ codeRead) pre read.1 pair
  obtain ⟨q,qg⟩:=gen.inhabited
  obtain ⟨em,ec,_,_,ord⟩:=check_map_ordinals_l (Levy.poset Z high) Z gen qg
  obtain ⟨βW,βOrd,βe0⟩:=(ord (v 23)).mp ob
  have βe:e.map βW=v 23:=((gval_check_map_l (Levy.poset Z high) Z gen qg em ec βW (e.map βW)).mp (eg βW)).symm.trans βe0
  let β0:=s.j.map βW
  have β0e:k.map β0=v 23:=(kc βW).trans βe
  have β0o:W'.IsOrdinal β0:=(KP.kp_ord_image_l K K0 s.j.map s.j.inj s.j.full).mp βOrd
  let aS:Fin 7→W'.Domain:=fun i=>[deck,s.j.map code,s.j.map p.z,s.j.map p.cert.lam,s.j.map p.cert.P,s.j.map p.cert.Q,β0].get i
  obtain ⟨source0,sp⟩:=rt_tuple_exists_l K0 aS
  have sq:(fun i=>k.map (aS i))=(fun i:Fin 7=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i):=
    funext (Fin.cases de (Fin.cases ((kc code).trans uc) (Fin.cases ((kc p.z).trans uz)
      (Fin.cases ((kc p.cert.lam).trans ul) (Fin.cases ((kc p.cert.P).trans up)
      (Fin.cases ((kc p.cert.Q).trans uq) (Fin.cases β0e (fun i=>i.elim0))))))))
  have sourceEq:k.map source0=source:=rt_tuple_unique_l ZY.1 (sq ▸ zhu_trace_tuple_image k sp) read.2.1
  have lowEq (i:Fin 14):a0 ⟨i.val,by omega⟩=s.j.map (p.fields Z i):=
    k.inj ((ae _).trans (((kc _).trans (first i)).symm))
  obtain ⟨root,rootEq⟩:=vals 4
  have rootE:k.map root=anchor:=rootEq
  have jall a (oa:W'.IsOrdinal a):∃b,W.IsOrdinal b∧s.j.map b=a:=by
    obtain ⟨q,qg⟩:=s.gen.inhabited
    obtain ⟨em,ec,_,_,ord⟩:=check_map_ordinals_l (Levy.poset Z s.low) Z s.gen qg
    obtain ⟨b,bo,be⟩:=(ord a).mp oa
    have je:em b=s.j.map b:=(gval_check_map_l (Levy.poset Z s.low) Z s.gen qg em ec b (s.j.map b)).mp (s.ground b)
    exact ⟨b,bo,je.symm.trans be⟩
  let d0:=zhu_checked_cert_full_image Z Z0 s.j p.cert jall
  have oneN:∃x,W.mem x p.cert.one:=Classical.byContradiction fun h=>p.cert.ne
    ((Z.1.eq_of_same_members p.z p.cert.one fun a=>⟨fun az=>(p.ze a az).elim,fun ao=>(h ⟨_,ao⟩).elim⟩))
  obtain ⟨x,xo⟩:=oneN
  have cl:=zhu_gtg_cert_law Z0 d0 ⟨s.j.map x,s.j.mem.mpr xo⟩
  have cert:ZhuGTGCertLaw Z0 (s.j.map code) (a0 0) (s.j.map p.z) (s.j.map p.cert.lam) (s.j.map p.cert.P) (s.j.map p.cert.Q)
      (a0 9) (a0 10) (a0 11) (a0 7) (a0 8) (a0 12) (a0 13):=by
    rw [show a0 0=s.j.map w from lowEq 0,
      show a0 9=s.j.map p.cert.C from lowEq 9,show a0 10=s.j.map p.cert.F from lowEq 10,
      show a0 11=s.j.map p.cert.T from lowEq 11,show a0 7=s.j.map p.cert.NP from lowEq 7,
      show a0 8=s.j.map p.cert.one from lowEq 8,show a0 12=s.j.map p.cert.cr from lowEq 12,
      show a0 13=s.j.map p.cert.cd from lowEq 13]
    exact cl
  have lp:EffQLowPins (s.j.map p.z) (a0 1) (a0 2) (s.j.map p.α) (s.j.map p.β):=by
    rw [show a0 1=s.j.map p.H from lowEq 1,show a0 2=s.j.map p.h from lowEq 2]
    exact eff_Q_low_pins_image Z Z0 s.j p.low
  exact ⟨s,a0,deck,source0,β0,root,ae,dp,de,β0e,β0o,sp,sourceEq,lowEq,rootE,cert,lp⟩
#print axioms zhu_gtg_standard_source_birth
end UltimateL.RouteCol
