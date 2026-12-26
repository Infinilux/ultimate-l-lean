import ColumnZhuActualTailProbe
import UBDerivedTailFixedSign
import ColumnZhuUniformRankContinuation
import ColumnZhuGTGPointset

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M X:Structure.{0}} (CM:M.Models ZFC) (ZX:X.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000

include ZX in
/-- Actual original source window on an arbitrarily high genuine
tail. Both original source truth and the fixed payoff come from
the SAME standard actual symmetric collapse. The uniform fixed-m
rank theorem now reconstructs all moving upper slots; no per-tail
unbounded rank choice is made. -/
theorem zhu_standard_tail_window
    {w lam A U Pstd Lstd Kstd m Vm Rold Dpoint P_low θ:M.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal lam)(θl:M.mem θ lam)
    (af:M.IsSetFunctionFromTo I A w U)
    (inc:∀i j κ δ,M.mem i j→Rd_entry_d i κ A→Rd_entry_d j δ A→M.mem κ δ)
    (sup:∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ A∧M.mem ξ κ)
    (wood:∀ i δ,Rd_entry_d i δ A→Woodin_d I δ)
    (j:FullMap M X) {f:X.Domain}
    (high:Levy Z w lam Kstd Pstd Lstd)
    (gen:Generic_d M Pstd Lstd Pstd (fun p=>X.mem (j.map p) f))
    (r:FullMap (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)) X)
    (rg:∀a y,Gval_d M Pstd Lstd Pstd (fun p=>X.mem (j.map p) f) a y→r.map y=j.map a)
    {Rstar:(extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)).Domain}
    (bounded:∀x,X.mem x (r.map Rstar)↔VpNativeBoundedReal Z j w lam f x)
    (u:FullMap M (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)))
    (ug:∀c,Gval_d M Pstd Lstd Pstd (fun p=>X.mem (j.map p) f) c (u.map c))
    (wm:M.mem w m)(lm:M.mem lam m)(reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)
    (rank:V_d I m Vm)(cnt:∃e:Nat→M.Domain,Function.Surjective e)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (ad:∀i,M.mem (a i) Vm)(sd:∀i,M.mem (s i) Vm)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))
    (sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (cl:ZhuGTGCertLaw Z (s 1) (a 0) (s 2) (s 3) (s 4) (s 5)
      (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13))
    {S k l n U0 B0 α β:M.Domain}
    (rows:VpPairPacket Z (s 1) S k ∧ VpPairPacket Z k (s 3) l ∧
      VpPairPacket Z l U0 n ∧ VpPairPacket Z n B0 (a 8))
    (rowD:M.mem S Vm∧M.mem k Vm∧M.mem l Vm∧M.mem n Vm∧M.mem U0 Vm∧M.mem B0 Vm)
    (ze:∀x,¬M.mem x (s 2))
    (pins:EffQLowPins (s 2) (a 1) (a 2) α β)(aD:M.mem α Vm)(bD:M.mem β Vm)
    (low:∀i:Fin 18,i.val<9∨14≤i.val→M.mem (a i) P_low)
    (real:Baire_d I w Rold)
    (sourceTruth:Formula.satisfies (⟨fun i=>[Rstar,u.map (s 7)].get i,fun _=>Rstar⟩:
      Env (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)) 2) zhuGTGSourceInner)
    (pointSign:∀v,M.mem v Rold→(M.mem v Dpoint↔
      Formula.satisfies (⟨fun i=>[Rstar,u.map (s 0),u.map v].get i,fun _=>Rstar⟩:
      Env (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)) 3) zhuStableInnerFormula)):
    ∃ T:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ,
      (∀ i,(T.orig.a i).val=a i)∧
      (∀ i:Fin 9,i.val<8→(T.orig.s i).val=s i)∧
      (∀ ξ,M.mem ξ lam↔∃ i κ,M.mem i w∧Rd_entry_d i κ T.η∧M.mem ξ κ):=by
  let Y:=extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)
  obtain ⟨η,P,R,o,δ0,ow,empty,first,firstAbove,heights,inc',sup',wood',prod⟩:=
    vp_cofinal_woodin_tail CM hw ol θl af inc sup wood
  have below i δ (ie:Rd_entry_d i δ η):M.mem δ lam:=by
    obtain ⟨ii,ss,jw⟩:=hw.1.2 i (heights.input_mem_of_pairMember ie)
    obtain ⟨δ',_,e'⟩:=heights.2.2 ii jw
    exact (sup' δ).mpr ⟨ii,δ',jw,e',inc' i ii δ δ' ss.predecessor_mem ie e'⟩
  obtain ⟨a1,ap1⟩:=KP.exists_pair (ZF.modelsKP Z) η η
  obtain ⟨a2,ap2⟩:=KP.exists_pair (ZF.modelsKP Z) η (s 0)
  obtain ⟨pack,pk0⟩:=KP.exists_pair (ZF.modelsKP Z) a1 a2
  have pk:KPair_d M pack η (s 0):=⟨a1,a2,fun x=>(ap1 x).trans ⟨fun h=>h.elim id id,Or.inl⟩,ap2,pk0⟩
  obtain ⟨ηM,pM,packM,lM,fn,R0,rM,pd⟩:=zhu_tail_ground_rank CM hw wm lm reg rank heights below ol prod (sd 0) pk
  obtain ⟨G,_,g,t,to,checks,σ,Rnew,rp,rv,same⟩:=
    vp_native_product_same_standard_real CM ZX j hw ol high gen r rg bounded heights inc' sup' wood' pd
  let E:=extension_l M Z P R0 P (fun p=>X.mem (j.map p) G)
  let EZ:=preserves_zf_l (pd.order_l Z) Z g
  have EC:=preserves_zfc_l (pd.order_l Z) CM g
  obtain ⟨b,bg⟩:=g.inhabited
  obtain ⟨e0,ec,ef,ei⟩:=check_map_l (pd.order_l Z) Z g bg
  let e:FullMap M E:=⟨e0,ei,ef⟩
  have eg c:Gval_d M P R0 P (fun p=>X.mem (j.map p) G) c (e.map c):=
    (gval_check_map_l (pd.order_l Z) Z g bg e0 ec c (e0 c)).mpr rfl
  have all c v (cv:Gval_d M P R0 P (fun p=>X.mem (j.map p) G) c v):t.map v=u.map c:=
    checks c v _ cv (ug c)
  obtain ⟨top,_⟩:=vp_native_tail_fixed_sign CM hw empty heights pd rp g t to u all rv same pk sourceTruth
  let s':Fin 9→M.Domain:=fun i=>if i.val=8 then pack else s i
  have seq (i:Fin 9) (hi:i.val<8):s' i=s i:=ite_eq_right (by omega)
  have sd' i:M.mem (s' i) Vm:=by
    by_cases h:i.val=8
    · simpa only [s',ite_eq_left h] using packM
    · simpa only [s',ite_eq_right h] using sd i
  have eq0:s' 0=s 0:=seq 0 (by decide)
  have eq1:s' 1=s 1:=seq 1 (by decide)
  have eq2:s' 2=s 2:=seq 2 (by decide)
  have eq3:s' 3=s 3:=seq 3 (by decide)
  have eq4:s' 4=s 4:=seq 4 (by decide)
  have eq5:s' 5=s 5:=seq 5 (by decide)
  have eq7:s' 7=s 7:=seq 7 (by decide)
  have eq8:s' 8=pack:=ite_eq_left rfl
  have sp':Rt_tuple_d (fun i:Fin 7=>s' ⟨i.val,by omega⟩) (s' 7):=by
    rw [eq7]
    have eq:(fun i:Fin 7=>s' ⟨i.val,by omega⟩)=(fun i:Fin 7=>s ⟨i.val,by omega⟩):=funext fun i=>seq _ (Nat.lt_trans i.isLt (by decide))
    rw [eq];exact sp
  obtain ⟨dn',DZ',orig,oa,os,rankSign⟩:=zhu_gtg_uniform_rank_continuation CM hw empty fn pd rp g EC e eg rv
    (by obtain ⟨enum,onto⟩:=cnt;exact extension_countable_l Z enum onto)
    reg str wm rank ηM lM pM rM a s' ad sd' we (eq0.symm ▸ dp) sp'
    (by rw [eq8,eq0];exact pk)
    (by rw [eq1,eq2,eq3,eq4,eq5];exact cl)
    (by rw [eq1,eq3];exact rows) rowD (eq2.symm ▸ ze) (eq2.symm ▸ pins) aD bD (eq7.symm ▸ top)
  have original:∀v:(rt_model_l Vm dn).Domain,Fn0_d (⟨w,orig.wo⟩:(rt_model_l Vm dn).Domain) (⟨w,orig.wo⟩:(rt_model_l Vm dn).Domain) v→
    (ZhuStableContinuationQuery DZ ⟨w,orig.wo⟩ (orig.s 8) v↔M.mem v.val Dpoint):=by
    intro v vr
    have vv:Fn0_d w w v.val:= (zhu_full_fn0_iff DZ Z Subtype.val
      (fun _ _ h=>Subtype.ext h) (fun a y=>⟨fun h=>⟨⟨y,(v_transitive_l I rank) a.val a.property y h⟩,h,rfl⟩,
        by rintro ⟨x,h,rfl⟩;exact h⟩)).mp vr
    have vR:M.mem v.val Rold:=(real.2 _).mpr (fn0_function_l (ZF.modelsKP Z) vv)
    have point:=pointSign v.val vR
    let ρ:Env E 3:=⟨fun i=>[Rnew,e.map (s 0),e.map v.val].get i,fun _=>Rnew⟩
    have row:(image_env_l t.map ρ).bound=(fun i:Fin 3=>[Rstar,u.map (s 0),u.map v.val].get i):=
      funext (Fin.cases same (Fin.cases (all _ _ (eg _)) (Fin.cases (all _ _ (eg _)) (fun i=>i.elim0))))
    let τ:Env Y 3:=⟨fun i=>[Rstar,u.map (s 0),u.map v.val].get i,fun _=>Rstar⟩
    have row0:(image_env_l t.map ρ).bound=τ.bound:=row
    have iso:= (vp_surj_full_truth t to zhuStableInnerFormula ρ).trans (Formula.closed_env_l _ zhuStableInnerFormula_closed row0)
    have bit:=rankSign v
    rw [eq0] at bit
    exact bit.trans (iso.trans point.symm)
  exact ⟨{η:=η,P:=P,R:=R0,o:=o,δ0:=δ0,ow:=ow,empty:=empty,first:=first,firstAbove:=firstAbove,heights:=fn,
          inc:=inc',below:=below,woodin:=wood',prod:=pd,pM:=pM,rM:=rM,orig:=orig,low:=fun i hi=>(oa i).symm ▸ low i hi,
          original:=original},oa,fun i hi=>(os i).trans (seq i hi),sup'⟩

#print axioms zhu_standard_tail_window
end UltimateL.RouteCol
