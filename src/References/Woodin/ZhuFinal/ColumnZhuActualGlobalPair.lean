import ColumnZhuStandardTailWindow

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
/-- From the one actual fixed source in the standard symmetric
collapse, construct the global pair. The witnesses are genuine
native tail windows at EVERY scale; the payoff is a single actual
ground Separation set with the literal original fixed inner sign. -/
theorem zhu_global_pair_from_standard_source
    {w lam A U Pstd Lstd Kstd m Vm Rold P_low HF:M.Domain}
    (hw:M.IsOmega w)(inf:M.IsInfiniteCardinal I w lam)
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
    (real:Baire_d I w Rold)(rd:M.mem Rold Vm)
    (hf:V_d I w HF)(lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)
    (sourceTruth:Formula.satisfies (⟨fun i=>[Rstar,u.map (s 7)].get i,fun _=>Rstar⟩:
      Env (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)) 2) zhuGTGSourceInner):
    ∃ Dpoint Y F T S0,M.MemberSubset Dpoint Rold ∧ GroundPair Z w Rold Dpoint lam Y F T S0 ∧
      (∀ B Q,M.CardinalLess I B lam→Cond_order_d M B Q B→QComplements (M:=M) B Q w Y F T S0)∧
      (∀v,M.mem v Rold→(M.mem v Dpoint↔Formula.satisfies (⟨fun i=>[Rstar,u.map (s 0),u.map v].get i,fun _=>Rstar⟩:
        Env (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)) 3) zhuStableInnerFormula))∧
      (∀θ,M.mem θ lam→∃T:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ,
        (∀i,(T.orig.a i).val=a i)∧(∀i:Fin 9,i.val<8→(T.orig.s i).val=s i)∧
        (∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ T.η∧M.mem ξ κ)):=by
  let Y0:=extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)
  let YZ:=preserves_zf_l (Levy.poset Z high) Z gen
  have ol:=inf.1.1
  obtain ⟨P,L,prod⟩:=fp_product_l Z hw af
  obtain ⟨G,_,g,t,to,checks,σ,Rnew,rp,rv,same⟩:=
    vp_native_product_same_standard_real CM ZX j hw ol high gen r rg bounded af inc sup wood prod
  have all c v (cv:Gval_d M P L P (fun p=>X.mem (j.map p) G) c v):t.map v=u.map c:=
    checks c v _ cv (ug c)
  obtain ⟨o,empty,_⟩:=hw.1.1
  obtain ⟨a1,ap1⟩:=KP.exists_pair (ZF.modelsKP Z) A A
  obtain ⟨a2,ap2⟩:=KP.exists_pair (ZF.modelsKP Z) A (s 0)
  obtain ⟨pack,pk0⟩:=KP.exists_pair (ZF.modelsKP Z) a1 a2
  have pk:KPair_d M pack A (s 0):=⟨a1,a2,fun x=>(ap1 x).trans ⟨fun h=>h.elim id id,Or.inl⟩,ap2,pk0⟩
  obtain ⟨_,fullSign⟩:=vp_native_tail_fixed_sign CM hw empty af prod rp g t to u all rv same pk sourceTruth
  obtain ⟨Dpoint,dsub,dread⟩:=zhu_gtg_pointset Z (packet:=pack) real
  have pointSign v (vr:M.mem v Rold):M.mem v Dpoint↔Formula.satisfies (⟨fun i=>[Rstar,u.map (s 0),u.map v].get i,fun _=>Rstar⟩:Env Y0 3) zhuStableInnerFormula:=
    ((dread v).trans ⟨And.right,fun h=>⟨vr,h⟩⟩).trans (fullSign v)
  have cofinal α (al:M.mem α lam):∃δ,M.mem δ lam∧M.mem α δ∧Woodin_d I δ:=by
    obtain ⟨i,δ,iw,ie,aδ⟩:=(sup α).mp al
    obtain ⟨j0,ss,jw⟩:=hw.1.2 i iw
    obtain ⟨δ',_,e'⟩:=af.2.2 j0 jw
    exact ⟨δ,(sup δ).mpr ⟨j0,δ',jw,e',inc i j0 δ δ' ss.predecessor_mem ie e'⟩,aδ,wood i δ ie⟩
  have source θ (θl:M.mem θ lam):∃T:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ,
        (∀i,(T.orig.a i).val=a i)∧(∀i:Fin 9,i.val<8→(T.orig.s i).val=s i)∧
        (∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ T.η∧M.mem ξ κ):=
    zhu_standard_tail_window CM ZX hw ol θl af inc sup wood j high gen r rg bounded u ug wm lm reg str rank cnt
      a s ad sd we dp sp cl rows rowD ze pins aD bD low real sourceTruth pointSign
  obtain ⟨Y,F,T,S0,pair,comp⟩:=zhu_fixed_pair_from_actual_tail_windows CM real rd inf wm lm reg str rank hf
    lowtr lowct cnt cofinal (fun θ θl=>by obtain ⟨t,_,_,_⟩:=source θ θl;exact ⟨t⟩)
  exact ⟨Dpoint,Y,F,T,S0,dsub,pair,comp,pointSign,source⟩

#print axioms zhu_global_pair_from_standard_source
end UltimateL.RouteCol
