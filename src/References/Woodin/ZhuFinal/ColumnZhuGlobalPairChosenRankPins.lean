import ColumnZhuGlobalPairChosenRank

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
/-- Fully actual fixed source tree production after choosing the
one inaccessible rank from its finite packet. Decoder row parameters
and low rank pins are taken from the actual certificate/frame. -/
theorem zhu_global_pair_chosen_rank_pins
    {w lam A U Pstd Lstd Kstd Rold P_low HF:M.Domain}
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
    (larg:∀a,M.IsOrdinal a→∃m,M.mem a m∧M.IsRegularCardinal I m∧M.IsStrongLimitCardinal I m)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (we:a 0=w)
    (dp:Rt_tuple_d a (s 0))
    (sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (cl:ZhuGTGCertLaw Z (s 1) (a 0) (s 2) (s 3) (s 4) (s 5)
      (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13))
    (ze:∀x,¬M.mem x (s 2))
    (base:EffQLowBase (s 2) (a 1) (a 2))
    (low:∀i:Fin 18,i.val<9∨14≤i.val→M.mem (a i) P_low)
    (real:Baire_d I w Rold)
    (hf:V_d I w HF)(lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)
    (sourceTruth:Formula.satisfies (⟨fun i=>[Rstar,u.map (s 7)].get i,fun _=>Rstar⟩:
      Env (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)) 2) zhuGTGSourceInner):
    ∃ m Vm,M.mem w m∧M.mem lam m∧M.IsRegularCardinal I m∧M.IsStrongLimitCardinal I m∧V_d I m Vm∧
    M.mem Rold Vm∧(∀i,M.mem (a i) Vm)∧(∀i,M.mem (s i) Vm)∧
    ∃ dn:Nonempty {x // M.mem x Vm},∃ DZ:(rt_model_l Vm dn).Models ZF,
    ∃ Dpoint Y F T S0,M.MemberSubset Dpoint Rold ∧ GroundPair Z w Rold Dpoint lam Y F T S0 ∧
      (∀ B Q,M.CardinalLess I B lam→Cond_order_d M B Q B→QComplements (M:=M) B Q w Y F T S0)∧
      (∀v,M.mem v Rold→(M.mem v Dpoint↔Formula.satisfies (⟨fun i=>[Rstar,u.map (s 0),u.map v].get i,fun _=>Rstar⟩:
        Env (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) f)) 3) zhuStableInnerFormula))∧
      (∃ Sdec k l n U0 B0 α β,
        (VpPairPacket Z (s 1) Sdec k∧VpPairPacket Z k (s 3) l∧
          VpPairPacket Z l U0 n∧VpPairPacket Z n B0 (a 8))∧
        (M.mem Sdec Vm∧M.mem k Vm∧M.mem l Vm∧M.mem n Vm∧M.mem U0 Vm∧M.mem B0 Vm)∧
        EffQLowPins (s 2) (a 1) (a 2) α β∧M.mem α Vm∧M.mem β Vm)∧
      (∀θ,M.mem θ lam→∃T:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ,
        (∀i,(T.orig.a i).val=a i)∧(∀i:Fin 9,i.val<8→(T.orig.s i).val=s i)∧
        (∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ T.η∧M.mem ξ κ)):=by
  obtain ⟨U0,B0,rows0,_,_,_,_,_,_,_,_,_,_,_,_⟩:=cl.1
  obtain ⟨S,k,l,n,r0,r1,r2,r3⟩:=rows0
  have rows:VpPairPacket Z (s 1) S k∧VpPairPacket Z k (s 3) l∧
      VpPairPacket Z l U0 n∧VpPairPacket Z n B0 (a 8):=⟨r0,r1,r2,r3⟩
  obtain ⟨α,β,pins⟩:=eff_Q_low_pins_exists base
  obtain ⟨m,Vm,wm,lm,reg,str,rank,rd,_,_,ad,sd,rowD,aD,bD,dn,DZ⟩:=
    zhu_choose_static_rank CM (Rold:=Rold) (HF:=HF) (P_low:=P_low) (S:=S) (k:=k) (l:=l) (n:=n)
      (U0:=U0) (B0:=B0) (α:=α) (β:=β) hw inf.1.1 larg a s
  obtain ⟨Dpoint,Y,F,T,S0,dsub,pair,comp,point,source⟩:=
    zhu_global_pair_from_standard_source CM ZX hw inf af inc sup wood j high gen r rg bounded u ug wm lm reg str rank cnt
      (dn:=dn) (DZ:=DZ) a s ad sd we dp sp cl rows rowD ze pins aD bD low real rd hf lowtr lowct sourceTruth
  exact ⟨m,Vm,wm,lm,reg,str,rank,rd,ad,sd,dn,DZ,Dpoint,Y,F,T,S0,dsub,pair,comp,point,⟨S,k,l,n,U0,B0,α,β,rows,rowD,pins,aD,bD⟩,source⟩

#print axioms zhu_global_pair_chosen_rank_pins
end UltimateL.RouteCol
