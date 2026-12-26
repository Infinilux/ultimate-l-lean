import ColumnZhuBornTailWindowSigns
import ColumnZhuBornTailProbeReceipt
import UBDerivedBornTailFromComparison
import UBDerivedTailSameStandardCompare
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M X:Structure.{0}}(CM:M.Models ZFC)(ZX:X.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 12000000
set_option maxRecDepth 7500

variable {w lam η U Kstd Pstd Lstd:M.Domain}{Fstandard:X.Domain}(j:FullMap M X)
local notation "Gstd" => (fun p=>X.mem (j.map p) Fstandard)
local_alias "Y" => extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) Fstandard)
variable (u:FullMap M Y)

include ZX in
/-- The actual λ-complemented global pair has exactly the fixed
original successful trace as its projection on the ENTIRE
symmetric real carrier. Each real has a genuine bounded birth;
the named probe uses that exact last cardinal, and the selected
actual tail is absorbed over that very birth by a common
standard collapse. No new real or independent generic is substituted. -/
theorem zhu_standard_global_pair_signs
    (hw:M.IsOmega w)(inf:M.IsInfiniteCardinal I w lam)
    (af:M.IsSetFunctionFromTo I η w U)
    (inc:∀i n κ δ,M.mem i n→Rd_entry_d i κ η→Rd_entry_d n δ η→M.mem κ δ)
    (sup:∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ η∧M.mem ξ κ)
    (wood:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (high:Levy Z w lam Kstd Pstd Lstd)
    (gen:Generic_d M Pstd Lstd Pstd Gstd)
    (ug:∀a,Gval_d M Pstd Lstd Pstd Gstd a (u.map a))
    (r:FullMap Y X)(rg:∀a y,Gval_d M Pstd Lstd Pstd Gstd a y→r.map y=j.map a)
    {Rstar:Y.Domain}(bounded:∀x,X.mem x (r.map Rstar)↔VpNativeBoundedReal Z j w lam Fstandard x)
    {Rold Dpoint B F T S m Vm HF P_low:M.Domain}
    (global:GroundPair Z w Rold Dpoint lam B F T S)
    (complements:∀ C L,M.CardinalLess I C lam→Cond_order_d M C L C→QComplements (M:=M) C L w B F T S)
    (real:Baire_d I w Rold)(rd:M.mem Rold Vm)
    (wm:M.mem w m)(lm:M.mem lam m)
    (regm:M.IsRegularCardinal I m)(strm:M.IsStrongLimitCardinal I m)(rm:V_d I m Vm)
    (hf:V_d I w HF)(lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (ad:∀i,M.mem (a i) Vm)(sd:∀i,M.mem (s i) Vm)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))(sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    {S0 k l n U0 B0 α0 β0:M.Domain}
    (rows:VpPairPacket Z (s 1) S0 k∧VpPairPacket Z k (s 3) l∧
      VpPairPacket Z l U0 n∧VpPairPacket Z n B0 (a 8))
    (rowD:M.mem S0 Vm∧M.mem k Vm∧M.mem l Vm∧M.mem n Vm∧M.mem U0 Vm∧M.mem B0 Vm)
    (ze:∀x,¬M.mem x (s 2))
    (pins:EffQLowPins (s 2) (a 1) (a 2) α0 β0)(aD:M.mem α0 Vm)(bD:M.mem β0 Vm)
    (sourceTails:∀θ,M.mem θ lam→∃T:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ,
        (∀i,(T.orig.a i).val=a i)∧(∀i:Fin 9,i.val<8→(T.orig.s i).val=s i)∧
        (∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ T.η∧M.mem ξ κ))
    (source:Formula.satisfies (⟨fun i=>[Rstar,u.map (s 7)].get i,fun _=>Rstar⟩:Env Y 2) zhuGTGSourceInner):
    let ZY:=preserves_zf_l (Levy.poset Z high) Z gen
    let J:=kp_pair_l (ZF.modelsKP ZY)
    ∀ y,Y.mem y Rstar→
      (Tp_projection_d J (u.map w) (u.map w) (u.map B) (u.map F) (u.map T) y↔
        Formula.satisfies (⟨fun i=>[Rstar,u.map (s 0),y].get i,fun _=>Rstar⟩:Env Y 3) zhuStableInnerFormula)∧
      (Tp_projection_d J (u.map w) (u.map w) (u.map B) (u.map F) (u.map S) y↔
        ¬Formula.satisfies (⟨fun i=>[Rstar,u.map (s 0),y].get i,fun _=>Rstar⟩:Env Y 3) zhuStableInnerFormula):=by
  let ZY:=preserves_zf_l (Levy.poset Z high) Z gen
  have below i δ (id:Rd_entry_d i δ η):M.mem δ lam:=by
    obtain ⟨ii,ss,iw⟩:=hw.1.2 i (af.input_mem_of_pairMember id)
    obtain ⟨δ',_,e'⟩:=af.2.2 ii iw
    exact (sup δ).mpr ⟨ii,δ',iw,e',inc i ii δ δ' ss.predecessor_mem id e'⟩
  have big i δ (id:Rd_entry_d i δ η):M.IsUncountableCardinal I w δ:=by
    obtain ⟨w0,V0,hw0,ww,reg,_,_,_⟩:=wood i δ id
    exact ⟨reg.isCardinal,(hw0.eq_l Z.1 hw) ▸ ww⟩
  have cofinal α (al:M.mem α lam):∃δ,M.mem δ lam∧M.mem α δ∧Woodin_d I δ:=by
    obtain ⟨i,δ,_,id,ad⟩:=(sup α).mp al
    exact ⟨δ,below i δ id,ad,wood i δ id⟩
  have cof (α:M.Domain)(al:M.mem α lam):∃κ,M.mem κ lam∧M.mem α κ∧M.mem w κ∧
      M.IsRegularCardinal I κ∧M.IsStrongLimitCardinal I κ:=by
    obtain ⟨κ,κl,aκ,wd⟩:=cofinal α al
    obtain ⟨w0,V0,hw0,ww,reg,str,_,_⟩:=wd
    exact ⟨κ,κl,aκ,(hw0.eq_l Z.1 hw) ▸ ww,reg,str⟩
  obtain ⟨P,R,prod⟩:=fp_product_l Z hw af
  obtain ⟨G0,_,g,t,onto,check,cmp,σ,R0,rp,rv,same⟩:=
    vp_native_product_same_standard_compare CM ZX j hw inf.1.1 high gen r rg bounded af inc sup big prod
  obtain ⟨TC,UC,QC,SC,BC,LBC,L1,F1,F2,F3,F0,comparison,push⟩:=cmp
  let G:=fun q=>X.mem (j.map q) G0
  have comm c v (cv:Gval_d M P R P G c v):t.map v=u.map c:=check c v _ cv (ug c)
  apply @zhu_Rstar_pair_exact_signs M Y CM ZY w lam η U P R σ Rold Dpoint B F T S (s 0)
    global complements inf af inc below wood prod rp G g t onto u comm R0 Rstar rv same
  intro y _ p
  obtain ⟨θ,tail,oa,os,tsup,later,probe,sameκ,⟨h⟩⟩:=
    zhu_born_tail_probe_receipt CM real rd inf wm lm regm strm rm hf lowtr lowct cnt cofinal a s sourceTails p.κl p.card
  obtain ⟨factor⟩:=
    zhu_born_tail_factor_from_comparison CM ZX j hw inf high gen u ug r rg bounded af big inc prod comparison g push
      p cof tail.heights tail.inc tsup tail.woodin later tail.prod
  exact @zhu_born_tail_window_signs M Y CM ZY w lam η P R Rold Dpoint B F T S m Vm P_low θ w
    global complements inf cnt G u y Rstar p af.1 wm lm regm strm rm dn DZ tail probe h sameκ a s ad sd we dp sp oa os
    S0 k l n U0 B0 α0 β0 rows rowD ze pins aD bD factor source

#print axioms zhu_standard_global_pair_signs
end UltimateL.RouteCol
