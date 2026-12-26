import ColumnZhuTailGroundRank
import ColumnZhuGTGProbeNonstationary
import ColumnZhuActualWindowAgreement

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 7000000

/-- One actual tail packet and all fixed-window source truth in the
same original rank.  This record contains no good hull assumption,
which is proved from the actual stationary contradiction. -/
structure ZhuActualTailWindow {w lam Vm m Dpoint P_low:M.Domain}
    (dn:Nonempty {x // M.mem x Vm})(DZ:(rt_model_l Vm dn).Models ZF)
    (θ:M.Domain) where
  η:M.Domain
  P:M.Domain
  R:M.Domain
  o:M.Domain
  δ0:M.Domain
  ow:M.mem o w
  empty:∀ x,¬M.mem x o
  first:Rd_entry_d o δ0 η
  firstAbove:M.mem θ δ0
  heights:M.IsSetFunctionFromTo I η w lam
  inc:∀i j κ δ,M.mem i j→Rd_entry_d i κ η→Rd_entry_d j δ η→M.mem κ δ
  below:∀i δ,Rd_entry_d i δ η→M.mem δ lam
  woodin:∀ i δ,Rd_entry_d i δ η→Woodin_d I δ
  prod:Fp_product_d Z w η P R
  pM:M.mem P Vm
  rM:M.mem R Vm
  orig:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ
  low:∀i:Fin 18,i.val<9∨14≤i.val→M.mem (orig.a i).val P_low
  original:∀u:(rt_model_l Vm dn).Domain,Fn0_d (⟨w,orig.wo⟩:(rt_model_l Vm dn).Domain) (⟨w,orig.wo⟩:(rt_model_l Vm dn).Domain) u→
      (ZhuStableContinuationQuery DZ ⟨w,orig.wo⟩ (orig.s 8) u↔M.mem u.val Dpoint)

/-- Genuine nonstationarity for each actual small probe with its
tail packet. Both baseline and bad-window comparisons are fully
implemented at this endpoint: no stationarity-correctness premise. -/
theorem zhu_actual_tail_nonstationary
    {w Rold Dpoint lam m Vm HF P_low α χ δ θ Vχ Vδ:M.Domain}
    (real:Baire_d I w Rold)(rd:M.mem Rold Vm)
    (wm:M.mem w m)(lm:M.mem lam m)
    (regm:M.IsRegularCardinal I m)(strm:M.IsStrongLimitCardinal I m)(rm:V_d I m Vm)
    (hf:V_d I w HF)
    (lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (T:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ)
    (δθ:M.mem δ θ)(χδ:M.mem χ δ)
    (wχ:M.mem w χ)(regχ:M.IsRegularCardinal I χ)(strχ:M.IsStrongLimitCardinal I χ)
    (rχ:V_d I χ Vχ)(rδ:V_d I δ Vδ)
    (s:ZhuSmallProbeDraft CM w Dpoint lam α χ Vχ Vδ Vm (T.orig.s 8).val)
    (top:ZhuPosetTop s.p.val s.q.val s.σ.val):
    ¬Cs_stationary_d I w s.X s.S s.C:=by
  have hw:=real.1
  have allbelow i δ (h:Rd_entry_d i δ T.η):M.mem δ m:=
    regm.isCardinal.1.transitive lam lm δ (T.below i δ h)
  have inc i j κ δ (succ:M.SuccessorOf j i) (ik:Rd_entry_d i κ T.η) (jd:Rd_entry_d j δ T.η):M.mem κ δ:=
    T.inc i j κ δ succ.predecessor_mem ik jd
  have lmV:=ZF.v_ordinal_mem_l I Z rm lm
  have agree:=zhu_actual_window_agreement CM hw T.heights T.woodin inc rm wm regm strm allbelow
    T.orig.ao T.pM T.rM lmV hf T.prod dn DZ T.orig real rd lowtr lowct T.low cnt
  obtain ⟨n,ns,nw⟩:=hw.1.2 T.o T.ow
  obtain ⟨P1,R1,b1,stage⟩:=T.prod.stage_l Z hw nw T.heights
  have od:=T.woodin _ _ T.first
  have od0:=od
  obtain ⟨_,V0,_,_,reg0,_,r0,_⟩:=od0
  have lt:=reg0.isCardinal.1.transitive θ T.firstAbove δ δθ
  exact zhu_gtg_probe_nonstationary CM s hw χδ wχ regχ strχ top rχ rδ T.heights T.woodin inc T.empty T.ow nw ns
    T.first r0 lt od rm wm regm strm allbelow T.orig.ao T.pM T.rM lmV hf T.prod stage T.orig rfl real rd
    lowtr lowct T.low agree T.original cnt

/-- Form the global λ-complemented pair using actual tail windows.
Every actual stationary contradiction is performed by the theorem
above on the exact draft constructed for that probe. -/
theorem zhu_fixed_pair_from_actual_tail_windows
    {w Rold Dpoint lam m Vm HF P_low:M.Domain}
    (real:Baire_d I w Rold)(rd:M.mem Rold Vm)(inf:M.IsInfiniteCardinal I w lam)
    (wm:M.mem w m)(lm:M.mem lam m)
    (regm:M.IsRegularCardinal I m)(strm:M.IsStrongLimitCardinal I m)(rm:V_d I m Vm)
    (hf:V_d I w HF)
    (lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (cofinal:∀α,M.mem α lam→∃δ,M.mem δ lam∧M.mem α δ∧Woodin_d I δ)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (source:∀θ,M.mem θ lam→Nonempty (ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ)):
    ∃Y F T S,GroundPair Z w Rold Dpoint lam Y F T S∧
      ∀ B Q,M.CardinalLess I B lam→Cond_order_d M B Q B→QComplements (M:=M) B Q w Y F T S:=by
  apply zhu_fixed_pair_from_nonstationary_probes CM real inf cnt
  intro α al
  obtain ⟨κ,κl,ακ,wκ⟩:=cofinal α al
  obtain ⟨χ,χl,κχ,wχ⟩:=cofinal κ κl
  obtain ⟨δ,δl,χδ,wδ⟩:=cofinal χ χl
  obtain ⟨θ,θl,δθ,wθ⟩:=cofinal δ δl
  obtain ⟨wκ0,Vκ,hwκ,wκκ,regκ,strκ,rκ,_⟩:=wκ
  obtain ⟨wχ0,Vχ,hwχ,wχχ,regχ,strχ,rχ,_⟩:=wχ
  obtain ⟨wδ0,Vδ,hwδ,wδδ,regδ,strδ,rδ,_⟩:=wδ
  obtain ⟨wθ0,Vθ,hwθ,wθθ,regθ,strθ,rθ,_⟩:=wθ
  obtain ⟨tail⟩:=source θ θl
  have eqκ:=hwκ.eq_l Z.1 real.1
  have eqχ:=hwχ.eq_l Z.1 real.1
  have eqθ:=hwθ.eq_l Z.1 real.1
  have δm:=regm.isCardinal.1.transitive lam lm δ δl
  obtain ⟨s,_,_⟩:=zhu_small_probe_named_formation_with_top CM real.1 inf ακ κχ χδ δθ θl δm
    ⟨regκ.isCardinal,eqκ ▸ wκκ⟩ regδ.isCardinal
    (eqχ ▸ wχχ) regχ strχ (eqθ ▸ wθθ) regθ strθ regm strm rχ rδ rθ rm (tail.orig.s 8).property
    (fun s _ _ top _=>zhu_actual_tail_nonstationary CM real rd wm lm regm strm rm hf lowtr lowct cnt tail δθ χδ
      (eqχ ▸ wχχ) regχ strχ rχ rδ s top)
  exact ⟨s⟩

#print axioms zhu_actual_tail_nonstationary
#print axioms zhu_fixed_pair_from_actual_tail_windows
end UltimateL.RouteCol
