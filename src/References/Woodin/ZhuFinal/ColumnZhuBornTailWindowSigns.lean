import ColumnZhuBornPrefixTailSigns
import ColumnZhuActualTailProbe
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M Y:Structure.{0}} (CM:M.Models ZFC)(ZY:Y.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500

include ZY in
/-- Use the exact actual tail record selected for a born-real probe.
Its eighth slot alone changes, all original source fields remain
literal. The genuine residual factor reads both signs at this same
continued packet. -/
theorem zhu_born_tail_window_signs
    {w lam η P R Rold Dpoint B F T S m Vm P_low θ α:M.Domain}
    (global:GroundPair Z w Rold Dpoint lam B F T S)
    (comp:∀ C L,M.CardinalLess I C lam→Cond_order_d M C L C→QComplements (M:=M) C L w B F T S)
    (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃h:Nat→M.Domain,Function.Surjective h)
    {G:M.Domain→Prop}(u:FullMap M Y){y Rstar:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y)(fn:M.IsSetFunction I η)
    (wm:M.mem w m)(lm:M.mem lam m)(reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)(rank:V_d I m Vm)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (tail:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ)
    (s0:ZhuNonstationaryProbe CM zhuStableContinuationFormula zhuStableContinuationFormula_closed w Dpoint lam α)
    (h:ZhuProbeHighData CM s0 Vm (tail.orig.s 8).val)(sameκ:s0.κ=p.κ)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (ad:∀i,M.mem (a i) Vm)(sd:∀i,M.mem (s i) Vm)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))(sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (_oa:∀i,(tail.orig.a i).val=a i)
    (os:∀i:Fin 9,i.val<8→(tail.orig.s i).val=s i)
    {S0 k l n U0 B0 α0 β0:M.Domain}
    (rows:VpPairPacket Z (s 1) S0 k∧VpPairPacket Z k (s 3) l∧
      VpPairPacket Z l U0 n∧VpPairPacket Z n B0 (a 8))
    (rowD:M.mem S0 Vm∧M.mem k Vm∧M.mem l Vm∧M.mem n Vm∧M.mem U0 Vm∧M.mem B0 Vm)
    (ze:∀x,¬M.mem x (s 2))
    (pins:EffQLowPins (s 2) (a 1) (a 2) α0 β0)(aD:M.mem α0 Vm)(bD:M.mem β0 Vm)
    (factor:ZhuBornTailFactor CM p tail.η tail.P tail.R Rstar)
    (source:Formula.satisfies (⟨fun i=>[Rstar,u.map (s 7)].get i,fun _=>Rstar⟩:Env Y 2) zhuGTGSourceInner):
    let NZ:=ZhuBornZF CM p
    let K:=kp_pair_l (ZF.modelsKP NZ)
    let ρ:Env Y 3:=⟨fun i=>[Rstar,u.map (s 0),y].get i,fun _=>Rstar⟩
    (Tp_projection_d K (p.j.map w) (p.j.map w) (p.j.map B) (p.j.map F) (p.j.map T) p.x→Formula.satisfies ρ zhuStableInnerFormula)∧
    (Tp_projection_d K (p.j.map w) (p.j.map w) (p.j.map B) (p.j.map F) (p.j.map S) p.x→¬Formula.satisfies ρ zhuStableInnerFormula):=by
  let N:=rt_model_l Vm dn
  have tr:=v_transitive_l I rank
  let j:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a z=>⟨fun hz=>⟨⟨z,tr a.val a.property z hz⟩,hz,rfl⟩,by rintro ⟨a,h,rfl⟩;exact h⟩⟩
  let s':Fin 9→M.Domain:=fun i=>if i.val=8 then (tail.orig.s 8).val else s i
  have e0:s' 0=s 0:=rfl
  have e7:s' 7=s 7:=rfl
  have eq8:s' 8=(tail.orig.s 8).val:=rfl
  have sd' i:M.mem (s' i) Vm:=by
    by_cases hi:i.val=8
    · simpa only [s',ite_eq_left hi] using (tail.orig.s 8).property
    · simpa only [s',ite_eq_right hi] using sd i
  have sp':Rt_tuple_d (fun i:Fin 7=>s' ⟨i.val,by omega⟩) (s' 7):=by
    have eq:(fun i:Fin 7=>s' ⟨i.val,by omega⟩)=(fun i:Fin 7=>s ⟨i.val,by omega⟩):=funext fun i=>by
      have hi:i.val<7:=i.isLt
      have ne:i.val≠8:=by omega
      exact ite_eq_right ne
    rw [eq,e7];exact sp
  have outer0:KPair_d M (tail.orig.s 8).val tail.η (tail.orig.s 0).val:=image_kpair_l j.map j.full tail.orig.outer
  have outer:KPair_d M (s' 8) tail.η (s' 0):=by
    rw [eq8,e0,←os 0 (by decide)];exact outer0
  have rows':VpPairPacket Z (s' 1) S0 k∧VpPairPacket Z k (s' 3) l∧
      VpPairPacket Z l U0 n∧VpPairPacket Z n B0 (a 8):=rows
  have pins':EffQLowPins (s' 2) (a 1) (a 2) α0 β0:=pins
  exact @zhu_born_prefix_tail_signs M Y CM ZY w lam η P R Rold Dpoint B F T S m Vm tail.η lam tail.P tail.R tail.o α
    global comp inf cnt G u y Rstar p fn s0 wm lm reg str rank tail.heights tail.prod tail.empty
    tail.orig.ao (ZF.v_ordinal_mem_l I Z rank lm) tail.pM tail.rM a s' h sameκ ad sd' we dp sp' outer
    S0 k l n U0 B0 α0 β0 rows' rowD ze pins' aD bD factor source

#print axioms zhu_born_tail_window_signs
end UltimateL.RouteCol
