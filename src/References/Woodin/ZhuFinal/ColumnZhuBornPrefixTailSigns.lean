import ColumnZhuFullRstarPairSigns
import ColumnZhuBornPrefixRankReads
import ColumnZhuBornTailFactorReceipt
import ColumnZhuBornFactorReadSign
import ColumnZhuBornPrefixInacc
import ColumnZhuBornCheckedAgreement
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M Y:Structure.{0}} (CM:M.Models ZFC)(ZY:Y.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500

include ZY in
/-- Direct per-prefix terminal: take the actual real's native
birth, the genuine probe at its EXACT last Woodin, and the actual
residual tail isomorphism supplied by the standard slice factor.
The same literal standard real is recovered from checked pair
membership, not from a generic-dependent representative. Both global
tree signs are thereby the fixed original inner signs. -/
theorem zhu_born_prefix_tail_signs
    {w lam η P R Rold Dpoint B F T S μ Vm η' U' P' L' o α:M.Domain}
    (global:GroundPair Z w Rold Dpoint lam B F T S)
    (comp:∀ C L,M.CardinalLess I C lam→Cond_order_d M C L C→QComplements (M:=M) C L w B F T S)
    (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃h:Nat→M.Domain,Function.Surjective h)
    {G:M.Domain→Prop}(u:FullMap M Y){y Rstar:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y)
    (fn:M.IsSetFunction I η)
    (s0:ZhuNonstationaryProbe CM zhuStableContinuationFormula zhuStableContinuationFormula_closed w Dpoint lam α)
    (wm:M.mem w μ)(lm:M.mem lam μ)(reg:M.IsRegularCardinal I μ)(str:M.IsStrongLimitCardinal I μ)(rank:V_d I μ Vm)
    (heights:M.IsSetFunctionFromTo I η' w U')(prod:Fp_product_d Z w η' P' L')
    (empty:∀a,¬M.mem a o)
    (ηD:M.mem η' Vm)(UD:M.mem U' Vm)(PD:M.mem P' Vm)(LD:M.mem L' Vm)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (h:ZhuProbeHighData CM s0 Vm (s 8))(sameκ:s0.κ=p.κ)
    (ad:∀i,M.mem (a i) Vm)(sd:∀i,M.mem (s i) Vm)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))(sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (outer:KPair_d M (s 8) η' (s 0))
    {S0 k l n U0 B0 α0 β0:M.Domain}
    (rows:VpPairPacket Z (s 1) S0 k∧VpPairPacket Z k (s 3) l∧
      VpPairPacket Z l U0 n∧VpPairPacket Z n B0 (a 8))
    (rowD:M.mem S0 Vm∧M.mem k Vm∧M.mem l Vm∧M.mem n Vm∧M.mem U0 Vm∧M.mem B0 Vm)
    (ze:∀x,¬M.mem x (s 2))
    (pins:EffQLowPins (s 2) (a 1) (a 2) α0 β0)(aD:M.mem α0 Vm)(bD:M.mem β0 Vm)
    (factor:ZhuBornTailFactor CM p η' P' L' Rstar)
    (source:Formula.satisfies (⟨fun i=>[Rstar,u.map (s 7)].get i,fun _=>Rstar⟩:Env Y 2) zhuGTGSourceInner):
    let NZ:=ZhuBornZF CM p
    let K:=kp_pair_l (ZF.modelsKP NZ)
    let ρ:Env Y 3:=⟨fun i=>[Rstar,u.map (s 0),y].get i,fun _=>Rstar⟩
    (Tp_projection_d K (p.j.map w) (p.j.map w) (p.j.map B) (p.j.map F) (p.j.map T) p.x→Formula.satisfies ρ zhuStableInnerFormula)∧
    (Tp_projection_d K (p.j.map w) (p.j.map w) (p.j.map B) (p.j.map F) (p.j.map S) p.x→¬Formula.satisfies ρ zhuStableInnerFormula):=by
  have signs:=@zhu_born_prefix_rank_reads M Y CM w lam η P R Rold Dpoint B F T S μ Vm (s 8) α
    global comp inf cnt G u y p fn s0 h sameκ wm reg str rank
  obtain ⟨reg',str'⟩:=@zhu_born_prefix_inacc M Y CM w lam η P R μ G u y p global.1.1 wm lm reg str
  constructor
  · intro yes
    obtain ⟨r⟩:=signs.1 yes
    exact @zhu_born_factor_read_sign M Y CM ZY w lam η P R μ Vm η' U' P' L' o true cnt G u y Rstar p
      global.1.1 wm reg' str' rank heights prod empty ηD UD PD LD a s r ad sd we dp sp outer
      S0 k l n U0 B0 α0 β0 rows rowD ze pins aD bD factor source
  · intro no
    obtain ⟨r⟩:=signs.2 no
    exact @zhu_born_factor_read_sign M Y CM ZY w lam η P R μ Vm η' U' P' L' o false cnt G u y Rstar p
      global.1.1 wm reg' str' rank heights prod empty ηD UD PD LD a s r ad sd we dp sp outer
      S0 k l n U0 B0 α0 β0 rows rowD ze pins aD bD factor source

#print axioms zhu_born_prefix_tail_signs
end UltimateL.RouteCol
