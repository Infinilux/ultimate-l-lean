import ColumnZhuFullRstarPairSigns
import ColumnZhuBornPrefixRankReads
import ColumnZhuBornTailFactorReceipt
import ColumnZhuCheckedBornTailSign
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
theorem zhu_born_factor_read_sign
    {w lam η P R μ Vm η' U' P' L' o:M.Domain} {b:Bool}
    (cnt:∃h:Nat→M.Domain,Function.Surjective h)
    {G:M.Domain→Prop}(u:FullMap M Y){y Rstar:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y)
    (hw:M.IsOmega w)(wm:M.mem w μ)
    (reg':(ZhuBornModel CM p).IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZhuBornZF CM p))) (p.j.map μ))
    (str':(ZhuBornModel CM p).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZhuBornZF CM p))) (p.j.map μ))(rank:V_d I μ Vm)
    (heights:M.IsSetFunctionFromTo I η' w U')(prod:Fp_product_d Z w η' P' L')
    (empty:∀a,¬M.mem a o)
    (ηD:M.mem η' Vm)(UD:M.mem U' Vm)(PD:M.mem P' Vm)(LD:M.mem L' Vm)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (read:ZhuRankQueryRead (ZhuBornZF CM p) (p.j.map μ) (p.j.map w) (p.j.map (s 8)) p.x b)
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
    let ρ:Env Y 3:=⟨fun i=>[Rstar,u.map (s 0),y].get i,fun _=>Rstar⟩
    if b then Formula.satisfies ρ zhuStableInnerFormula else ¬Formula.satisfies ρ zhuStableInnerFormula:=by
  let N:=ZhuBornModel CM p
  let NC:=ZhuBornZFC CM p
  let NZ:=ZhuBornZF CM p
  let E:=extension_l N NZ (p.j.map P') (p.j.map L') (p.j.map P') factor.H
  have xy:=factor.same_real CM ZY p
  have count:∃k:Nat→E.Domain,Function.Surjective k:=by
    obtain ⟨k,konto⟩:=cnt
    obtain ⟨l,lonto⟩:=extension_countable_l Z (B:=p.C) (R:=p.S) (z:=p.C) (G:=fun q=>M.mem q p.C∧G q) k konto
    exact extension_countable_l NZ (B:=p.j.map P') (R:=p.j.map L') (z:=p.j.map P') (G:=factor.H) l lonto
  exact @zhu_checked_born_tail_sign M N Y CM NC w μ Vm η' U' P' L' o b hw empty heights prod rank wm ηD UD PD LD
    p.j reg' str' a s p.x read ad sd we dp sp outer S0 k l n U0 B0 α0 β0 rows rowD ze pins aD bD
    factor.r factor.rp factor.H factor.gen factor.e factor.eg factor.R0 factor.rv count factor.t factor.onto
    u factor.comm Rstar y factor.rs xy source

#print axioms zhu_born_factor_read_sign
end UltimateL.RouteCol
