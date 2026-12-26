import ColumnZhuEveryBornPrefix
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M Y:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

theorem zhu_born_prefix_rank_reads
    {w lam η P R Rold Dpoint B F T S μ Vm a0 α:M.Domain}
    (global:GroundPair Z w Rold Dpoint lam B F T S)
    (comp:∀ C L,M.CardinalLess I C lam→Cond_order_d M C L C→QComplements (M:=M) C L w B F T S)
    (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃h:Nat→M.Domain,Function.Surjective h)
    {G:M.Domain→Prop}(u:FullMap M Y){y:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y)
    (fn:M.IsSetFunction I η)
    (s0:ZhuNonstationaryProbe CM zhuStableContinuationFormula zhuStableContinuationFormula_closed w Dpoint lam α)
    (h:ZhuProbeHighData CM s0 Vm a0)(sameκ:s0.κ=p.κ)
    (wm:M.mem w μ)(reg:M.IsRegularCardinal I μ)(str:M.IsStrongLimitCardinal I μ)(rank:V_d I μ Vm):
    let _N:=extension_l M Z p.C p.S p.C (fun q=>M.mem q p.C∧G q)
    let NZ:=preserves_zf_l (p.stage.stage.order_l Z) Z p.g
    let K:=kp_pair_l (ZF.modelsKP NZ)
    (Tp_projection_d K (p.j.map w) (p.j.map w) (p.j.map B) (p.j.map F) (p.j.map T) p.x→
      Nonempty (ZhuRankQueryRead NZ (p.j.map μ) (p.j.map w) (p.j.map a0) p.x true))∧
    (Tp_projection_d K (p.j.map w) (p.j.map w) (p.j.map B) (p.j.map F) (p.j.map S) p.x→
      Nonempty (ZhuRankQueryRead NZ (p.j.map μ) (p.j.map w) (p.j.map a0) p.x false)):=
  zhu_prefix_rank_query CM global comp inf cnt s0 h sameκ wm reg str rank p.stage.stage p.iw p.nw p.succ fn p.last p.bound p.g p.j p.ground p.xr

#print axioms zhu_born_prefix_rank_reads
end UltimateL.RouteCol
