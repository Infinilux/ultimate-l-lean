import ColumnZhuBornTailFactorReceipt
import ColumnZhuPrefixRankPreservation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M Y:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000

theorem zhu_born_prefix_inacc
    {w lam η P R μ:M.Domain}{G:M.Domain→Prop}{u:FullMap M Y}{y:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y)(hw:M.IsOmega w)
    (wm:M.mem w μ)(lm:M.mem lam μ)(reg:M.IsRegularCardinal I μ)(str:M.IsStrongLimitCardinal I μ):
    let N:=ZhuBornModel CM p
    let J:=kp_pair_l (ZF.modelsKP (ZhuBornZF CM p))
    N.IsRegularCardinal J (p.j.map μ)∧N.IsStrongLimitCardinal J (p.j.map μ):=by
  have κμ:=reg.isCardinal.1.transitive lam lm p.κ p.κl
  have κinf:M.IsInfiniteCardinal I w p.κ:=⟨p.card.1,ZF.exists_inclusionInjection Z I (p.card.1.1.transitive.memberSubset p.card.2)⟩
  exact @zhu_prefix_inacc_preservation M CM w η p.n p.C p.S p.κ μ hw wm κμ κinf reg str
    p.stage.stage p.nw p.bound (fun q=>M.mem q p.C∧G q) p.g p.j p.ground

#print axioms zhu_born_prefix_inacc
end UltimateL.RouteCol
