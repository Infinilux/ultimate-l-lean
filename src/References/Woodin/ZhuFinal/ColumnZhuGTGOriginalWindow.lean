import ColumnZhuGTGCapturedTop
import UBEffectiveQSourceDeck
import ColumnZhuRpRelativeJoin
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 14000000
set_option maxRecDepth 7000

/-- Exact fixed source packet in the old original high rank.
The last extra field is the fixed outer continuation packet.
Only low HC objects are required to be literal under the two
collapses; the alphabet and all actual high tree data may move. -/
structure ZhuGTGOriginalWindow {w η D:M.Domain}(dn:Nonempty {x // M.mem x D})
    (DZ:(rt_model_l D dn).Models ZF) where
  a:Fin 18→(rt_model_l D dn).Domain
  s:Fin 9→(rt_model_l D dn).Domain
  wo:M.mem w D
  ao:M.mem η D
  wEq:(a 0).val=w
  deck:Rt_tuple_d a (s 0)
  packet:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7)
  outer:KPair_d (rt_model_l D dn) (s 8) ⟨η,ao⟩ (s 0)
  cert:ZhuGTGCertLaw DZ (s 1) (a 0) (s 2) (s 3) (s 4) (s 5) (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13)
  top:ZhuGTGSourceTop DZ ⟨w,wo⟩ ⟨η,ao⟩ (s 7)

end UltimateL.RouteCol
