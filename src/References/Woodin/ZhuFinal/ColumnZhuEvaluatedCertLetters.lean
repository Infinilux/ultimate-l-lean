import ColumnZhuEvaluatedMapFn
import ColumnZhuGlobalCertPush
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4500000

/-- An actual map of the two collapsed models fixes the natural
coordinate and is exactly the desired coordinatewise lift on letters. -/
theorem zhu_evaluated_map_coord {w η C₀ A j a a' Y Y' f e:M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C₀ A Φ}(map:ZhuEvaluatedMap CM S j)
    (hw:M.IsOmega w)(pair:M.IsCartesianProduct I Y w a)
    (yy:Rd_entry_d Y Y' j)
    (ci:CoordInj Z w a a' Y Y' f e)
    (read:∀u v,Rd_entry_d u v f→Rd_entry_d u v j)
    {p q:M.Domain}(pq:Rd_entry_d p q e):Rd_entry_d p q j:=by
  obtain ⟨pY,qY,n,b,c,pnb,qnc,bc⟩:=(ci.graph p q).mp pq
  obtain ⟨n',nw,b',ba,nb⟩:=(pair p).mp pY
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pnb nb
  have pW:=S.W0tr Y (map.inj.1.input_mem_of_pairMember yy) p pY
  obtain ⟨q',_,pq'⟩:=map.inj.1.2.2 p pW
  have qpair:KPair_d M q' n c:=(zhu_evaluated_map_pair CM map hw pq'
    (zhu_evaluated_map_natural CM map hw nw) (read b c bc)).mp pnb
  exact kpair_unique_l M Z.1 qpair qnc▸pq'

theorem zhu_evaluated_cert_letters {w η C₀ A j Λ P Q C cr cd Λ' P' Q' C' f ep eq ec:M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C₀ A Φ}(map:ZhuEvaluatedMap CM S j)
    (hw:M.IsOmega w)(old:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (lift:ZhuCertLift Z w Λ P Q C Λ' P' Q' C' f ep eq ec)
    (pp:Rd_entry_d P P' j)(qq:Rd_entry_d Q Q' j)(cc:Rd_entry_d C C' j)
    (read:∀u v,Rd_entry_d u v f→Rd_entry_d u v j)
    {p q:M.Domain}(pq:Rd_entry_d p q ec):Rd_entry_d p q j:=by
  have pRead u v (uv:Rd_entry_d u v ep):Rd_entry_d u v j:=
    zhu_evaluated_map_coord CM map hw old.pairP pp lift.p read uv
  have qRead u v (uv:Rd_entry_d u v eq):Rd_entry_d u v j:=
    zhu_evaluated_map_coord CM map hw old.pairQ qq lift.q pRead uv
  exact zhu_evaluated_map_coord CM map hw old.pairC cc lift.c qRead pq

#print axioms zhu_evaluated_map_coord
#print axioms zhu_evaluated_cert_letters
end UltimateL.RouteCol
