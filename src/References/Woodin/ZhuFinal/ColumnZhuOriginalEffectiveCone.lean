import ColumnZhuOriginalGoodSource
import UBEffectiveZhuMeasure
import UBEffectivePointedInput
import ColumnZhuClassSystem
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

/-- The actual effective positive generic meets the actual cone from
the original maximal-source augmentation. No blanket determinacy or
new selected representative is used. -/
theorem zhu_actual_original_cone_large {w R θ z D b C μ P L H₀:M.Domain}{H:E.Domain}
    (data:ZhuOriginalGoodData Z w R θ z)
    (base:ZhuClassBase Z e w R data.S' D b C μ P L z H)
    (bRead:∀x d,Rd_entry_d x d b↔M.mem x R∧VpRudDegree w R H₀ x d)
    (cRead:∀d q,Rd_entry_d d q C↔M.mem d D∧M.mem q D∧M.MemberSubset d q)
    (low:∀y,M.mem y R→RelLe z H₀ y):
    GroundLarge (fun p=>E.mem (e.map p) H) (fun y=>∀r,M.mem r R→(RelLe data.S' r y↔RelLe data.S r y)):=by
  obtain ⟨d,dd,cd⟩:=base.data.map.2.2 data.cone data.coneReal
  obtain ⟨p,pg,cone⟩:=zhu_generic_hits_cone Z base.data dd base.pc base.order base.gen
  refine ⟨p,pg,?_⟩
  intro y yp
  have yr:=((base.pc p).mp (base.gen.proper p pg).1).1 y yp
  obtain ⟨q,qd,yq,dq⟩:=cone y yp
  have le:VpRudLe w H₀ data.cone y:=
    (eff_degree_subset Z base.real.1 data.coneReal ((bRead _ _).mp cd).2 ((bRead _ _).mp yq).2).mp
      ((cRead _ _).mp dq).2.2
  have rel:RelLe z data.cone y:=eff_low Z base.real.1 (low y yr) le
  -- Recover the actual literal original cone from the source data.
  exact data.sameCone y yr rel

#print axioms zhu_actual_original_cone_large
end UltimateL.RouteCol
