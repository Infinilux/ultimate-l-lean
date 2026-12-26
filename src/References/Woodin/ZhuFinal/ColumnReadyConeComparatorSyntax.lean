import ColumnReadyHCPool
import UBRelativeOrdinalOrder
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}}
set_option maxHeartbeats 1300000

set_predicate VpConeRaw / vp_cone_raw_m (L p x v) in M :=
  ⟪∃z∈L,rd_triple0_sat_l(z,p,x,v)⟫
theorem vp_cone_raw_delta {n} (L p x v : Term n) : (vp_cone_raw_m L p x v).IsDelta0 :=
  .existsMem _ (rd_triple0_delta_l ..)

set_predicate VpConeValid / vp_cone_valid_m (R A B L p) in M :=
  ⟪∃c∈R,
    (∀x∈R,rd_entry0_sat_l(c,x,A)→∃v∈B,VpConeRaw(L,p,x,v))∧
    (∀x∈R,∀y∈R,rd_entry0_sat_l(c,x,A)→rd_entry0_sat_l(c,y,A)→
      rd_entry0_sat_l(x,y,A)→rd_entry0_sat_l(y,x,A)→
      ∀v∈B,∀t∈B,VpConeRaw(L,p,x,v)→VpConeRaw(L,p,y,t)→GhEqual(v,t))⟫
theorem vp_cone_valid_delta {n} (R A B L p : Term n) : (vp_cone_valid_m R A B L p).IsDelta0 :=
  .existsMem _ (.conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (vp_cone_raw_delta ..))))
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
        (.forallMem _ (.forallMem _ (.imp (vp_cone_raw_delta ..) (.imp (vp_cone_raw_delta ..) (.atom ..))))))))))))

set_predicate VpConeValue / vp_cone_value_m (R A B L o p x v) in M :=
  ⟪v∈B∧((VpConeValid(R,A,B,L,p)∧VpConeRaw(L,p,x,v))∨(¬VpConeValid(R,A,B,L,p)∧GhEqual(v,o)))⟫
theorem vp_cone_value_delta {n} (R A B L o p x v : Term n) : (vp_cone_value_m R A B L o p x v).IsDelta0 :=
  .conj (.mem ..) (.disj (.conj (vp_cone_valid_delta ..) (vp_cone_raw_delta ..))
    (.conj (.neg (vp_cone_valid_delta ..)) (.atom ..)))

set_predicate VpConeCompare / vp_cone_compare_m (R A B L o p q) in M :=
  ⟪∃c∈R,∀x∈R,rd_entry0_sat_l(c,x,A)→∃v∈B,∃t∈B,
    VpConeValue(R,A,B,L,o,p,x,v)∧VpConeValue(R,A,B,L,o,q,x,t)∧v∈t⟫
theorem vp_cone_compare_delta {n} (R A B L o p q : Term n) :
    (vp_cone_compare_m R A B L o p q).IsDelta0 :=
  .existsMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (vp_cone_value_delta ..) (.conj (vp_cone_value_delta ..) (.mem ..)))))))

set_predicate VpConeRep / vp_cone_rep_m (R S A B L o p g) in M :=
  ⟪∃c∈R,∀x∈R,rd_entry0_sat_l(c,x,A)→∀d,RelDegree(R,S,x,d)→
    ∃v∈B,VpConeValue(R,A,B,L,o,p,x,v)∧rd_entry0_sat_l(d,v,g)⟫

end UltimateL.RouteCol

