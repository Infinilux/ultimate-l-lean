import ColumnVpCanonicalChallenge
import UBPointedPosetAbsolute
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate VpStrategicPrestrategy / vpStrategicPrestrategy_m (w R T F) in M using I, Z.1 :=
  ⟪(∃V,Formula.satisfies_isFunctionFromTo_iff(F,R,V)∧
      ∀ν∈V,Formula.satisfies_isFunctionFromTo_iff(ν,T,w))∧
    ∀y y' ν ν' h n m m',rd_entry0_sat_l(y,ν,F)→rd_entry0_sat_l(y',ν',F)→n∈w→
        Formula.satisfies_isFunctionFromTo_iff(h,n,w)→TrackPrefixAgree(n,y,y')→
        rd_entry0_sat_l(h,m,ν)→rd_entry0_sat_l(h,m',ν')→m=m'⟫

variable (b : Bool) in
set_predicate VpStrategicWinner / vpStrategicWinner_m (S w R T A F) in M using Z,Z.1,I :=
  ⟪VpStrategicPrestrategy(w,R,T,F)∧
    ∀y ν,rd_entry0_sat_l(y,ν,F)→(∀x∈R,RelLe(S,x,y))→
      gm_win_sat_l[b] (w,R,T,A,ν)⟫

set_predicate VpStrategicResponse / vpStrategicResponse_m (S w R T A F) in M using Z,Z.1,I :=
  ⟪VpStrategicWinner[true] (S,w,R,T,A,F)∨
     VpStrategicWinner[false] (S,w,R,T,A,F)⟫

#check VpStrategicPrestrategy
#check VpStrategicWinner
#check VpStrategicResponse
#check vpStrategicResponse_m_freeClosed
#check trackPrefixAgree_m
#print axioms vpStrategicResponse_m_freeClosed
end UltimateL.RouteCol

