import ColumnLCFDTupleCode
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
section
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate LCCoordAnchor / lcCoordAnchor_m (D H len f a i B) in M using C,Z,I,Z.1 :=
  ⟪∀j,j∈B↔j∈len∧∃e c U F α,LCAt(H,j,e,c,U)∧LCTupleRank(D,c,f,F)∧rd_entry0_sat_l(i,α,a)∧rd_entry0_sat_l(i,α,F)⟫

theorem coord_anchor_exists (D H len f a i:M.Domain):∃B,LCCoordAnchor C D H len f a i B:=by
  obtainₛ B,br:=⟪j∈len | ∃e c U F α,LCAt(H,j,e,c,U)∧LCTupleRank(D,c,f,F)∧rd_entry0_sat_l(i,α,a)∧rd_entry0_sat_l(i,α,F)⟫
  exact ⟨B,br⟩

include C in
theorem coord_anchor_read {φ:UnarySchema 3} {Pack θ R w Ar J D f a i B j:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (jj:M.mem j T.len)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j)
    (read:LCCoordAnchor C D T.H T.len f a i B):
    M.mem j B↔∃F α,LCTupleRank C D s.c f F∧Rd_entry_d i α a∧Rd_entry_d i α F:=by
  refine (read j).trans ⟨?_,fun ⟨F,α,rank,ia,iF⟩=>⟨jj,s.e,s.c,s.U,F,α,s.at',rank,ia,iF⟩⟩
  rintro ⟨_,e,c,U,F,α,at',rank,ia,iF⟩
  obtain ⟨_,rfl,_⟩:=stamped_at_unique C T.hf.1 at' s.at'
  exact ⟨F,α,rank,ia,iF⟩
end

#print axioms coord_anchor_read
end UltimateL.RouteCol.LCFD
