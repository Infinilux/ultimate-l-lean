import ColumnDirectCCConstant
import ColumnFactorConstCompare
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem vp_direct_constant_section {D F V X s:M.Domain}
    (sv:M.mem s V) (secs:RelSectionSet D F V X)
    (all:∀d C,Rd_entry_d d C F→M.mem s C):
    ∃f,M.mem f X∧FactorConst D s f := by
  obtain ⟨f,ff,fr⟩:=fn0_constant_l K (A:=D) sv
  refine ⟨f,(secs f).mpr ⟨ff,fun d C v dC dv=>((fr d v).mp dv).2.symm ▸ all d C dC⟩,?_⟩
  intro d v
  exact (fr d v).trans (and_congr_right fun _=>⟨fun eq=>fun _=>eq ▸ Iff.rfl,fun h=>Z.1.eq_of_same_members v s h⟩)

include Z in
theorem vp_direct_member_const {D U X Q h B f g z b c:M.Domain}
    (read:VpDirectRead U X Q h B) (ff:VpDirectValue Q h f b) (gg:VpDirectValue Q h g c)
    (const:FactorConst D z g) (sub:∀p,M.mem p U→M.MemberSubset p D):
    M.mem b c↔GroundLarge (M.mem · U) (fun d=>∃y,Rd_entry_d d y f∧M.mem y z) := by
  refine (read.mem_read f g b c ff gg).symm.trans (large_truth_congr sub ?_)
  intro d dd
  constructor
  · rintro ⟨y,z',dy,dz,yz⟩
    exact ⟨y,dy,((factor_const_read Z const d z').mp dz).2 ▸ yz⟩
  · rintro ⟨y,dy,yz⟩
    exact ⟨y,z,dy,(factor_const_read Z const d z).mpr ⟨dd,rfl⟩,yz⟩

include Z in
theorem vp_direct_equal_const {D U X Q h B f g z b c:M.Domain}
    (read:VpDirectRead U X Q h B) (ff:VpDirectValue Q h f b) (gg:VpDirectValue Q h g c)
    (const:FactorConst D z g) (sub:∀p,M.mem p U→M.MemberSubset p D):
    b=c↔GroundLarge (M.mem · U) (fun d=>Rd_entry_d d z f) := by
  refine (read.eq_read f g b c ff gg).symm.trans (large_truth_congr sub ?_)
  intro d dd
  constructor
  · rintro ⟨y,dy,dz⟩
    exact ((factor_const_read Z const d y).mp dz).2 ▸ dy
  · intro dz
    exact ⟨z,dz,(factor_const_read Z const d z).mpr ⟨dd,rfl⟩⟩

#print axioms vp_direct_constant_section
#print axioms vp_direct_member_const
#print axioms vp_direct_equal_const
end UltimateL.RouteCol

