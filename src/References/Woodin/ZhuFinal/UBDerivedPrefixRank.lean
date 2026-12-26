import UBDerivedCommonHODHC
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (Z : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000
include Z in
/-- A bounded finite Levy prefix lies in one common limit rank
window, even if the full alphabet sequence is unbounded there. -/
theorem vp_prefix_rank {ω A n C R δ V B : W.Domain}
    (stage : Fp_prefix_d Z ω A n C R) (hw : W.IsOmega ω) (hn : W.mem n ω)
    (rank : V_d J δ V) (limit : W.IsLimitOrdinal δ) (hω : W.mem ω V) (hB : W.mem B V)
    (bound : ∀ i κ,W.mem i n→Entry_d W i κ A→W.MemberSubset κ B) : W.mem C V := by
  obtain ⟨S,rows⟩ := ZF.fseq_space_exists_l J Z hw B
  have hS := ZF.v_fseq_mem_l J Z rank limit hw hω hB rows
  obtain ⟨U,blocks⟩ := ZF.fseq_space_exists_l J Z hw S
  apply v_subset_mem_l J rank (ZF.v_fseq_mem_l J Z rank limit hw hω hS blocks)
  intro p hp
  have block := (stage.conditions p).mp hp
  refine (blocks p).mpr ⟨n,hn,block.function,block.domain,fun i hi=>?_⟩
  obtain ⟨s,is⟩ := (block.domain i).mp hi
  obtain ⟨κ,m,ia,hm,row⟩ := block.coordinates i s is
  refine ⟨s,(rows s).mpr ⟨m,hm,row.1,row.2.1,fun j hj=>?_⟩,is⟩
  obtain ⟨a,ha,ja⟩ := row.2.2 j hj
  exact ⟨a,bound i κ hi ia a ha,ja⟩

#print axioms vp_prefix_rank
end UltimateL.HODSeat.RelativeDegree.Vopenka
