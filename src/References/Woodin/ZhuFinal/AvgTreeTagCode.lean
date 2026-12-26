import AvgTreeTaggedRows

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

set_predicate AvgTagCode / avgTagCode_m (p c) in M using J :=
  ⟪∃a b,kpair0_sat_l(p,a,b)∧oc_pair_sat_l(a,b,c)⟫

/-- Literal injection of the actual tag product into an ordinal, no Θ
    bound or regularity assumption and no appeal to choice. -/
theorem avg_tag_code_injection {w Γ PX:M.Domain}
    (hw:M.IsOmega w)(ord:M.IsOrdinal Γ)(px:M.IsCartesianProduct J PX w Γ):
    ∃Ω f,M.IsOrdinal Ω∧M.IsSetInjectionFromTo J f PX Ω:=by
  obtainₛ A,ar,F,ff,fr:=⟪p∈PX ↦ c| AvgTagCode(p,c)⟫ using J
  case total=>
    intro p pp
    obtain ⟨a,aw,b,bΓ,ab⟩:=(px p).mp pp
    obtain ⟨c,cc⟩:=oc_pair_exists_l J Z ((hw.isOrdinal K).mem aw) (ord.mem bΓ)
    exact ⟨c,a,b,ab,cc⟩
  case unique=>
    intro p pp c d h k
    obtain ⟨a,b,hp,cc⟩:=h
    obtain ⟨a',b',kp,dd⟩:=k
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M hp kp
    exact oc_pair_unique_l J Z cc dd
  have ao : ∀p c,Rd_entry_d p c F→M.IsOrdinal c:=by
    intro p c pc
    obtain ⟨_,a,b,h,cc⟩:=(fr p c).mp pc
    exact (oc_pair_types_l J Z cc).2.2
  obtain ⟨Λ,oΛ,bd⟩:=KPi.ordinal_bound_l (ZF.models_kpi_l Z) A
  obtain ⟨Ω,oΩ,suc⟩:=KP.ordinal_successor_l K oΛ
  have small : ∀p c,Rd_entry_d p c F→M.mem c Ω:=by
    intro p c pc
    rcases KP.ordinal_trichotomy_l K (ao p c pc) oΛ with eq|lt|gt
    · exact eq.symm▸suc.predecessor_mem
    · exact (suc c).mpr (.inl lt)
    · exact (KP.mem_irrefl_d K Λ (bd c (ff.output_mem_of_pairMember pc) Λ gt oΛ)).elim
  refine ⟨Ω,F,oΩ,⟨⟨ff.1,ff.2.1,fun p pp=>by
    obtain ⟨c,_,pc⟩:=ff.2.2 p pp
    exact ⟨c,small p c pc,pc⟩⟩,?_⟩⟩
  intro p q c pc qc
  obtain ⟨_,a,b,ab,cc⟩:=(fr p c).mp pc
  obtain ⟨_,a',b',ab',cc'⟩:=(fr q c).mp qc
  obtain ⟨rfl,rfl⟩:=oc_pair_injective_l J Z cc cc'
  exact kpair_unique_l M Z.1 ab ab'

#print axioms avg_tag_code_injection
end UltimateL.RouteCol.AvgTree
