import ColumnZhuNonmaximalCodeUnion
import UltimateL_WoodinGHTemplateTests
import UltimateL_WoodinGHPointPairs
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

set_predicate VpPartitionAt / vpPartitionAt_m (FA x i) in M :=
  ⟪∃ A,rd_entry0_sat_l(i,A,FA) ∧ x ∈ A⟫
set_predicate VpPartitionLt / vpPartitionLt_m (FA x y) in M :=
  ⟪∃ i j,VpPartitionAt(FA,x,i) ∧ VpPartitionAt(FA,y,j) ∧ i ∈ j⟫

include Z in
theorem vp_partition_rank {R δ o FA P : M.Domain} (af : M.IsSetFunctionFromTo J FA δ P)
    (oδ : M.mem o δ)
    (part : ∀ x i j,VpPartitionAt FA x i → VpPartitionAt FA x j → i=j)
    (non : ∀ i,M.mem i δ → ∃ x,M.mem x R ∧ VpPartitionAt FA x i) :
    ∃ k,M.IsSetFunctionFromTo J k R δ ∧ M.IsSetSurjectiveOnto J k R δ ∧
      ∀ x i,Rd_entry_d x i k ↔ M.mem x R ∧
        (VpPartitionAt FA x i ∨ ((¬ ∃ j,VpPartitionAt FA x j) ∧ i=o)) := by
  obtainₛ (point) k,kf,kr := ⟪x ∈ R ↦ i ∈ δ |
    VpPartitionAt(FA,x,i) ∨ ((¬ ∃ j,VpPartitionAt(FA,x,j)) ∧ i=o)⟫ using J
  case value =>
    intro x xr
    by_cases h : ∃ i,VpPartitionAt FA x i
    · obtain ⟨i,A,ia,xa⟩ := h
      refine ⟨i,af.input_mem_of_pairMember ia,.inl ⟨A,ia,xa⟩,?_⟩
      intro j hj
      rcases hj with h'|⟨no,_⟩
      · exact part x i j ⟨A,ia,xa⟩ h'
      · exact (no ⟨i,A,ia,xa⟩).elim
    · refine ⟨o,oδ,.inr ⟨h,rfl⟩,?_⟩
      intro j hj
      rcases hj with hit|⟨_,eq⟩
      · exact (h ⟨j,hit⟩).elim
      · exact eq.symm
  refine ⟨k,kf,fun i ii=>?_,kr⟩
  obtain ⟨x,xr,xi⟩ := non i ii
  exact ⟨x,xr,(kr x i).mpr ⟨xr,.inl xi⟩⟩

include Z in
theorem vp_partition_rank_compare {R δ o FA P k : M.Domain}
    (af : M.IsSetFunctionFromTo J FA δ P) (ok : M.IsOrdinal δ)
    (empty : ∀ x,¬ M.mem x o)
    (succ : ∀ i,M.mem i δ → ∃ j,M.mem j δ ∧ M.mem i j)
    (non : ∀ i,M.mem i δ → ∃ x,M.mem x R ∧ VpPartitionAt FA x i)
    (kf : M.IsSetFunctionFromTo J k R δ)
    (kr : ∀ x i,Rd_entry_d x i k ↔ M.mem x R ∧
        (VpPartitionAt FA x i ∨ ((¬ ∃ j,VpPartitionAt FA x j) ∧ i=o)))
    {x y : M.Domain} (xr : M.mem x R) (yr : M.mem y R) :
    GhRankLt δ k x y ↔ VpPartitionLt FA x y ∨
      ((¬ ∃ t,M.mem t R ∧ VpPartitionLt FA x t) ∧ ∃ t,M.mem t R ∧ VpPartitionLt FA t y) := by
  obtain ⟨a,aδ,xa⟩ := kf.2.2 x xr
  obtain ⟨b,bδ,yb⟩ := kf.2.2 y yr
  have read p i (pr : M.mem p R) (h : VpPartitionAt FA p i) := (kr p i).mpr ⟨pr,.inl h⟩
  have cmp : GhRankLt δ k x y ↔ M.mem a b := by
    constructor
    · rintro ⟨u,uδ,xu,v,vδ,yv,uv⟩
      exact kf.1.2 y v b yv yb ▸ kf.1.2 x u a xu xa ▸ uv
    · exact fun ab=>⟨a,aδ,xa,b,bδ,yb,ab⟩
  have dom : (∃ t,M.mem t R ∧ VpPartitionLt FA x t) ↔ ∃ i,VpPartitionAt FA x i := by
    constructor
    · rintro ⟨t,tr,i,j,xi,tj,ij⟩
      exact ⟨i,xi⟩
    · rintro ⟨i,A,ia,xA⟩
      obtain ⟨j,jδ,ij⟩ := succ i (af.input_mem_of_pairMember ia)
      obtain ⟨t,tr,tj⟩ := non j jδ
      exact ⟨t,tr,i,j,⟨A,ia,xA⟩,tj,ij⟩
  have positive : (∃ t,M.mem t R ∧ VpPartitionLt FA t y) ↔ M.mem o b := by
    constructor
    · rintro ⟨t,tr,i,j,⟨A,ia,tA⟩,yj,ij⟩
      have jb := kf.1.2 y j b (read y j yr yj) yb
      have iδ := af.input_mem_of_pairMember ia
      subst j
      rcases KP.ordinal_trichotomy_l K (Structure.IsOrdinal.of_no_members empty) (ok.mem iδ) with eq|oi|io
      · exact eq.symm ▸ ij
      · exact (ok.mem bδ).transitive i ij o oi
      · exact (empty i io).elim
    · intro ob
      rcases ((kr y b).mp yb).2 with h|⟨_,eq⟩
      · obtain ⟨t,tr,to⟩ := non o (ok.transitive b bδ o ob)
        exact ⟨t,tr,o,b,to,h,ob⟩
      · exact (empty b (eq.symm ▸ ob)).elim
  refine cmp.trans ⟨?_,?_⟩
  · intro ab
    rcases ((kr x a).mp xa).2 with h|⟨no,eq⟩
    · rcases ((kr y b).mp yb).2 with h'|⟨_,eq'⟩
      · exact .inl ⟨a,b,h,h',ab⟩
      · exact (empty a (eq' ▸ ab)).elim
    · exact .inr ⟨fun h=>no (dom.mp h),positive.mpr (eq ▸ ab)⟩
  · rintro (⟨i,j,xi,yj,ij⟩|⟨nodom,pos⟩)
    · exact kf.1.2 y j b (read y j yr yj) yb ▸ kf.1.2 x i a (read x i xr xi) xa ▸ ij
    · have ao : a=o := ((kr x a).mp xa).2.elim (fun h=>(nodom (dom.mpr ⟨a,h⟩)).elim) And.right
      exact ao.symm ▸ positive.mp pos

#print axioms vp_partition_rank
#print axioms vp_partition_rank_compare
end UltimateL.RouteCol

