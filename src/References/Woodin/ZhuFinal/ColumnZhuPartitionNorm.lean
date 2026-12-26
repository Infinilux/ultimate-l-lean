import ColumnZhuPartitionRank
import UltimateL_WoodinGHPresentedNorm
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

/-- If the strict comparator of a long disjoint family alone is
presented, its default-zero totalization is an actual presented norm.
The omitted union of the cells need NOT have an assumed presentation. -/
theorem vp_partition_comparator_norm {w R θ δ o FA P B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (af : M.IsSetFunctionFromTo J FA δ P) (ord : M.IsOrdinal δ)
    (oδ : M.mem o δ) (empty : ∀ x,¬ M.mem x o)
    (succ : ∀ i,M.mem i δ → ∃ j,M.mem j δ ∧ M.mem i j)
    (part : ∀ x i j,VpPartitionAt FA x i → VpPartitionAt FA x j → i=j)
    (non : ∀ i,M.mem i δ → ∃ x,M.mem x R ∧ VpPartitionAt FA x i)
    (read : ∀ t x y,M.mem t R → M.mem x R → M.mem y R → GhSplit Z w t x y →
      (M.mem t B ↔ VpPartitionLt FA x y))
    (pres : GhPresented Z w R θ B) :
    GhPresentedNorm Z w R θ δ := by
  obtain ⟨k,kf,onto,kr⟩ := vp_partition_rank Z af oδ part non
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  have test : GhBinaryTest Z w R θ (VpPartitionLt (M:=M) FA) := by
    apply gh_pc_binary Z real ad dc th co
    refine ⟨B,pres,fun t tf=>?_⟩
    exact read t (l t) (r t) ((real.2 t).mpr (fn0_function_l K tf))
      ((real.2 _).mpr (fn0_function_l K (co.1.2.2 t tf)))
      ((real.2 _).mpr (fn0_function_l K (co.2.1.2.2 t tf))) (split t tf)
  have dom : GhPointclass Z w R θ (fun x=>∃ t,M.mem t R ∧ VpPartitionLt FA x t) :=
    gh_pc_ex Z real ad dc th co (body:=fun x y=>VpPartitionLt FA x y) (test co.1 co.2.1)
  have pos : GhPointclass Z w R θ (fun y=>∃ t,M.mem t R ∧ VpPartitionLt FA t y) :=
    gh_pc_ex Z real ad dc th co (body:=fun y x=>VpPartitionLt FA x y) (test co.2.1 co.1)
  have cmp := gh_pc_or Z real ad dc th (test co.1 co.2.1)
    (gh_pc_and Z real ad dc th (gh_pc_subst Z real ad dc th co.1 (gh_pc_not Z real ad dc th dom))
      (gh_pc_subst Z real ad dc th co.2.1 pos))
  obtain ⟨C,cp,ch⟩ := cmp
  refine ⟨k,C,kf,onto,cp,fun t tr x xr y yr s=>?_⟩
  have tf := fn0_of_function_l K ((real.2 t).mp tr)
  obtain ⟨eq₁,eq₂⟩ := gh_split_eq Z real.1 (split t tf) s
  refine (ch t tf).trans ?_
  change (VpPartitionLt FA (l t) (r t) ∨
    ((¬∃ u,M.mem u R ∧ VpPartitionLt FA (l t) u) ∧ ∃ u,M.mem u R ∧ VpPartitionLt FA u (r t))) ↔ _
  rw [eq₁,eq₂]
  exact (vp_partition_rank_compare Z af ord empty succ non kf kr xr yr).symm

#print axioms vp_partition_comparator_norm
end UltimateL.RouteCol

