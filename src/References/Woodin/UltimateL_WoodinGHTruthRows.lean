import UltimateL_WoodinGHTruthExit

/-! The complete truth-guided relation is invariant under agreement on
the old environments. This comparison only changes the second evaluator.
It says nothing about reusing a new witness in another carrier. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w U R D V S E m F k g r u l h v b c a G H : M.Domain}

variable {W Y P : M.Domain}

/-- Agreement on every instruction, at the literal old assignment. -/
set_predicate GhTruthRows / ghTruthRows_m (D V S E W Y P F m) in M using J :=
  ⟪∀ r ∈ m, ∀ u ∈ D, Ssat_d(V,S,E,F,m,r,u) ↔ Ssat_d(W,Y,P,F,m,r,u)⟫

theorem gh_truth_edge_iff (rows : GhTruthRows Z D V S E W Y P F m) :
    GhTruthEdge Z w U R D V S E F m r u l h ↔
    GhTruthEdge Z w U R D W Y P F m r u l h := by
  unfold GhTruthEdge
  refine and_congr_right fun rm => and_congr_right fun ud =>
    and_congr_right fun lm => and_congr_right fun _ => and_congr_right fun hd => ?_
  simp only [GhRowSplit,rows r rm u ud,rows l lm h hd]

theorem gh_truth_reach_iff (rows : GhTruthRows Z D V S E W Y P F m) :
    GhTruthReach Z w U R D V S E F m k g r u ↔
    GhTruthReach Z w U R D W Y P F m k g r u := by
  unfold GhTruthReach
  refine and_congr_right fun km => and_congr_right fun gd => and_congr ?_ ?_
  · unfold GhRowSplit
    rw [rows k km g gd]
  refine and_congr_right fun rm => and_congr_right fun ud => ?_
  simp only [GhRowSplit,rows r rm u ud,gh_truth_edge_iff Z rows]

end UltimateL.Intro.RankMarker
