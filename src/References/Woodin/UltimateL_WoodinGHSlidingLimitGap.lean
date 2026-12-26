import UltimateL_WoodinGHSlidingHartogs
import UltimateL_WoodinGHSlidingGap

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ I x f g : M.Domain}

set_option maxHeartbeats 760000 in
/-- For the actual indexed gap, its omitted degree is a limit cardinal
of the ambient model, strictly above the SCS cut. The retained hard
configuration already asserts ambient cofinality omega. -/
theorem gh_indexed_gap_singular_limit (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ E A S U β ζ V δ, GhSlidingHard Z w R I x f g E A S U β ζ ∧
      GhSCSUniverse Z w R f g V ∧ GhUnionHeight (M:=M) V δ ∧
      M.mem w ζ ∧ M.mem δ ζ ∧ M.mem ζ β ∧ M.IsCardinal J ζ ∧
      ∀ κ, M.IsInfiniteCardinal J w κ → M.mem κ ζ →
        ∀ η, M.IsHartogsNumber J η κ → M.mem η ζ := by
  obtain ⟨E,A,S,U,β,ζ,V,δ,hard,scs,height,_,dz,_⟩ := gh_sliding_gap_cut Z gap
  have wd := (height w).mpr ⟨gh_union_omega Z gap.real gap.idx gap.ad gap.dc gap.theta scs,
    gap.real.1.isOrdinal K⟩
  obtain ⟨card,limits⟩ := gh_sliding_hard_limit Z gap.real gap.ad gap.dc gap.idx gap.xr hard
  have wz := card.1.transitive δ dz w wd
  exact ⟨E,A,S,U,β,ζ,V,δ,hard,scs,height,wz,dz,hard.2.1,card,limits⟩

#print axioms gh_indexed_gap_singular_limit
end UltimateL.Intro.RankMarker
