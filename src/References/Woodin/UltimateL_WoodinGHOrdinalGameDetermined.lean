import UltimateL_WoodinGHOrdinalGameThread
import UltimateL_WoodinGHOrdinalGameSecond
import UltimateL_WoodinGHOrdinalGameRank

/-! Determinacy of continuous ordinal games with a two-sided Suslin
target under ZF + AD + DC. The proof constructs and solves a safety
arena, rather than taking a determinacy or partition theorem as input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ : M.Domain}

theorem gh_ordinal_scs_games_of_dc (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) :
    GhOrdinalSCSGames Z w R θ := by
  intro α alt ne H P V B F hist plays parity two cont
  obtain ⟨lift⟩ := gh_ordinal_game_lift Z real ad dc th alt two
  obtain ⟨A⟩ := gh_ordinal_arena Z real (th.1.mem alt) ne hist plays parity cont lift
  obtain ⟨G⟩ := gh_safety_solution Z A.W A.E A.oa ne
  by_cases loses : ∃ i, Rd_entry_d A.o i G.D
  · exact ⟨false,gh_ordinal_second_wins Z A G loses⟩
  · exact ⟨true,gh_ordinal_first_wins Z A G loses⟩

theorem gh_ordinal_rank_test_of_dc (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) :
    GhOrdinalRankTest Z w R θ :=
  (gh_ordinal_scs_games_iff_rank_test Z real th).mp (gh_ordinal_scs_games_of_dc Z real ad dc th)

#print axioms gh_ordinal_scs_games_of_dc
#print axioms gh_ordinal_rank_test_of_dc
end UltimateL.Intro.RankMarker
