import UltimateL_WoodinWadgeAD
import UltimateL_WoodinGHExactClock

/-! Use the concrete even and odd clocks of the comparison game.
The ordinary Turns interface does not record the relative order of
the two clocks, which is needed for a strict one-coordinate delay. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
open UltimateL.Intro.Category UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 700000 in
theorem gh_ordered_turns {w : M.Domain} (hw : M.IsOmega w) :
    ∃ L H, Turns Z w L H ∧ ∀ i j a b, Rd_entry_d (M := M) i a L →
      Rd_entry_d (M := M) j b H → M.mem b a → M.mem j i := by
  obtain ⟨L,H,c⟩ := gh_clock_exists Z hw
  refine ⟨L,H,c.turns,?_⟩
  intro i j a b ia jb ba
  obtain ⟨t,at',_⟩ := hw.1.2 a (c.turns.left.1.output_mem_of_pairMember ia)
  exact c.right_prefix Z at' ia jb ((at' b).mpr (.inl ba))

#print axioms gh_ordered_turns
end UltimateL.Intro.RankMarker
