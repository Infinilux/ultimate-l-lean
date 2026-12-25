import UltimateL_WoodinGHSlidingWide
import UltimateL_WoodinGHSlidingSplitBlocks
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


include Z in
set_option maxHeartbeats 1800000 in
/-- The sharp equality case β=ζ·ω is impossible for every frame
with at least three ordinal steps above the internal omega. -/
theorem gh_sliding_wide_blocks
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X L)
    (wτ : M.mem w τ) (τξ : M.mem τ ξ) (ξα : M.mem ξ α)
    (mul : M.IsOrdinalMultiplication J β ζ w) : False := by
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have hard' := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩,zb,_⟩ := hard'
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  have frame' := frame
  obtain ⟨_,_,_,_,_,_,_,_,xu,_⟩ := frame'
  obtain ⟨h,D,hb,zh,_,jd,all⟩ := gh_sliding_upper Z tr lim lev ht cross zb [X] (by simp [xu])
  obtain ⟨G,F,gu,fu,gf,ff,pair⟩ :=
    gh_sliding_split_blocks Z real.1 tr lev su ready wz zb hb mul
  exact gh_sliding_wide_obstruction Z real idx xr hard frame wτ τξ ξα hb ⟨ζ,zh⟩ jd
    (all X (by simp)) gu fu gf ff pair

#print axioms gh_sliding_wide_blocks
end UltimateL.Intro.RankMarker
