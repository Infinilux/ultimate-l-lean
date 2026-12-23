import UltimateL_WoodinGHStepMinimum

/-! At a least change, all old witnesses already fail in the smaller
model. Reflection of the negative existential therefore forces a strict
change on the next leg unless a coordinate is moved. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

set_option maxHeartbeats 2400000 in
theorem gh_step_below (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (src : GhHoldTable Z Y w U D m F a R G)
    (dst : GhHoldTable Z T w W P m F c' S' H')
    (uw : M.MemberSubset U W) (dp : M.MemberSubset D P)
    (rm : M.mem r m) (jr : M.mem j r) (hit : Ssat_d J U R D F m j b)
    (miss : ¬ Ssat_d J W S' P F m j b) :
    ∃ s t, M.mem s r ∧ GhStepAt Z w U W R S' D P F m s t := by
  obtain ⟨wy,uy,ds,pr,sm,ev⟩ := gh_hold_contents Z src
  obtain ⟨_,_,_,_,sm',ev'⟩ := gh_hold_contents Z dst
  have bd := gh_hold_sat_mem Z pr ev (pr.2.1.1.transitive r rm j jr) hit
  exact gh_step_minimum Z (gh_move_stable Z ty ry wy uy ds) uw dp sm sm' pr ev ev'
    (pr.2.1.1.mem rm) (pr.2.1.1.transitive r rm) jr bd (fun h => miss (h.mp hit))

include hw map tt in
set_option maxHeartbeats 2700000 in
theorem gh_step_lower (tb : M.TransitiveSet B) (wb : M.mem w B) (bb : Rd_entry_d B B f)
    (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (src : GhHoldTable Z C w V E m F c S H)
    (mid : GhHoldTable Z Y w U D m F a R G)
    (dst : GhHoldTable Z T w W P m F c' S' H')
    (rows : GhHoldTransfer Z f m F V S E W S' P)
    (uw : M.MemberSubset U W) (dp : M.MemberSubset D P)
    (step : GhStepAt Z w V U S R E D F m r u) :
    GhHoldShift (M:=M) f B w V u ∨
      ∃ s t, M.mem s r ∧ GhStepAt Z w U W R S' D P F m s t := by
  obtain ⟨rm,ue,no,_,_,d,i,j,v,b,rd,op,_,jr,vu,_,up,hit,_⟩ := step
  rcases gh_hold_shift Z hw map tt tb wb bb src dst rows rm ue with uu|move
  · right
    refine gh_step_below Z ty ry mid dst uw dp rm jr hit ?_
    intro yes
    obtain ⟨_,_,_,pr,_,ev⟩ := gh_hold_contents Z src
    exact no ((ssat_exists_l J Z pr ev rd op ue).mpr
      ((gh_hold_pullback Z src dst rows rd op ue uu).mpr ⟨v,b,uw v vu,up,yes⟩))
  exact .inl move

#print axioms gh_step_below
#print axioms gh_step_lower
end UltimateL.Intro.RankMarker
