import UltimateL_WoodinGHStepStart

/-! The two alternatives on each leg are explicit, including the
location of the assignment at a strictly earlier opcode. -/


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

include hw map rc tt rt in
set_option maxHeartbeats 3500000 in
theorem gh_step_leg
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (bb : Rd_entry_d B B f)
    (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (yt : M.MemberSubset Y T)
    (base : GhCutFrame Z B w q x' α X A)
    (first : GhCutFrame Z C w q x α V E) (second : GhCutFrame Z Y w q y α U D)
    (third : GhCutFrame Z T w q z α W P)
    (src : GhHoldTable Z C w V E m F c S H)
    (mid : GhHoldTable Z Y w U D m F a R G) (dst : GhHoldTable Z T w W P m F c' S' H')
    (step : GhStepAt Z w V U S R E D F m r u) :
    GhHoldShift (M:=M) f B w V u ∨ ∃ s t,
      M.mem s r ∧ GhStepAt Z w U W R S' D P F m s t ∧
      (¬ M.mem t C ∨ GhHoldShift (M:=M) f B w V t) := by
  have wb := (gh_hold_domain Z base).1
  have vw := gh_hold_levels Z hw map rc tt rt base first third
  have rows := gh_hold_transfer Z hw map rc tt rt tb rb wb src dst vw
  obtain ⟨uw,dp,_⟩ := gh_hold_nested Z ty ry tt yt second third
  rcases gh_step_lower Z hw map tt tb wb bb ty ry src mid dst rows uw dp step with moved|⟨s,t,sr,h⟩
  · exact .inl moved
  exact .inr ⟨s,t,sr,h,gh_step_fresh Z hw map tt tb wb bb ty first second src dst rows step sr h⟩

#print axioms gh_step_leg
end UltimateL.Intro.RankMarker
