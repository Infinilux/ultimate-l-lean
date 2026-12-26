import UltimateL_WoodinGHStepLower

/-! A later change below the first one cannot occur at a fixed source
assignment. Even an assignment in the intermediate function space belongs
to the original space if its graph is in the original carrier. -/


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

theorem gh_step_restrict (tc : M.TransitiveSet C) (ty : M.TransitiveSet Y)
    (vc : M.mem V C) (uy : M.mem U Y) (rv : Vr_d C α V) (ru : Vr_d Y α U)
    (es : GhRelativeAssignments Z C w V E) (ds : GhRelativeAssignments Z Y w U D)
    (td : M.mem t D) (tc' : M.mem t C) : M.mem t E := by
  have fn := (ds.2 t (ty D ds.1 t td)).mp td
  apply (es.2 t tc').mpr
  refine ⟨fn.1,fn.2.1,?_⟩
  intro i iw
  obtain ⟨z,zu,iz⟩ := fn.2.2 i iw
  have zc : M.mem z C := by
    obtain ⟨p,pp,pt⟩ := iz
    exact (trans_kpair_l tc (tc t tc' p pt) pp).2
  exact ⟨z,gh_rich_rank_up Z ty tc uy vc ru rv zu zc,iz⟩

include hw map tt in
set_option maxHeartbeats 2700000 in
theorem gh_step_fresh (tb : M.TransitiveSet B) (wb : M.mem w B) (bb : Rd_entry_d B B f)
    (ty : M.TransitiveSet Y)
    (fr : GhCutFrame Z C w q x α V E) (fr' : GhCutFrame Z Y w q y α U D)
    (src : GhHoldTable Z C w V E m F c S H) (dst : GhHoldTable Z T w W P m F c' S' H')
    (rows : GhHoldTransfer Z f m F V S E W S' P)
    (step : GhStepAt Z w V U S R E D F m r u) (sr : M.mem s r)
    (later : GhStepAt Z w U W R S' D P F m s t) :
    ¬ M.mem t C ∨ GhHoldShift (M:=M) f B w V t := by
  by_cases tc : M.mem t C
  · obtain ⟨_,_,vc,rv,es⟩ := gh_hold_domain Z fr
    obtain ⟨_,_,uy,ru,ds⟩ := gh_hold_domain Z fr'
    obtain ⟨sm,td,no,yes,_⟩ := later
    have te := gh_step_restrict Z map.1 ty vc uy rv ru es ds td tc
    rcases gh_hold_shift Z hw map tt tb wb bb src dst rows sm te with fix|move
    · exact (no ((step.2.2.2.2.1 s sr t te).mp ((rows s sm t te t fix).2.mpr yes))).elim
    exact .inr move
  exact .inl tc

#print axioms gh_step_restrict
#print axioms gh_step_fresh
end UltimateL.Intro.RankMarker
