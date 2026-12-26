import UltimateL_WoodinGHStepFresh

/-! The decoded real's own agreement failure starts a descent without
any choice of an external program or assignment. -/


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

include hw rc in
set_option maxHeartbeats 3400000 in
theorem gh_step_start (tc : M.TransitiveSet C) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cy : M.MemberSubset C Y)
    (first : GhCutFrame Z C w q x α V E) (second : GhCutFrame Z Y w q y α U D)
    (exit : GhExitAt Z w q x α V U E D i h) :
    ∃ m F k g c S H a R G r u,
      GhExitTape Z w q x α V m F k g ∧
      GhHoldTable Z C w V E m F c S H ∧ GhHoldTable Z Y w U D m F a R G ∧
      Ssat_d J V S E F m k g ∧ ¬ Ssat_d J U R D F m k g ∧
      GhStepAt Z w V U S R E D F m r u := by
  obtain ⟨m,F,k,g,c,a,S,R,_,_,tape,sm,sn,_,_,yes,no,_⟩ := exit
  obtain ⟨c₀,S₀,H,src⟩ := gh_hold_table Z hw tc rc first tape
  obtain ⟨a₀,R₀,G,mid⟩ := gh_hold_table Z hw ty ry second tape
  obtain ⟨_,_,_,pr,sm₀,ev⟩ := gh_hold_contents Z src
  obtain ⟨_,_,_,_,sn₀,ev'⟩ := gh_hold_contents Z mid
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sm sm₀
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sn sn₀
  obtain ⟨vu,ed,stable,_⟩ := gh_hold_nested Z tc rc ty cy first second
  have km : M.mem k m := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,syn⟩ := tape
    exact syn.2.2
  obtain ⟨r,u,_,gain⟩ := gh_step_minimum Z stable vu ed sm sn pr ev ev'
    pr.2.1.1 (fun _ => id) km (gh_hold_sat_mem Z pr ev km yes) (fun h => no (h.mp yes))
  exact ⟨m,F,k,g,c,S,H,a,R,G,r,u,tape,src,mid,yes,no,gain⟩

#print axioms gh_step_start
end UltimateL.Intro.RankMarker
