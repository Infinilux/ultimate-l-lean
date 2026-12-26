import UltimateL_WoodinGHHoldImage

/-! Keep the witness and its updated assignment visible at a fixed signed state. -/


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

set_option maxHeartbeats 3600000 in
set_predicate GhHoldBody / ghHoldBody_m (w U V S D E m F k g r u v b) in M using J, Z, Z.1 :=
  ⟪r ∈ m ∧ u ∈ D ∧ ghNegReach_sat_l(w,U,F,k,g,r,u) ∧ ∃ d i j,
    rd_entry0_sat_l(r,d,F) ∧ gh_ex_edge_read(d,i,j) ∧ i ∈ w ∧ j ∈ r ∧
    v ∈ V ∧ ¬v ∈ U ∧ Senv_update_d(u,i,v,b) ∧ Ssat_d(V,S,E,F,m,j,b) ∧
    ∀ z ∈ U, ∀ b', Senv_update_d(u,i,z,b') → ¬Ssat_d(V,S,E,F,m,j,b')⟫

set_option maxHeartbeats 4000000 in
set_predicate GhHoldAt / ghHoldAt_m (w q x α U V D E r u v b) in M using J, Z, Z.1 :=
  ⟪∃ m F k g c c' R S G H, GhExitTape(w,q,x,α,U,m,F,k,g) ∧
    Smem_d(c,U,R) ∧ Smem_d(c',V,S) ∧ Seval_d(U,R,D,F,m,G) ∧ Seval_d(V,S,E,F,m,H) ∧
    Ssat_d(U,R,D,F,m,k,g) ∧ ¬Ssat_d(V,S,E,F,m,k,g) ∧ GhHoldBody(w,U,V,S,D,E,m,F,k,g,r,u,v,b)⟫

theorem gh_hold_pick (exit : GhExitAt Z w q x α U V D E r u) :
    ∃ v b, GhHoldAt Z w q x α U V D E r u v b := by
  obtain ⟨m,F,k,g,c,c',R,S,G,H,tape,sm,sn,ev,ev',yes,no,rm,ud,reach,d,i,j,v,b,h⟩ := exit
  exact ⟨v,b,m,F,k,g,c,c',R,S,G,H,tape,sm,sn,ev,ev',yes,no,rm,ud,reach,d,i,j,h⟩

theorem gh_hold_exit (atV : GhHoldAt Z w q x α U V D E r u v b) :
    GhExitAt Z w q x α U V D E r u ∧ M.mem v V ∧ ¬ M.mem v U := by
  obtain ⟨m,F,k,g,c,c',R,S,G,H,tape,sm,sn,ev,ev',yes,no,rm,ud,reach,d,i,j,h⟩ := atV
  exact ⟨⟨m,F,k,g,c,c',R,S,G,H,tape,sm,sn,ev,ev',yes,no,rm,ud,reach,d,i,j,v,b,h⟩,
    h.2.2.2.2.1,h.2.2.2.2.2.1⟩

#print axioms gh_hold_pick
#print axioms gh_hold_exit
end UltimateL.Intro.RankMarker
