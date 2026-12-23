import UltimateL_WoodinGHHoldCompetition

/-! Name the height, rank level, and full relative assignment space in the object formula. -/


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

set_option maxHeartbeats 4500000 in
set_predicate GhHoldFrame / ghHoldFrame_m (C w q x α V E) in M using Z, Z.1, K, J :=
  ⟪w ∈ C ∧ GhCutDecodes(C,q,x) ∧ V ∈ C ∧
    (∃ z p t, oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧ GhCutRankAt(C,α,V)) ∧
    E ∈ C ∧ ∀ h ∈ C, h ∈ E ↔ Formula.satisfies_isFunctionFromTo_iff(h,w,V)⟫

theorem gh_hold_assignments_unique (tc : M.TransitiveSet C)
    (seq : GhRelativeAssignments Z C w V E) (seq' : GhRelativeAssignments Z C w V E') :
    E = E' := by
  apply Z.1.eq_of_same_members E E'
  intro h
  exact ⟨fun he => (seq'.2 h (tc E seq.1 h he)).mpr ((seq.2 h (tc E seq.1 h he)).mp he),
    fun he => (seq.2 h (tc E' seq'.1 h he)).mpr ((seq'.2 h (tc E' seq'.1 h he)).mp he)⟩

include hw rc in
set_option maxHeartbeats 2800000 in
theorem gh_hold_frame (tc : M.TransitiveSet C) :
    GhHoldFrame Z C w q x α V E ↔ GhCutFrame Z C w q x α V E := by
  constructor
  · rintro ⟨wc,hit,vc,⟨z,p,t,pt,pq,rank⟩,sp⟩
    obtain ⟨β,W,D,frame⟩ := (gh_cut_frames Z tc rc hw wc).mp ((gh_cut_decodes tc).mp hit)
    have vw : V = W := (gh_move_domain Z tc frame).mp ⟨vc,α,z,p,t,pt,pq,rank⟩
    subst W
    obtain ⟨_,_,_,_,ds⟩ := gh_hold_domain Z frame
    obtain rfl := gh_hold_assignments_unique Z tc sp ds
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,k,_⟩ := gh_move_trace Z tc rc frame
    obtain rfl := (oc_pair_injective_l J Z pq k).1
    obtain rfl := (oc_pair_injective_l J Z pt h).1
    exact frame
  intro frame
  obtain ⟨wc,_,vc,rank,sp⟩ := gh_hold_domain Z frame
  obtain ⟨z,p,t,_,_,_,_,_,_,_,pt,pq,_⟩ := gh_move_trace Z tc rc frame
  obtain ⟨X,F,xc,fc,read⟩ := rank
  exact ⟨wc,(gh_cut_decodes tc).mpr ((gh_cut_frames Z tc rc hw wc).mpr ⟨α,V,E,frame⟩),
    vc,⟨z,p,t,pt,pq,X,xc,F,fc,read⟩,sp⟩

#print axioms gh_hold_assignments_unique
#print axioms gh_hold_frame
end UltimateL.Intro.RankMarker
