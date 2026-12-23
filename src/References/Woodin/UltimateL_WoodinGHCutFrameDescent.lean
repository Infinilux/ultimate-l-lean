import UltimateL_WoodinGHCutFrame
import UltimateL_WoodinGHClubBridge

/-! Only the rank carrier and its assignment set need to occur below the
regular cut. All other original witnesses, including the same ordinal q, are
then reconstructed, and the resulting reading persists on a club. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

include real wk reg ar seed ju in
set_option maxHeartbeats 2300000 in
theorem gh_cut_frame_down (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (h : GhCutFrame Z Y w q x α X E) (xu : M.mem X U) (eu : M.mem E U) :
    M.mem α κ ∧ M.mem q κ ∧ GhCutFrame Z U w q x α X E ∧ GhFixedHit (M:=M) U q x := by
  obtain ⟨z,p,t,e,a,s,_,_,_,_,_,_,h,k,rank,zero,ex,sc,os,assign,loc,uniq⟩ := h
  obtain ⟨tu,ru,_,_,height⟩ := gh_cut_ready Z real wk reg ar seed ju
  have tr := seed.transitive
  have wu := ja_ordinal_subset_l P₀ tr ju.1 ju.2 w wk
  obtain ⟨ak,r⟩ := gh_cut_rank_down Z real wk reg ar seed ju ty uy rank xu
  obtain ⟨au,su,eu',xu',low,n,par⟩ := gh_cut_local_down Z real wk reg seed ju ty xu eu ex assign loc
  obtain ⟨zk,syntax'⟩ := gh_cut_syntax Z real.1 wk reg tr ju sc
  have small (i v) (iv : Rd_entry_d i v s) : M.mem v κ := by
    obtain ⟨m,_,_,_,_,ord,_⟩ := os
    exact (height v).mpr ⟨tu X xu v (par.output_mem_of_pairMember iv),
      ord.2 i ((ord.1.2.2 i).mpr ⟨v,iv⟩) v iv⟩
  obtain ⟨pk,seq⟩ := gh_cut_sequence Z real.1 wk reg tr ju small os
  obtain ⟨tk,h'⟩ := gh_cut_pair Z real.1 wk reg tr ju ak zk (gh_pair_cert_ambient Z h)
  obtain ⟨qk,k'⟩ := gh_cut_pair Z real.1 wk reg tr ju tk pk (gh_pair_cert_ambient Z k)
  have frame : GhCutFrame Z U w q x α X E :=
    ⟨z,p,t,e,a,s,wu,xu',xu,eu',au,su,h',k',r,zero,ex,syntax',seq,
      gh_assignments_restrict Z uy eu assign,low,fun v vu hit =>
        uniq v (uy v vu) (gh_fixed_local_mono Z uy hit)⟩
  exact ⟨ak,qk,frame,(gh_cut_frames Z tu ru real.1 wu).mpr ⟨α,X,E,frame⟩⟩

variable {θ f g : M.Domain}

include real ar seed ju in
theorem gh_cut_frame_exit (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i) (bad : ¬ GhUnionClosed Z w R θ κ)
    (pA : GhPresented Z w R θ A) (xr : M.mem x R)
    (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (h : GhCutFrame Z Y w q x α X E) (xu : M.mem X U) (eu : M.mem E U) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have reg := gh_exit_regular Z real ad dc th ok small bad
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  have wu := ja_ordinal_subset_l P₀ seed.transitive ok ju.2 w wk
  obtain ⟨tu,ru,_⟩ := gh_cut_ready Z real wk reg ar seed ju
  obtain ⟨_,_,_,hit⟩ := gh_cut_frame_down Z real wk reg ar seed ju ty uy h xu eu
  exact gh_club_decoder_at_exit Z real ar seed ad dc th idx ok small bad pA xr ju
    ((gh_fixed_hit_exists Z tu ru real.1 wu).mpr ⟨q,hit⟩)

#print axioms gh_cut_frame_down
#print axioms gh_cut_frame_exit
end UltimateL.Intro.RankMarker
