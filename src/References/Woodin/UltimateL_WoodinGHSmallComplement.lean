import UltimateL_WoodinGHClosedProjection

/-! Complementation preserves the bound on the alphabet, even
when the given rows need only be coherent above projected reals. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ E A : M.Domain}

set_option maxHeartbeats 900000 in
theorem gh_small_complement (real : Baire_d J ω R) (ad : AD_d J) (dc : Dc_d J ω)
    (th : Theta J R θ) (pos : GhPositiveBelow Z ω θ E)
    (target : ∀ x, Fn0_d ω ω x → (M.mem x A ↔ ¬ M.mem x E)) :
    GhPositiveBelow Z ω θ A := by
  obtain ⟨P,Q,I,G,T,C,F,pt,index,pair,space,tree,ot,of',tab,rows,hom,positive⟩ := pos
  have hw := real.1
  obtain ⟨ν,_,pv,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have wk := reg.isCardinal.1.transitive ν vk ω wv
  have pk := reg.isCardinal.1.transitive ν vk P pv
  have ord := th.1.mem pt
  let test := fun x => M.mem x E
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have ok := reg.isCardinal.1
  have oi := gh_words_od Z hw ow index
  have oP := od_ordinal_l Z ord
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z ω (ob_parameter_l Z ω) (ob_ordinal_l Z ω ord) pair)
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk index tab dc ok rows
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt index tab ad big
  have op := th.1.mem small
  obtainₛ D,prod := ⟪ω × p⟫ using J
  obtain ⟨B,bs⟩ := ZF.fseq_space_exists_l J Z hw D
  have od := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z ω (ob_parameter_l Z ω) (ob_ordinal_l Z ω op) prod)
  obtain ⟨S,st,label⟩ := gh_label_tree Z ω P κ Q T F p D B
  have os := gh_label_tree_od Z ow oP (od_ordinal_l Z ok) oQ ot of' (od_ordinal_l Z op) od
    (gh_words_od Z hw od bs) hw label
  obtain ⟨_,L,lf,ol,src⟩ := gh_sources Z hw ok index oi oP oQ ot
  obtain ⟨_,E,ef,oe,maps⟩ := gh_maps Z hw wk ok index tab alpha oi oP oQ ot of' op
  have assign := gh_stage_assignments Z hw wk reg weak ord pk index tab alpha src maps lf ef
  have sound : ∀ x, Fn0_d ω ω x → Tp_projection_d J ω ω D B S x → ¬ test x := by
    intro x xf neg hit
    refine gh_label_tree_sound Z hw dc index tab ?_ hom prod bs label xf neg ((positive x xf).mpr hit)
    intro s n U nw sf su
    obtain ⟨X,xs,ultra,_⟩ := rows s n U nw sf su
    exact ⟨X,xs,ultra.1⟩
  have lift : ∀ x, Fn0_d ω ω x → ¬ test x →
      Nonempty (GhBranchAssignments (M := M) ω κ p L E D B S x) := by
    intro x xf no
    exact gh_label_lift Z hw wk reg weak ord pk index tab alpha src maps pair space tree prod bs label
      xf (fun pos => no ((positive x xf).mp pos))
  obtain ⟨V,A,af,graph,read⟩ := gh_club_table Z hw wk reg assign
  have oa := gh_club_table_od Z hw ok op oi ol oe graph
  refine ⟨p,D,I,B,S,V,A,small,index,prod,bs,st,os,oa,af,?_,?_,?_⟩
  · intro s n U _ sn su
    obtain ⟨Y,ys,u,cc⟩ := gh_club_row_measure Z hw wk reg assign sn ((read s U).mp su).2
    exact ⟨Y,ys,u,gh_row_cc wk u cc⟩
  · exact gh_club_strong Z hw wk reg assign bs (fun x xf xp => lift x xf (sound x xf xp)) af read
  · intro x xf
    refine Iff.trans ⟨sound x xf,fun no => ?_⟩ (target x xf).symm
    obtain ⟨d⟩ := lift x xf no
    exact GhBranchAssignments.projects Z reg d xf

#print axioms gh_small_complement
end UltimateL.Intro.RankMarker
