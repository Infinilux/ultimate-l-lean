import UltimateL_WoodinGHBareTower

/-! Flipping an OD tower below Θ. A failed thread supplies its
own subtree, while the output tree and all finite measures are
constructed uniformly from the original table. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ E : M.Domain} {test : M.Domain → Prop}

set_option maxHeartbeats 1500000 in
theorem gh_flip (real : Baire_d J ω R) (ad : AD_d J) (dc : Dc_d J ω)
    (th : Theta J R θ) (bare : GhBare Z ω θ test)
    (target : ∀ x, Fn0_d ω ω x → (M.mem x E ↔ ¬ test x)) :
    GhPositiveBelow Z ω θ E := by
  obtain ⟨P,I,C,F,pt,index,of',tab,rows,law⟩ := bare
  have hw := real.1
  obtain ⟨ν,_,pv,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk ω wv
  have pk := ok.transitive ν vk P pv
  have ord := th.1.mem pt
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have oi := gh_words_od Z hw ow index
  have oP := od_ordinal_l Z ord
  obtainₛ Q,pair := ⟪ω × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z hw Q
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z ω (ob_parameter_l Z ω) (ob_ordinal_l Z ω ord) pair)
  have oh := gh_words_od Z hw oQ space
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk index tab dc ok rows
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt index tab ad big
  have op := th.1.mem small
  obtainₛ D,prod := ⟪ω × p⟫ using J
  obtain ⟨B,bs⟩ := ZF.fseq_space_exists_l J Z hw D
  have od := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z ω (ob_parameter_l Z ω) (ob_ordinal_l Z ω op) prod)
  obtain ⟨S,st,label⟩ := gh_label_tree Z ω P κ Q H F p D B
  have os := gh_label_tree_od Z ow oP (od_ordinal_l Z ok) oQ oh of' (od_ordinal_l Z op) od
    (gh_words_od Z hw od bs) hw label
  obtain ⟨_,L,lf,ol,src⟩ := gh_sources Z hw ok index oi oP oQ oh
  obtain ⟨_,J₀,ef,oe,maps⟩ := gh_maps Z hw wk ok index tab alpha oi oP oQ oh of' op
  have assign := gh_stage_assignments Z hw wk reg weak ord pk index tab alpha src maps lf ef
  obtain ⟨V,A,af,graph,read⟩ := gh_club_table Z hw wk reg assign
  have oa := gh_club_table_od Z hw ok op oi ol oe graph
  have sound x (xf : Fn0_d ω ω x) (pos : Tp_projection_d J ω ω D B S x) : ¬ test x := by
    intro yes
    obtain ⟨N,nf,r⟩ := gh_normalized_prefix_tower Z hw index tab xf
    obtain ⟨coh,comp⟩ := law x xf N r
    exact gh_bare_sound Z hw dc pair space rows nf xf r coh (comp.mpr yes) prod bs label pos
  have lift x (xf : Fn0_d ω ω x) (neg : ¬ test x) N
      (r : ∀ n U, Rd_entry_d n U N ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x A n U) :
      Tp_projection_d J ω ω D B S x ∧ Nonempty (GhFullBranchLift ω p D B S x N κ) := by
    obtain ⟨M₀,mf,q⟩ := gh_normalized_prefix_tower Z hw index tab xf
    obtain ⟨coh,comp⟩ := law x xf M₀ q
    have filters n U (nu : Rd_entry_d n U M₀) :
        ∃ X, Rq_words_d n P X ∧ IsFilter_d (ℳ := M) X U := by
      obtain ⟨nw,s,sf,_,su⟩ := (q n U).mp nu
      obtain ⟨X,xs,u,_⟩ := rows s n U nw sf su
      exact ⟨X,xs,u.1⟩
    obtain ⟨T,tree,along,no⟩ := gh_failed_tree Z hw mf filters coh pair space xf q (neg ∘ comp.mp)
    exact gh_thin_lift Z hw wk reg weak ord pk index tab alpha src maps along assign tree xf
      pair space prod bs label no read r
  refine ⟨p,D,I,B,S,V,A,small,index,prod,bs,st,os,oa,af,?_,?_,?_⟩
  · intro s n U _ sf su
    obtain ⟨X,xs,u,c⟩ := gh_club_row_measure Z hw wk reg assign sf ((read s U).mp su).2
    exact ⟨X,xs,u,gh_row_cc wk u c⟩
  · apply gh_strong_homogeneity_of_full_lifts Z hw wk index af bs
    · intro s n U _ sf su
      obtain ⟨X,xs,u,_⟩ := gh_club_row_measure Z hw wk reg assign sf ((read s U).mp su).2
      exact ⟨X,xs,u⟩
    · exact fun x xf xp N _ r => (lift x xf (sound x xf xp) N r).2
  · intro x xf
    refine Iff.trans ⟨sound x xf,?_⟩ (target x xf).symm
    intro neg
    obtain ⟨N,_,r⟩ := gh_normalized_prefix_tower Z hw index af xf
    exact (lift x xf neg N r).1

#print axioms gh_flip
end UltimateL.Intro.RankMarker
