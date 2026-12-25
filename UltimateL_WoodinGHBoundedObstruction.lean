import UltimateL_WoodinGHBoundedPullback

/-! Failure of a global positive tree forces a *single* bounded rank
domain to carry the complements of all positive-tree sets. In particular
the cut is independent of the chosen Suslin set and of its alphabet. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded

theorem gh_nonpositive_common_pair_cut {w R f g F T ζ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (cf : M.IsCofinality J w ζ) (rank : M.IsSetFunctionFromTo J F R ζ)
    (no : ¬ GhPositiveTree Z w T) :
    ∃ α, M.mem α ζ ∧ ¬ GhPairCutTree Z w R f g F T α ∧
      ∀ B, GhPositiveTree Z w B → ∃ h, Map (M:=M) w R h ∧
        ∀ y, M.mem y R → ∀ x, M.mem x R → Rd_entry_d y x h →
          (M.mem x T ↔ ¬ M.mem y B) ∧
          ∃ u v p q, M.mem u R ∧ M.mem v R ∧ GhCodePair w f g u v x ∧
            Rd_entry_d u p F ∧ Rd_entry_d v q F ∧ M.mem p α ∧ M.mem q α := by
  have bad : ∃ α, M.mem α ζ ∧ ¬ GhPairCutTree Z w R f g F T α := by
    apply Classical.byContradiction
    intro h
    exact no ((gh_positive_tree_iff_pair_cuts Z real dc idx cf rank).mpr
      (fun α az => Classical.byContradiction fun noα => h ⟨α,az,noα⟩))
  obtain ⟨α,az,fail⟩ := bad
  refine ⟨α,az,fail,?_⟩
  obtainₛ X,cut := ⟪x ∈ R |
    ∃ u ∈ R, ∃ v ∈ R, ∃ p ∈ α, ∃ q ∈ α,
      GhCodePair(w,f,g,u,v,x) ∧ rd_entry0_sat_l(u,p,F) ∧ rd_entry0_sat_l(v,q,F)⟫
  intro B tree
  rcases gh_bounded_wadge_game Z real ad T X B R with ⟨h,mh,hit⟩|⟨D,_,red,law⟩
  · refine ⟨h,mh,?_⟩
    intro y yr x xr yx
    obtain ⟨xx,eq⟩ := hit y yr x xr yx yr
    obtain ⟨_,u,ur,v,vr,p,pa,q,qa,code,up,vq⟩ := (cut x).mp xx
    exact ⟨eq,u,v,p,q,ur,vr,code,up,vq,pa,qa⟩
  · exfalso
    apply fail
    obtain ⟨κ,ok,Q,H,S,pQ,fs,st,proj⟩ := gh_positive_tree_of_reduction Z real red tree
    refine ⟨κ,Q,H,S,ok,pQ,fs,st,?_⟩
    intro u v x p q ur vr code up vq pa qa
    have xr := (real.2 x).mpr (fn0_function_l K code.1)
    exact (proj x code.1).trans (law x xr
      ((cut x).mpr ⟨xr,u,ur,v,vr,p,pa,q,qa,code,up,vq⟩))

#print axioms gh_nonpositive_common_pair_cut
end UltimateL.Intro.RankMarker
