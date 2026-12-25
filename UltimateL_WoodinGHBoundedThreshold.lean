import UltimateL_WoodinGHBoundedSuccessor

/-! At a bad successor the obstruction collapses to *one coordinate*:
all positive tree sets reduce to its top fiber, or all reduce to the
lower levels. The chosen side is independent of the test set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded

def GhUnaryThreshold (w R F α β : M.Domain) (top : Bool) : Prop :=
  ∀ B, GhPositiveTree Z w B → ∃ h, Map (M:=M) w R h ∧
    ∀ y, M.mem y R → ∀ u, M.mem u R → Rd_entry_d y u h →
      ∃ p, Rd_entry_d u p F ∧ M.mem p α ∧
        (M.mem y B ↔ if top then ¬ M.mem p β else M.mem p β)

set_option maxHeartbeats 1700000 in
theorem gh_bad_successor_unary {w R f g F T α β ζ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (idx : Kc_index_d J w f g)
    (rank : M.IsSetFunctionFromTo J F R ζ)
    (oa : M.IsOrdinal α) (sc : M.SuccessorOf α β)
    (compare : ∀ u v c p q, M.mem u R → M.mem v R → GhCodePair w f g u v c →
       Rd_entry_d u p F → Rd_entry_d v q F → (M.mem c T ↔ M.mem p q))
    (prev : GhPairCutTree Z w R f g F T β)
    (bad : ¬ GhPairCutTree Z w R f g F T α) :
    GhUnaryThreshold Z w R F α β true ∨ GhUnaryThreshold Z w R F α β false := by
  obtainₛ X,cut := ⟪x ∈ R | ∃ p ∈ α, rd_entry0_sat_l(x,p,F)⟫
  obtainₛ L,ll := ⟪x ∈ R | ∃ p ∈ β, rd_entry0_sat_l(x,p,F)⟫
  obtainₛ H,hh := ⟪x ∈ R | x ∉ L⟫
  have low u p (ur : M.mem u R) (up : Rd_entry_d u p F) : M.mem u L ↔ M.mem p β := by
    constructor
    · intro ul
      obtain ⟨_,p',pb,up'⟩ := (ll u).mp ul
      exact rank.1.2 u p' p up' up ▸ pb
    exact fun pb => (ll u).mpr ⟨ur,p,pb,up⟩
  by_cases lo : ∃ A, GhPositiveTree Z w A ∧
      ∀ u, M.mem u R → M.mem u X → (M.mem u A ↔ M.mem u L)
  · obtain ⟨A,atree,la⟩ := lo
    right
    intro B bt
    rcases gh_bounded_wadge_game Z real ad H X B R with ⟨h,mh,hit⟩ | ⟨D,_,red,law⟩
    · refine ⟨h,mh,?_⟩
      intro y yr u ur yu
      obtain ⟨ux,eq⟩ := hit y yr u ur yu yr
      obtain ⟨_,p,pa,up⟩ := (cut u).mp ux
      refine ⟨p,up,pa,?_⟩
      have e : (¬ M.mem u L) ↔ ¬ M.mem y B :=
        (((hh u).trans (and_iff_right ur)).symm.trans eq)
      have yes : M.mem y B ↔ M.mem u L :=
        ⟨fun hy => Classical.byContradiction fun hl => e.mp hl hy,
          fun hl => Classical.byContradiction fun hy => e.mpr hy hl⟩
      exact yes.trans (low u p ur up)
    · exfalso
      apply bad
      apply gh_pair_cut_successor Z real idx oa sc compare prev atree
        (gh_positive_tree_of_reduction Z real red bt)
      · intro u p ur up pa
        exact (la u ur ((cut u).mpr ⟨ur,p,pa,up⟩)).trans (low u p ur up)
      intro v q vr vq qa
      exact (law v vr ((cut v).mpr ⟨vr,q,qa,vq⟩)).trans
        ((hh v).trans ((and_iff_right vr).trans (not_congr (low v q vr vq))))
  · left
    intro B bt
    rcases gh_bounded_wadge_game Z real ad L X B R with ⟨h,mh,hit⟩ | ⟨D,_,red,law⟩
    · refine ⟨h,mh,?_⟩
      intro y yr u ur yu
      obtain ⟨ux,eq⟩ := hit y yr u ur yu yr
      obtain ⟨_,p,pa,up⟩ := (cut u).mp ux
      refine ⟨p,up,pa,?_⟩
      have e := (low u p ur up).symm.trans eq
      exact ⟨fun hy hp => e.mp hp hy,fun hn => Classical.byContradiction fun hy => hn (e.mpr hy)⟩
    exact (lo ⟨D,gh_positive_tree_of_reduction Z real red bt,law⟩).elim

#print axioms gh_bad_successor_unary
end UltimateL.Intro.RankMarker
