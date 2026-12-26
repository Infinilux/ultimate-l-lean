import SameSmallTree
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.RouteA
open UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- True Θ obstruction: a non-Suslin real set of the small model admitting an ordinary tree
in the overmodel forces strict separation of their Thetas. Every overmodel alphabet that
presents it is at least the original Theta. No global AD+ reflection is used. -/
theorem external_only_tree_theta_cut {w R θ B : N.Domain} {η Ω : M.Domain}
    (real : Baire_d I w R) (same : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (th : Theta I R θ) (big : Theta J (e.map R) η)
    (miss : ∀ a,N.IsOrdinal a → ¬ GhOrdinaryProjection W w a B)
    (oo : M.IsOrdinal Ω) (pt : GhOrdinaryProjection Z (e.map w) Ω (e.map B)) :
    M.mem (e.map θ) η ∧ M.MemberSubset (e.map θ) Ω ∧
      ∃ p,M.mem p η ∧ M.MemberSubset (e.map θ) p ∧ GhOrdinaryProjection Z (e.map w) p (e.map B) := by
  have close {p : M.Domain} (op : M.IsOrdinal p)
      (tree : GhOrdinaryProjection Z (e.map w) p (e.map B)) : M.MemberSubset (e.map θ) p := by
    have oθ := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp th.1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oθ op with eq|lt|gt
    · exact eq ▸ fun _ h=>h
    · exact op.transitive.memberSubset lt
    · obtain ⟨a,at₀,rfl⟩ := (e.full θ p).mp gt
      exact (miss a (th.1.mem at₀) (same_small_tree_down Z W e real same ad th at₀ tree)).elim
  obtain ⟨p,pi,ps⟩ := gh_small_suslin_projection Z same big oo pt
  have sm := close (big.1.mem pi) ps
  have oθ := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp th.1
  refine ⟨ordinal_down_l (ZF.modelsKP Z) oθ big.1 sm pi,close oo pt,p,pi,sm,ps⟩

set_option maxHeartbeats 1800000 in
theorem same_fixed_test_common_theta_gap {w R θ I x f g A S U β E P₀ F₀ P γ rk ζ B C : N.Domain}
    {η Ω : M.Domain} (same : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (big : Theta J (e.map R) η)
    (gap : GhIndexedGap W w R θ I x f g) (ar : N.MemberSubset A R)
    (seed : Seed (M:=N) A R S) (sU : N.mem S U) (ready : GhReadyAt S U sU)
    (root : GhNativeRootDecoder U x decode) (lev : Ja_d S β U) (er : N.MemberSubset E R)
    (least : ∀ B,N.MemberSubset B R → GhFixedGoal (M:=N) x f g B R → GhSignedReducible W R I E B)
    (wf : Wc_map_d R P₀ U F₀)
    (read : ∀ a b,Rd_entry_d a b P₀ ↔ N.mem a R ∧ N.mem b R ∧ ∃ c,UltimateL.RouteA.GhCodePair w f g a b c ∧ N.mem c E)
    (edge : ∀ a b u v,Rd_entry_d a u F₀ → Rd_entry_d b v F₀ → (Rd_entry_d a b P₀ ↔ N.mem u v))
    (anchor : GhLiteralAnchors (M:=N) w R f g F₀)
    (rw : RankedWadge (D:=N) w R P γ rk) (cut : FirstOmitted U P rk ζ) (oz : N.IsOrdinal ζ)
    (br : N.MemberSubset B R) (success : GhFixedGoal (M:=N) x f g B R)
    (side : EitherReduces (M:=N) w R B C) (oo : M.IsOrdinal Ω)
    (pt : GhOrdinaryProjection Z (e.map w) Ω (e.map C)) :
    M.mem (e.map θ) η ∧ M.MemberSubset (e.map θ) Ω ∧
       ∃ p,M.mem p η ∧ M.MemberSubset (e.map θ) p ∧ GhOrdinaryProjection Z (e.map w) p (e.map C) := by
  apply external_only_tree_theta_cut Z W e gap.real same ad gap.theta big _ oo pt
  exact fun _ ord tree=>fixed_gap_rules_out_one_sided_success W gap ar seed sU ready root lev er least
    wf read edge anchor rw cut oz br success side ord tree

#print axioms external_only_tree_theta_cut
#print axioms same_fixed_test_common_theta_gap
end UltimateL.RouteOrdGame
