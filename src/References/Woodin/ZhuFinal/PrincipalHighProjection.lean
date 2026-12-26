import PrincipalEnvelopeLite
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C

/-- Only the game-theoretic projection theorem from a high homogeneous
tree is needed. This hypothesis is a mathematical premise, not an axiom
and not the desired local AD⁺ clause repeated at the original model. -/
def HighProjectionGames : Prop := ∀ (H : Structure.{0}) (L : H.Models ZF)
    (w R θ γ A k : H.Domain), Baire_d (kp_pair_l (ZF.modelsKP L)) w R →
    AD_d (kp_pair_l (ZF.modelsKP L)) → Dc_d (kp_pair_l (ZF.modelsKP L)) w →
    Theta (kp_pair_l (ZF.modelsKP L)) R θ → H.mem γ θ → H.MemberSubset A R →
    H.mem γ k → H.mem w k → HighRawHom L w k A → ∀ U,
    H.IsFunctionSpace (kp_pair_l (ZF.modelsKP L)) U w γ → ∀ F,
    Fseq_space_d (kp_pair_l (ZF.modelsKP L)) w γ F → ∀ π, Fn0_d U R π →
    OrdContinuous w γ U R π → ∃ b : Bool, ∃ σ, OrdWinner L b w γ F σ (PullPay π A)

theorem principal_games_of_high_projection (projection : HighProjectionGames) {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain,Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (ag : M.mem A Γ) (s : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T) :
    let N := relativeModel Z S
    let W := la_model_zf_l S Z s.transitive
    ∀ (v θ γ : N.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v (s.real Z) →
      Theta (kp_pair_l (ZF.modelsKP W)) (s.real Z) θ → N.mem γ θ → OrdinalPullbackDetAt W v γ (s.real Z) := by
  intro N W v θ γ nr nt gt E er U runs F finite π fn cont
  obtain ⟨B,T',_,seed,j,_,ad,dc,rls,Θ,th,below,two⟩ := actual_principal_game_envelope C count pc real top tr ag s big v θ γ E nr nt gt er
  let H := relativeModel Z T'
  let L := la_model_zf_l T' Z seed.transitive
  obtain ⟨μ,_,mb⟩ := bounded_game_card L W j nr rls ad nt gt
  obtain ⟨a,ga,wa,hom⟩ := gh_scs_high_hom L rls ad dc th below two
  obtain ⟨b,σ,win⟩ := projection H L (j.map v) (j.map (s.real Z)) Θ (j.map γ) (j.map E) a
    rls ad dc th below two.1 ga wa hom (j.map U) (all_runs_image L W j nr.1 mb runs)
    (j.map F) (exact_finite_context L W j nr.1 mb finite) (j.map π)
    ((rq_fn_image_l W L j.map j.inj j.full U (s.real Z) π).mp fn) ((continuous_image L W j).mp cont)
  obtain ⟨σ',_,winner⟩ := winner_down L W j b nr.1 mb finite (PullPay π E) (PullPay (j.map π) (j.map E))
    (fun _ _=>pull_pay_image L W j) win
  exact ⟨b,σ',winner⟩

#print axioms principal_games_of_high_projection
end UltimateL.RouteOrdGame
