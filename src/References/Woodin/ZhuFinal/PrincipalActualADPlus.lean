import PrincipalHighProjection
import UBOrdHighProjectionGames
import UBBooleanTraceInfinity

namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.HODSeat.UBScaleSource

/-- The infinity-Borel clause, with one of two fixed definable
reader programs interpreted in the actual L(c,x). -/
def LocalInfinityClause {M : Structure.{0}} (W : M.Models ZF) (R : M.Domain) : Prop :=
  ∀ B, M.MemberSubset B R → ∃ τ c, M.IsOrdinal τ ∧ M.MemberSubset c τ ∧
    ((∀ x, M.mem x R → ∀ U (seed : Seed (M:=M) c x U),
      (M.mem x B ↔ LocalRootRead W seed)) ∨
     (∀ x, M.mem x R → ∀ U (seed : Seed (M:=M) c x U),
      (M.mem x B ↔ LocalRankRead W seed)))

/-- The ordinary AD axiom, full DC (hence DC_R), infinity-Borel for every
real subset, and ordinal determinacy for every ordinal strictly below Θ.
All four clauses refer to the SAME inner model and its actual R. -/
def PrincipalADPlus {N : Structure.{0}} (W : N.Models ZF) (R : N.Domain) : Prop :=
  let J := kp_pair_l (ZF.modelsKP W)
  ∃ v θ, Baire_d J v R ∧ Theta J R θ ∧ AD_d J ∧ Dc_d J v ∧
    LocalInfinityClause W R ∧ ∀ γ, N.mem γ θ → OrdinalPullbackDetAt W v γ R

variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C

theorem gh_trace_local_ad_plus {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (ag : M.mem A Γ) (s : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T) :
    PrincipalADPlus (la_model_zf_l S Z s.transitive) (s.real Z) := by
  let W := la_model_zf_l S Z s.transitive
  obtain ⟨sub,ub⟩ := (top A).mp ag
  obtain ⟨v,nr⟩ := reflect_reals Z W (la_inner_l Z s.transitive) (r:=s.real Z) real
  obtain ⟨θ,nt⟩ := theta_exists W (s.real Z)
  exact ⟨v,θ,nr,nt,
    gh_trace_ad M C count pc ((satisfies_trace Z).mpr ⟨w,R,Γ,real,top,tr⟩) real sub ub s,
    gh_relative_dc C real sub s v nr.1,
    gh_trace_local_infinity_borel C count pc real top tr sub ub s big,
    fun γ gt => principal_games_of_high_projection C actual_high_projection_games
      count pc real top tr ag s big v θ γ nr nt gt⟩

#print axioms gh_trace_local_ad_plus
end UltimateL.RouteOrdGame
