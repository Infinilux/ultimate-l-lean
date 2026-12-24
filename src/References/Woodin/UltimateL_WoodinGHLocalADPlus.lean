import UltimateL_WoodinGHOrdinalGameRank

/-! Item 3 in the existing GhTraced interface. Both source hypotheses are
explicit. The rank test refers only to the large model of the actual trace. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Category

def GhTracedScaleSource : Prop :=
  ∀ (M : Structure.{0}) (C : M.Models ZFC),
    (∃ f : Nat → M.Domain, Function.Surjective f) → Wd_proper_d (pairs C) →
    M.SatisfiesSentence traceSentence →
    ∀ {w R A S}, Baire_d (pairs C) w R → M.MemberSubset A R →
      UniversalBaire (M:=M) w R A → Seed (M:=M) A R S → GhLocalScaleSource C w R S

def GhTracedRankSource : Prop :=
  ∀ (M : Structure.{0}) (C : M.Models ZFC),
    (∃ f : Nat → M.Domain, Function.Surjective f) → Wd_proper_d (pairs C) →
    ∀ {w R Γ T}, Baire_d (pairs C) w R → TopGamma (M:=M) w R Γ → Trace (M:=M) R Γ →
      ∀ big : Seed (M:=M) Γ R T,
        let Z := ZFC.models_zf_l C
        let WD := la_model_zf_l T Z big.transitive
        let P := kp_pair_l (ZF.modelsKP WD)
        ∀ v θ, Baire_d P v (big.real Z) → Theta P (big.real Z) θ →
          GhOrdinalRankTest WD v (big.real Z) θ

private theorem unpack_trace {M : Structure.{0}} (C : M.Models ZFC)
    {w R : M.Domain} (real : Baire_d (pairs C) w R) (tr : M.SatisfiesSentence traceSentence) :
    ∃ Γ T, TopGamma (M:=M) w R Γ ∧ Trace (M:=M) R Γ ∧ Seed (M:=M) Γ R T := by
  obtain ⟨u,U,Γ,nr,top,trace⟩ := (satisfies_trace (ZFC.models_zf_l C)).mp tr
  obtain rfl : u = w := nr.1.eq_l C.1 real.1
  obtain rfl : U = R := baire_unique_l (pairs C) C.1 nr real
  obtain ⟨p,T,pair,tc,_⟩ := show Trace (M:=M) U Γ from trace
  exact ⟨Γ,T,top,trace,p,fun x => (pair x).trans or_comm,tc⟩

/-- Infinity-Borel codes in the actual single-seed model, independently
of any assumption on ordinal games. -/
theorem gh_traced_infinity_borel (scales : GhTracedScaleSource) :
    GhTraced fun {L} Z R => ∀ B, L.MemberSubset B R → GhLocalInfinityBorel Z R B := by
  intro M C count pc tr w R A S real sub ub small Z B br
  obtain ⟨Γ,T,top,trace,big⟩ := unpack_trace C real tr
  have all := gh_scales_of_local_source C real pc (scales M C count pc tr real sub ub small)
  exact (gh_trace_within_scales C count pc real top trace sub ub small big all).2.1 B br

theorem gh_traced_local_ad_plus (scales : GhTracedScaleSource) (ranks : GhTracedRankSource) :
    GhTraced fun Z R => GhLocalADPlus Z R := by
  intro M C count pc tr w R A S real sub ub small Z
  obtain ⟨Γ,T,top,trace,big⟩ := unpack_trace C real tr
  refine gh_trace_local_ad_plus_of_sources C count pc real top trace sub ub small big
    (scales M C count pc tr real sub ub small) ?_
  intro v θ nr th
  exact (gh_ordinal_scs_games_iff_rank_test (la_model_zf_l T Z big.transitive) nr th).mpr
    (ranks M C count pc real top trace big v θ nr th)

#print axioms gh_traced_infinity_borel
#print axioms gh_traced_local_ad_plus
end UltimateL.Intro.RankMarker
