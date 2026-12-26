import PrincipalActualADPlus
namespace UltimateL.RouteDM
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource
open UltimateL.RouteOrdGame
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable (b:Bool)

/-- Exact own-turn strategies, including empty alphabets. This is the
native syntactic counterpart of the original ordinal-pullback clause. -/
set_predicate DMOrdStrategy / dmOrdStrategy_m[b] (w γ F σ) in M using Z,Z.1,K,I :=
  ⟪∃ O,Fn0_d(O,γ,σ)∧∀s,s∈O↔s∈F∧∃n∈w,Fn0_d(n,γ,s)∧Gm_turn_d[b] (w,n)⟫
set_predicate DMOrdWinner / dmOrdWinner_m[b] (w γ F σ π A) in M using Z,Z.1,K,I :=
  ⟪DMOrdStrategy[b] (w,γ,F,σ)∧∀ f,Fn0_d(w,γ,f)→Gm_follows_d[b] (w,σ,f)→
      (if b then (∃y∈A,rd_entry0_sat_l(f,y,π)) else ¬∃y∈A,rd_entry0_sat_l(f,y,π))⟫

theorem dm_strategy_read {w γ F σ:M.Domain}:
    DMOrdStrategy Z b w γ F σ↔Gm_strategy_d I b w γ F σ:=by
  exact ⟨fun ⟨O,fn,own⟩=>⟨O,own,fn⟩,fun ⟨O,own,fn⟩=>⟨O,fn,own⟩⟩

theorem dm_winner_read {w γ F σ π A:M.Domain}:
    DMOrdWinner Z b w γ F σ π A↔OrdWinner Z b w γ F σ (PullPay π A):=by
  constructor
  · intro h
    refine ⟨(dm_strategy_read Z b).mp h.1,?_⟩
    intro f ff fl
    have h' := h.2 f ff fl
    cases b <;> exact h'
  · intro h
    refine ⟨(dm_strategy_read Z b).mpr h.1,?_⟩
    intro f ff fl
    have h':=h.2 f ff fl
    cases b <;> exact h'

end

set_predicate DMOrdinalDet / dmOrdinalDet_m (w γ R) in M using Z,Z.1,K,I :=
  ⟪∀A,A⊆R→∀U,Formula.satisfies_isFunctionSpace_iff(U,w,γ)→
    ∀F,fseq_space_sat_l(w,γ,F)→∀π,Fn0_d(U,R,π)→OrdContinuous(w,γ,U,R,π)→
      ∃σ,(DMOrdWinner[true] (w,γ,F,σ,π,A)∨DMOrdWinner[false] (w,γ,F,σ,π,A))⟫

theorem dm_ordinal_det_read {w γ R:M.Domain}:
    DMOrdinalDet Z w γ R↔OrdinalPullbackDetAt Z w γ R:=by
  constructor
  · intro h A sub U runs F fin π fn cont
    obtain ⟨σ,hit|hit⟩:=h A sub U runs F fin π fn cont
    · exact ⟨true,σ,(dm_winner_read Z true).mp hit⟩
    · exact ⟨false,σ,(dm_winner_read Z false).mp hit⟩
  · intro h A sub U runs F fin π fn cont
    obtain ⟨b,σ,hit⟩:=h A sub U runs F fin π fn cont
    cases b
    · exact ⟨σ,.inr ((dm_winner_read Z false).mpr hit)⟩
    · exact ⟨σ,.inl ((dm_winner_read Z true).mpr hit)⟩

#print axioms dm_ordinal_det_read
end UltimateL.RouteDM
