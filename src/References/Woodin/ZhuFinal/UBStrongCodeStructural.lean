import UBStrongCodeFullIso
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2400000

/-- Actual strong-code structural theorem: on any measure-one
set of countable factors, some entire factor embeds into the
ordinal quotient with range closed under the proposed strategy.
This is the non-class-ultrapower replacement for the structural
argument in Larson 11.2.1. -/
theorem vp_actual_strategy_closed_factor {w D B₀ U F V X B Q π C V₀ G H σ z : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (secs : RelSectionSet D F V X) (ff : M.IsSetFunctionFromTo J F D B)
    (range : M.IsUnionOf V B)
    (ford : ∀ d a,Rd_entry_d d a F → M.IsOrdinal a)
    (zero : ∀ d a,Rd_entry_d d a F → M.mem z a) (oz : M.IsOrdinal z)
    (zV : M.mem z V) (quo : RelQuotient U X Q)
    (πf : M.IsSetFunctionFromTo J π X Q) (πonto : M.IsSetSurjectiveOnto J π X Q)
    (classLaw : ∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q)
    (ct : M.CardinalLessOrEqual J C w) (Gf : M.IsSetFunctionFromTo J G C V₀)
    (Hf : Fseq_space_d J w Q H) (σf : M.IsSetFunctionFromTo J σ H Q)
    (large : M.mem B₀ U)
    (counted : ∀ d a,M.mem d B₀ → Rd_entry_d d a F → ∃ e,M.IsSetFunctionFromTo J e w a ∧ M.IsSetSurjectiveOnto J e w a) :
    ∃ d a v,M.mem d B₀ ∧ Rd_entry_d d a F ∧ VpPartialIso U G d a Q v ∧
      M.IsSetInjectionFromTo J v a Q ∧ VpClosedRange H σ v := by
  obtain ⟨d,a,T,E,u,db,da,tl,el,ut,nd⟩ := vp_actual_nondead Z hw dc ultra cc secs ff range ford zero oz zV quo
    πf πonto classLaw ct Gf Hf σf large
  obtain ⟨e,ef,eo⟩ := counted d a db da
  obtain ⟨v,iso,inj,closed⟩ := vp_nondead_full_iso Z hw dc Hf tl el ef eo ut nd
  exact ⟨d,a,v,db,da,iso,inj,closed⟩

#print axioms vp_actual_strategy_closed_factor
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
