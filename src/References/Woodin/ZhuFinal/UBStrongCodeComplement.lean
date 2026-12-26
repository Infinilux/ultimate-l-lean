import UBStrongCodeWinning
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/- Negation retains the exact same ordinal code parameter S and
real parameter y. Therefore a nonmaximal code for A is literally a
nonmaximal code for its complement, with no change of degree. -/
include Z in
theorem vpPay_neg (φ : Formula 1 2) (closed : φ.FreeClosed) (ρ : Env M 2) :
    Formula.satisfies ρ (vpPay_m (.neg φ)) ↔ ¬ Formula.satisfies ρ (vpPay_m φ) := by
  obtain ⟨T,seed⟩ := seed_exists Z (ρ.bound 0) (ρ.bound 1)
  exact (vpPay_read Z (.neg φ) closed ρ seed).trans (not_congr (vpPay_read Z φ closed ρ seed).symm)

include Z in
theorem vp_complement_payoff {R A S : M.Domain}
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∃ B,(∀ y,M.mem y B ↔ M.mem y R ∧ ¬ M.mem y A) ∧
      ∀ y,M.mem y R → (M.mem y B ↔ Formula.satisfies
        (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m (.neg φ))) := by
  obtainₛ B,law := ⟪y ∈ R | y ∉ A⟫
  exact ⟨B,law,fun y yr=>(law y).trans ((and_iff_right yr).trans
    ((not_congr (pay y yr)).trans (vpPay_neg Z φ closed _).symm))⟩

#print axioms vpPay_neg
#print axioms vp_complement_payoff
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
