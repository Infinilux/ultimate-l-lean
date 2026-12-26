import UBMaximalRepresentationActual
import UBDerivedMathiasODData
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
/-- Retain the true maximal-code cone property when passing to the
actual S-infinity generator of the original full principal model.
The degree-equivalence theorem concerns this exact pair of codes. -/
theorem vp_actual_fixed_maximal_principal
    {w R S o A T₀ : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w)
    (ordS:∀a,M.mem a S→M.IsOrdinal a)
    (inf:LocalInfinityClause Z R)
    (max:∀P,(∀q,M.mem q P→M.IsOrdinal q)→
      ∃c,M.mem c R∧∀y,M.mem y R→RelLe o c y→RelativeIncl R P S y)
    (seed:Seed (M:=M) A R T₀) (asub:M.MemberSubset A R) (principal:∀a,La_d T₀ a) :
    ∃ U T,Seed (M:=M) U R T∧(∀a,M.mem a U→M.IsOrdinal a)∧(∀a,La_d T a)∧
      (∀P,(∀q,M.mem q P→M.IsOrdinal q)→
        ∃c,M.mem c R∧∀y,M.mem y R→RelLe o c y→RelativeIncl R P U y) := by
  obtain ⟨γ,Y,I,δ,k,U,T,oγ,wg,sg,rank,code,useed,ou,all⟩ :=
    vp_actual_maximal_principal Z real ad dc ordS inf max seed asub principal
  refine ⟨U,T,useed,ou,all,?_⟩
  intro P op
  obtain ⟨c,cr,cone⟩ := max P op
  exact ⟨c,cr,fun y yr cy z zr zp=>(fixed_code_degree_equivalence Z real ad dc ordS oγ wg sg rank code
    y z yr zr).mp (cone y yr cy z zr zp)⟩

#print axioms vp_actual_fixed_maximal_principal
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
