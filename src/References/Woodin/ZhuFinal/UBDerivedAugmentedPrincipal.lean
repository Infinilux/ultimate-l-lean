import UBDerivedActualPrikryWoodinsExact
import ColumnZhuMaximalAugment
import UBEffectiveNamedSource
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteOrdGame
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteCol.LCFD
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5500000

include Z in
/-- Retain the exact maximal principal model while making one actual
ordinal parameter recoverable from the inverse HOD parameter. -/
theorem vp_augmented_maximal_principal {w R z S U T0:M.Domain}
    (real:Baire_d J w R)
    (so:∀a,M.mem a S→M.IsOrdinal a)(uo:∀a,M.mem a U→M.IsOrdinal a)
    (max:∀P,(∀a,M.mem a P→M.IsOrdinal a)→∃c,M.mem c R∧∀x,M.mem x R→RelLe z c x→RelativeIncl R P S x)
    (seed:Seed (M:=M) S R T0)(all:∀a,La_d T0 a):
    ∃C T,Seed (M:=M) C R T∧(∀a,M.mem a C→M.IsOrdinal a)∧(∀a,La_d T a)∧VpPairPacket Z C S U∧
      ∀P,(∀a,M.mem a P→M.IsOrdinal a)→∃c,M.mem c R∧∀x,M.mem x R→RelLe z c x→RelativeIncl R P C x:=by
  obtain ⟨C,co,pack⟩:=zhu_arbitrary_ordinal_pair Z real.1 so uo
  obtain ⟨T,st⟩:=seed_exists Z C R
  have full:∀a,La_d T a:=fun a=>seed_mono_both Z seed (zhu_pair_local_components Z pack st).1
    (st.contains_right Z) st.transitive (all a)
  refine ⟨C,T,st,co,full,pack,?_⟩
  intro P po
  obtain ⟨c,cr,incl⟩:=max P po
  refine ⟨c,cr,fun x xr cx y yr py=>?_⟩
  obtain ⟨A,sa⟩:=seed_exists Z S x
  obtain ⟨B,sb⟩:=seed_exists Z C x
  exact (rel_le_seed Z sb).mpr (seed_mono_both Z sa (zhu_pair_local_components Z pack sb).1
      (sb.contains_right Z) sb.transitive ((rel_le_seed Z sa).mp (incl x xr cx y yr py)))

#print axioms vp_augmented_maximal_principal
end UltimateL.HODSeat.RelativeDegree.Vopenka
