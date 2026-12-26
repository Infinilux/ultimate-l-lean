import UBDerivedStemGenerationSource
import ColumnLCFDActualShortExtender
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
set_option maxHeartbeats 5000000

include Z in
/-- The true original local 5.35 output closes the actual finite-stem
Woodin clock supply. The Woodin is in the OD hull of the ORIGINAL stem,
and literally above its final degree's first Hartogs cutoff. -/
theorem vp_actual_stem_woodin_supply
    {w R S o D U F G B lam T0 : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w)
    (sord:∀a,M.mem a S→M.IsOrdinal a)
    (inf:LocalInfinityClause Z R) (empty:∀a,¬M.mem a o)
    (maximal:∀P,(∀a,M.mem a P→M.IsOrdinal a)→
      ∃c,M.mem c R∧∀y,M.mem y R→RelLe o c y→RelativeIncl R P S y)
    (degrees:RelDegreeSpace R S D) (martin:RelMartin R S D U)
    (space:Fseq_space_d J w D F) (graph:VpFirstGraph Z S D B G)
    (hart:M.IsHartogsNumber J lam w) (finite:Fseq_space_d J w w T0):
    VpLocalWoodinSupply Z w S G D F U lam := by
  intro s sf
  obtain ⟨A,au,rows⟩:=vp_stem_generation_source Z real ad dc sord inf empty maximal degrees martin space graph hart finite sf
  refine ⟨A,au,?_⟩
  intro d da t tf endt
  obtain ⟨x,p,q,h,xr,deg,pp,qp,dh,cap,so,do',po,good,C,hθ,θl⟩:=rows d da t tf endt
  obtain ⟨θ,eq,wood⟩:=source_actual_woodin Z C real ad dc sord xr deg qp cap so do' po good finite
  exact ⟨C.θ.val,θl,p,s,d,h,⟨pp,endt,dh,hθ⟩,θ,eq,wood⟩

#print axioms vp_actual_stem_woodin_supply
end UltimateL.HODSeat.RelativeDegree.Vopenka
