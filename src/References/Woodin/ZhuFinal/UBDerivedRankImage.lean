import UBDerivedActualPrefixJoinHit
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W A : Structure.{0}} (CW : W.Models ZFC) (CA : A.Models ZFC)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "ZA" => ZFC.models_zf_l CA
local_alias "KW" => ZF.modelsKP ZW
local_alias "KA" => ZF.modelsKP ZA
local_alias "J" => kp_pair_l KW
local_alias "I" => kp_pair_l KA
include CW CA in
/-- Low-rank images in an inaccessible window are preserved without
external Acc or external well-foundedness. The original bounded
transitive carrier and injection transfer literally. -/
theorem vp_rank_image_inaccessible (k : FullMap W A)
    {ω δ V x : W.Domain} {Y : A.Domain}
    (hw : W.IsOmega ω) (above : W.mem ω δ)
    (reg : W.IsRegularCardinal J δ) (strong : W.IsStrongLimitCardinal J δ)
    (rank : V_d J δ V) (xV : W.mem x V)
    (hwA : A.IsOmega (k.map ω)) (regA : A.IsRegularCardinal I (k.map δ))
    (strongA : A.IsStrongLimitCardinal I (k.map δ)) (rankA : V_d I (k.map δ) Y) :
    A.mem (k.map x) Y := by
  obtain ⟨T,μ,tc,μδ,g,gi⟩ := (ZFC.inaccessible_hereditary_l J CW hw above reg strong rank x).mp xV
  have tt := image_transitive_l k.map k.full tc.1
  exact (ZFC.inaccessible_hereditary_l I CA hwA (k.mem.mpr above) regA strongA rankA _).mpr
    (ZF.hmem_of_transitive_l I ZA tt (k.mem.mpr tc.2.1) (k.mem.mpr μδ) ⟨k.map g,image_injection_l k.map k.inj k.full gi⟩)

#print axioms vp_rank_image_inaccessible
end UltimateL.HODSeat.RelativeDegree.Vopenka
