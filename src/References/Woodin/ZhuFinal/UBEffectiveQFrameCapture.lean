import UBEffectiveQFramePins
import ColumnZhuGTGTraceRankDown
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

include Z in
/-- Actual original analytic source supplies every fixed extra
truth, including two genuine construction stage ordinals. -/
theorem eff_actual_frame_density_pins
    {w R z H h F idx L A NP D b C U P O Q V k o:M.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C U P O Q V k)
    (ow:M.mem o w):
    ∃α β,EffQFrameLaw Z w z H h F idx NP o∧EffQLowPins z H h α β∧
      EffQDenseTests Z w R H F NP Q V:=by
  have fr:=eff_Q_frame_law_source Z src ow
  obtain ⟨α,β,ps⟩:=eff_Q_low_pins_exists
    (eff_Q_low_base_source Z src src.zw)
  exact ⟨α,β,fr,ps,eff_Q_dense_source Z src⟩

include Z ZE in
/-- All three finite actual source truths are forwarded into the
true ambient full collapse through the actual original full map. -/
theorem eff_Q_frame_density_image (e:FullMap M E)
    {w R z H h F idx NP o Q V α β:M.Domain}
    (hw:M.IsOmega w)
    (typed:∀r,M.mem r R→M.IsSetFunctionFromTo J r w w)
    (fr:EffQFrameLaw Z w z H h F idx NP o)
    (ps:EffQLowPins z H h α β)
    (tests:EffQDenseTests Z w R H F NP Q V):
    EffQFrameLaw ZE (e.map w) (e.map z) (e.map H) (e.map h) (e.map F) (e.map idx) (e.map NP) (e.map o)∧
    EffQLowPins (e.map z) (e.map H) (e.map h) (e.map α) (e.map β)∧
    EffQDenseTests ZE (e.map w) (e.map R) (e.map H) (e.map F) (e.map NP) (e.map Q) (e.map V):=by
  exact ⟨eff_Q_frame_law_image Z ZE e hw fr,eff_Q_low_pins_image Z ZE e ps,
    (eff_Q_dense_image Z ZE e hw typed fr.2.2.2.2.2.1 fr.2.2.2.2.2.2.1).mp tests⟩

include Z ZE in
/-- Exact high-rank source recovery. The native lower domain
contains the checked objects and literally the two construction
ordinals; all density and trace facts come from the actual upper
domain, not an assumption of AD in the evaluated rank. -/
theorem eff_Q_literal_source_rank_down (e:FullMap M E)
    {w R z H h F idx NP o Q V τ p α β:M.Domain}
    (hw:M.IsOmega w)
    (typed:∀r,M.mem r R→M.IsSetFunctionFromTo J r w w)(ne:∃r,M.mem r R)
    (fr:EffQFrameLaw ZE (e.map w) (e.map z) (e.map H) (e.map h) (e.map F) (e.map idx) (e.map NP) (e.map o))
    (ps:EffQLowPins (e.map z) (e.map H) (e.map h) (e.map α) (e.map β))
    (tests:EffQDenseTests ZE (e.map w) (e.map R) (e.map H) (e.map F) (e.map NP) (e.map Q) (e.map V))
    (tr:ZhuGTGTraceLaw ZE (e.map w) (e.map H) (e.map h) (e.map R) (e.map F) (e.map NP)
      (e.map idx) (e.map o) (e.map Q) (e.map V) (e.map τ) (e.map p))
    (join:∀a b,M.mem a R→M.mem b R→∃u,M.mem u R∧RelLe z a u∧RelLe z b u)
    (closure:∀u U a,M.mem u R→Seed (M:=M) z u U→La_d U a→Fn0_d w w a→M.mem a R):
    EffLiteralQSource Z w R z H h F idx NP o Q V τ:=by
  have low:=eff_Q_frame_law_down Z ZE e hw fr ps
  have np:=low.2.2.2.2.2.1
  have space:=low.2.2.2.2.2.2.1
  exact eff_Q_literal_source_of_frame Z hw typed ne low join closure
    ((eff_Q_dense_image Z ZE e hw typed np space).mpr tests)
    (zhu_gtg_trace_law_down ZE Z e typed np tr)

#print axioms eff_actual_frame_density_pins
#print axioms eff_Q_frame_density_image
#print axioms eff_Q_literal_source_rank_down
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
