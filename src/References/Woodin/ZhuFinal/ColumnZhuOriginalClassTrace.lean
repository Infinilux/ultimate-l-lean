import ColumnZhuGroundClassCode
import ColumnZhuOriginalGoodSource
import UBEffectiveActualSource
import UBMaximalTraceCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective UltimateL.RouteOrdGame UltimateL.Intro.Remark44.Bounded
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 6000000

include Z in
theorem zhu_effective_low_inclusion {w R θ z H h F idx L A N D b C μ P O Q V k:M.Domain}
    (eff:EffCommonAnalyticSource Z w R z H h F idx L A N D b C μ P O Q V k)
    (good:ZhuOriginalGoodData Z w R θ z):
    ∀y x d q,M.mem y R→M.mem x R→Rd_entry_d y d b→Rd_entry_d x q b→Rd_entry_d d q C→
      RelLe good.S' y x:=by
  intro y x d q yr xr yd xq dq
  obtain ⟨T,tx⟩:=seed_exists Z z x
  have Hx:RelLe z H x:=(rel_le_seed Z tx).mpr (eff.low x T xr tx).1
  have le:VpRudLe w H y x:=(eff_degree_subset Z eff.real.1 yr ((eff.br y d).mp yd).2 ((eff.br x q).mp xq).2).mp
    ((eff.cr d q).mp dq).2.2
  have yx:RelLe z y x:=eff_low Z eff.real.1 Hx le
  obtain ⟨T',tx'⟩:=seed_exists Z good.S' x
  have zh:=la_ordinal_l T' (ZF.models_kpi_l Z) tx'.transitive (Structure.IsOrdinal.of_no_members eff.ze)
  exact (rel_le_seed Z tx').mpr (seed_mono_both Z tx zh (tx'.contains_right Z) tx'.transitive ((rel_le_seed Z tx).mp yx))

include Z ZE in
/-- Original fixed trace capture in the genuine shifted-ordinal
relative class. It uses the actual maximal augmentation from the
old high branch and the actual effective generic, not a chosen
positive chart or a generic new successful payoff. -/
theorem zhu_original_class_trace {e:FullMap M E}
    {w R θ z H₀ h F idx L A N D b C μ P O Q V k X:M.Domain}{H r:E.Domain}
    (eff:EffCommonAnalyticSource Z w R z H₀ h F idx L A N D b C μ P O Q V k)
    (good:ZhuOriginalGoodData Z w R θ z)
    (base:ZhuClassBase Z e w R good.S' D b C μ P O z H)
    (code:ZhuGroundClassCode Z w R good.S' D b C μ z)
    (ad:AD_d J)(inf:LocalInfinityClause Z R)(sub:M.MemberSubset X R)
    (rr:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (rd:∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧∃p,E.mem (e.map p) H∧∀x,M.mem x p→Rd_entry_d n v x):
    ∃a,(∀T,Seed (M:=E) (e.map code.U) r T→La_d T a)∧
      ∀y,M.mem y R→(E.mem (e.map y) a↔M.mem y X):=by
  obtain ⟨c,cr,cap⟩:=vp_maximal_computes_all_traces Z base.real ad base.dc good.ordS' inf good.maxS' X sub
  have capture x T d a (xr:M.mem x R)(cx:RelLe good.S' c x)(seed:Seed (M:=M) good.S' x T)
      (deg:RelDegree R good.S' x d)(law:∀y,M.mem y a↔M.mem y X∧M.mem y d):La_d T a:=by
    obtain ⟨U,su⟩:=seed_exists Z good.S' d
    exact (relative_degree_factor Z base.real xr seed deg su a).mpr (cap x d U a xr cx deg su law)
  exact zhu_actual_trace_capture Z ZE e base.real base.dc base.data base.ul base.cc base.cone
    (zhu_effective_low_inclusion Z eff good) base.ord code.og base.oe code.ordγ code.wg code.sg cr base.pc base.order
    base.hsub base.gen code.space code.ordδ code.inv code.kf code.ko code.gspace code.qf code.qr code.kr code.code rr rd capture

#print axioms zhu_effective_low_inclusion
#print axioms zhu_original_class_trace
end UltimateL.RouteCol
