import ColumnZhuEarlierCoverageDown
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 5500000

include Z ZE in
/-- A genuine successful original trace in a common generic ambient
provides the real stable named starting condition in the actual
source forcing model, even if that model's native extension is a
proper full-member lower model of the ambient. -/
theorem zhu_ambient_stable_start (d:ZhuStableDeck M){G:M.Domain→Prop}
    (s:ZhuTraceGenericDeck Z d G)
    (j:FullMap (extension_l M Z d.P d.L d.P G) E)
    (all:∀a,E.IsOrdinal a→∃a₀,(extension_l M Z d.P d.L d.P G).IsOrdinal a₀∧j.map a₀=a)
    {R z:E.Domain}(real:Baire_d JE (j.map s.cert.w) R)(dc:Dc_d JE (j.map s.cert.w))
    (zw:E.mem z (j.map s.cert.w))(ne:z≠j.map s.cert.one)
    (badEq:ZhuBadRankPack ZE (j.map s.cert.w) (j.map s.cert.lam) (j.map s.cert.P) (j.map s.cert.Q) (j.map s.cert.C)
      (j.map s.cert.NP) (j.map s.cert.one) (j.map s.cert.one) (j.map s.cert.F) (j.map s.cert.T))
    (badStrict:ZhuBadRankPack ZE (j.map s.cert.w) (j.map s.cert.lam) (j.map s.cert.P) (j.map s.cert.Q) (j.map s.cert.C)
      (j.map s.cert.NP) (j.map s.cert.one) z (j.map s.cert.F) (j.map s.cert.T))
    {X:M.Domain}(fixed:ZhuFixedWitness X d.R d.x d.f d.g)
    (hit:∃a,ZhuTraceFrame.Body ZE (s.frame.image (preserves_zf_l d.order Z s.gen) ZE j) a (j.map (s.e.map X))):
    ∃p β B,M.mem p d.P∧G p∧ZhuStableLeast zhuCertTraceFormula d.P d.L d.b p d.τ d.a d.R d.x d.f d.g β B:=by
  let W:=preserves_zf_l d.order Z s.gen
  obtain ⟨a,ha⟩:=hit
  obtain ⟨a₀,X₀,oa,_,eq,yes⟩:=zhu_trace_body_down W ZE j s.cert s.frame all real dc zw ne badEq badStrict ha
  have eq':X₀=s.e.map X:=j.inj eq
  exact zhu_actual_stable_start Z d s fixed ⟨a₀,oa,eq'▸yes⟩

#print axioms zhu_ambient_stable_start
end UltimateL.RouteCol
