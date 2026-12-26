import ColumnZhuTraceBodyDown
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4500000

include Z ZE in
theorem zhu_earlier_coverage_down (j:FullMap M E)(d:ZhuJointCertDeck M Z)
    {R z:E.Domain}(real:Baire_d JE (j.map d.w) R)(dc:Dc_d JE (j.map d.w))(zw:E.mem z (j.map d.w))(ne:z≠j.map d.one)
    (badEq:ZhuBadRankPack ZE (j.map d.w) (j.map d.lam) (j.map d.P) (j.map d.Q) (j.map d.C)
      (j.map d.NP) (j.map d.one) (j.map d.one) (j.map d.F) (j.map d.T))
    (badStrict:ZhuBadRankPack ZE (j.map d.w) (j.map d.lam) (j.map d.P) (j.map d.Q) (j.map d.C)
      (j.map d.NP) (j.map d.one) z (j.map d.F) (j.map d.T))
    (coverage:∀r a,ZhuJointCertDeck.Hit ZE (d.image Z ZE j) r a→
      ∀b,E.mem b a→∃s,ZhuJointCertDeck.Hit ZE (d.image Z ZE j) s b):
    ∀r a,ZhuJointCertDeck.Hit Z d r a→∀b,M.mem b a→∃s,ZhuJointCertDeck.Hit Z d s b:=by
  intro r a ra b ba
  have hit:ZhuJointCertDeck.Hit ZE (d.image Z ZE j) (j.map r) (j.map a):=
    zhu_global_cert_rank_image Z ZE j d.frame ra
  obtain ⟨s,sc⟩:=coverage (j.map r) (j.map a) hit (j.map b) (j.mem.mpr ba)
  obtain ⟨t,_,tc⟩:=zhu_global_counted_rank_forward ZE Z j d.frame d.hw d.np d.ol d.words d.tree d.yf
    real dc (zhu_rank_counted ZE sc) zw ne badEq badStrict sc
  exact ⟨t,tc⟩

#print axioms zhu_earlier_coverage_down
end UltimateL.RouteCol
