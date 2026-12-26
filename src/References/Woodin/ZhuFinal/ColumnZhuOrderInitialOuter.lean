import ColumnZhuClassOrderCoverage
import ColumnZhuJointTraceEarlier
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "KE" => ZF.modelsKP ZE
local_alias "J" => kp_pair_l K
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

include Z in
theorem zhu_diagram_rank_counted {w NP one d a:M.Domain}(rank:ZhuDiagramRank Z w NP one d a):
    M.CardinalLessOrEqual J a w:=by
  obtain ⟨_,D,f,dr,bij,_⟩:=rank
  obtain ⟨g,inv,_⟩:=ZF.exists_inverseBijectionWithPairs Z J bij
  exact ⟨g,inv.1.1.mono_target_l J (fun i hi=>((dr i).mp hi).1),inv.1.2⟩

include Z in
theorem zhu_rank_counted {w NP one C F T cr cd y r a:M.Domain}
    (hit:ZhuGlobalCertRank Z w NP one C F T cr cd y r a):
    M.CardinalLessOrEqual J a w:=by
  obtain ⟨d,_,rank⟩:=hit
  exact zhu_diagram_rank_counted Z rank

include Z ZE in
/-- Initial-rank closure in the true outer model. The outer real at
a certified ordinal position need not have been presumed to lie in
the relative model: counted-rank reflection via BAD proves this.
The lower model's actual earlier-rank coverage then suffices. -/
theorem zhu_order_initial_outer (j:FullMap M E)(d:ZhuJointCertDeck M Z)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧j.map a₀=a)
    (coverage:ZhuOrderCoverage Z d.w d.NP d.one d.C d.F d.T d.rmap d.dmap d.y)
    {R z:E.Domain}(real:Baire_d JE (j.map d.w) R)(dc:Dc_d JE (j.map d.w))
    (zw:E.mem z (j.map d.w))(ne:z≠j.map d.one)
    (badEq:ZhuBadRankPack ZE (j.map d.w) (j.map d.lam) (j.map d.P) (j.map d.Q) (j.map d.C)
      (j.map d.NP) (j.map d.one) (j.map d.one) (j.map d.F) (j.map d.T))
    (badStrict:ZhuBadRankPack ZE (j.map d.w) (j.map d.lam) (j.map d.P) (j.map d.Q) (j.map d.C)
      (j.map d.NP) (j.map d.one) z (j.map d.F) (j.map d.T)):
    ∀r a,ZhuGlobalCertRank ZE (j.map d.w) (j.map d.NP) (j.map d.one) (j.map d.C)
      (j.map d.F) (j.map d.T) (j.map d.rmap) (j.map d.dmap) (j.map d.y) r a→
      ∀b,E.mem b a→∃s,ZhuGlobalCertRank ZE (j.map d.w) (j.map d.NP) (j.map d.one) (j.map d.C)
        (j.map d.F) (j.map d.T) (j.map d.rmap) (j.map d.dmap) (j.map d.y) s b:=by
  intro r a hit b ba
  have oa:E.IsOrdinal a:=by obtain ⟨_,_,rr⟩:=hit;exact rr.1
  obtain ⟨a₀,_,rfl⟩:=all a oa
  obtain ⟨s,_,sc⟩:=zhu_global_counted_rank_forward ZE Z j d.frame d.hw d.np d.ol d.words d.tree d.yf real dc
    (zhu_rank_counted ZE hit) zw ne badEq badStrict hit
  obtain ⟨b₀,bb,rfl⟩:=(j.full a₀ b).mp ba
  obtain ⟨t,tc⟩:=coverage.2 s a₀ sc b₀ bb
  exact ⟨j.map t,zhu_global_cert_rank_image Z ZE j d.frame tc⟩

#print axioms zhu_diagram_rank_counted
#print axioms zhu_rank_counted
#print axioms zhu_order_initial_outer
end UltimateL.RouteCol
