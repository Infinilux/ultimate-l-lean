import ColumnZhuLocalFrame
import ColumnZhuClassOrderCoverage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {N M:Structure.{0}}(W:N.Models ZF)(Z:M.Models ZF)(e:FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'
set_option maxHeartbeats 6000000

/-- Exact local coverage, including every earlier ordinal position.
The actual outside canonical order and the lower model have exactly
the same reals in this one section; witnesses need not be shared. -/
theorem zhu_lower_order_coverage {w NP one Λ P Q C F T cr cd y:N.Domain}{R V L:M.Domain}
    (real:Baire_d J (e.map w) R)(hw:N.IsOmega w)(dc:Dc_d I w)
    (frame:ZhuGlobalCertFrame W w Λ P Q C cr cd)
    (fs:Fseq_space_d I w C F)(tree:Tree_d F T)(yf:N.IsSetFunctionFromTo I y w w)
    (wo:M.IsSetCodedWellOrder J L V)
    (sub:M.MemberSubset V R)
    (low:∀r,Fn0_d w w r→M.mem (e.map r) V)
    (up:∀r,M.mem r V→∃s,e.map s=r)
    (cover:∀r,M.mem r V→∃a,ZhuGlobalCertRank Z (e.map w) (e.map NP) (e.map one) (e.map C) (e.map F)
      (e.map T) (e.map cr) (e.map cd) (e.map y) r a)
    (sound:∀r d,M.mem r R→M.mem d R→
      ZhuGlobalCertAt Z (e.map w) (e.map C) (e.map F) (e.map T) (e.map cr) (e.map cd) (e.map y) r d→
      M.mem r V∧∃a,M.IsWellOrderCollapseValue J L V r a∧ZhuDiagramRank Z (e.map w) (e.map NP) (e.map one) d a):
    ZhuOrderCoverage W w NP one C F T cr cd y:=by
  have read {r a:M.Domain}
      (h:ZhuGlobalCertRank Z (e.map w) (e.map NP) (e.map one) (e.map C) (e.map F)
        (e.map T) (e.map cr) (e.map cd) (e.map y) r a):
      M.mem r V∧M.IsWellOrderCollapseValue J L V r a:=by
    obtain ⟨d,hit,rank⟩:=h
    obtain ⟨_,rr,dr⟩:=zhu_cert_real_inputs Z real hit
    obtain ⟨rv,b,hb,rb⟩:=sound r d rr dr hit
    exact ⟨rv,(zhu_diagram_rank_unique Z rank rb).symm▸hb⟩
  have first r (rf:Fn0_d w w r):∃a,ZhuGlobalCertRank W w NP one C F T cr cd y r a:=by
    have rv:=low r rf
    obtain ⟨a,d,hit,_⟩:=cover (e.map r) rv
    refine zhu_local_cert_coverage W Z e hw dc frame fs tree yf (fn0_function_l K rf) ⟨d,hit⟩ ?_
    intro d' hd'
    obtain ⟨_,rr,dr⟩:=zhu_cert_real_inputs Z real hd'
    obtain ⟨_,b,_,rb⟩:=sound (e.map r) d' rr dr hd'
    exact ⟨b,rb⟩
  refine ⟨first,?_⟩
  intro r a hit b ba
  have hh:=zhu_global_cert_rank_image W Z e frame hit
  obtain ⟨rv,P₀,G,pr,g,ran⟩:=read hh
  obtain ⟨s,sb⟩:=(ran (e.map b)).mp (e.mem.mpr ba)
  have sp: M.mem s P₀:=(g.2.1 s).mpr ⟨e.map b,sb⟩
  have sv:=((pr s).mp sp).1
  have bval:=g.collapseValue_of_pairMember Z J wo sp sb
  obtain ⟨s₀,eS⟩:=up s sv
  have sf:Fn0_d w w s₀:=(rq_fn_image_l W Z e.map e.inj e.full w w s₀).mpr
    (eS.symm▸(fn0_of_function_l K' ((real.2 _).mp (sub s sv))))
  obtain ⟨c,hc⟩:=first s₀ sf
  obtain ⟨_,cval⟩:=read (zhu_global_cert_rank_image W Z e frame hc)
  obtain ⟨q,_,uniq⟩:=ZF.wellOrderCollapseValue_existsUnique Z J wo s sv
  have eq:c=b:=e.inj ((uniq (e.map c) (eS▸cval)).trans (uniq (e.map b) bval).symm)
  exact ⟨s₀,eq▸hc⟩

#print axioms zhu_lower_order_coverage
end UltimateL.RouteCol
