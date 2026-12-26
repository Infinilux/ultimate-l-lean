import ColumnZhuLocalDiagramRank
import ColumnZhuGoodOrderPartialUnique
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

def ZhuGoodOrderSource (w R A NP one C F T cr cd:M.Domain):Prop:=
  ∀y U,M.mem y R→Seed (M:=M) A y U→
    ∃V L,M.IsSetCodedWellOrder J L V∧
      (∀r,M.mem r V↔M.mem r R∧La_d U r)∧
      (∀r,M.mem r V→∃a,ZhuGlobalCertRank Z w NP one C F T cr cd y r a)∧
      (∀r d,M.mem r R→M.mem d R→ZhuGlobalCertAt Z w C F T cr cd y r d→
        M.mem r V∧∃a,M.IsWellOrderCollapseValue J L V r a∧ZhuDiagramRank Z w NP one d a)

include Z in
theorem zhu_cert_real_inputs {w R C F T cr cd y r d:M.Domain}(real:Baire_d J w R)
    (hit:ZhuGlobalCertAt Z w C F T cr cd y r d):
    M.mem y R∧M.mem r R∧M.mem d R:=by
  obtain ⟨_,_,_,yp,rf,df,_,_⟩:=hit
  exact ⟨(real.2 _).mpr yp.1,(real.2 _).mpr rf,(real.2 _).mpr df⟩

include Z in
theorem zhu_good_order_properties {w R A NP one C F T cr cd:M.Domain}
    (real:Baire_d J w R)(src:ZhuGoodOrderSource Z w R A NP one C F T cr cd):
    (∀y r d,ZhuGlobalCertAt Z w C F T cr cd y r d→∃a,ZhuDiagramRank Z w NP one d a)∧
    (∀y r s a,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→ZhuGlobalCertRank Z w NP one C F T cr cd y s a→r=s)∧
    (∀y r a b,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→ZhuGlobalCertRank Z w NP one C F T cr cd y r b→a=b)∧
    (∀y r a b,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→M.mem b a→
      ∃s,ZhuGlobalCertRank Z w NP one C F T cr cd y s b):=by
  have read {y U V L:M.Domain}(yr:M.mem y R)(su:Seed (M:=M) A y U)
      (vr:∀r,M.mem r V↔M.mem r R∧La_d U r)
      (sound:∀r d,M.mem r R→M.mem d R→ZhuGlobalCertAt Z w C F T cr cd y r d→
        M.mem r V∧∃a,M.IsWellOrderCollapseValue J L V r a∧ZhuDiagramRank Z w NP one d a)
      {r a:M.Domain}(h:ZhuGlobalCertRank Z w NP one C F T cr cd y r a):
      M.mem r V∧M.IsOrdinal a∧M.IsWellOrderCollapseValue J L V r a:=by
    obtain ⟨d,hit,rank⟩:=h
    obtain ⟨_,rr,dr⟩:=zhu_cert_real_inputs Z real hit
    obtain ⟨rv,b,hb,rb⟩:=sound r d rr dr hit
    have eq:=zhu_diagram_rank_unique Z rank rb
    exact ⟨rv,rank.1,eq.symm▸hb⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro y r d hit
    obtain ⟨yr,rr,dr⟩:=zhu_cert_real_inputs Z real hit
    obtain ⟨U,su⟩:=seed_exists Z A y
    obtain ⟨V,L,_,_,_,sound⟩:=src y U yr su
    obtain ⟨_,a,_,ra⟩:=sound r d rr dr hit
    exact ⟨a,ra⟩
  · intro y r s a h h'
    have hh:=h
    obtain ⟨d,hit,_⟩:=hh
    have yr:=(zhu_cert_real_inputs Z real hit).1
    obtain ⟨U,su⟩:=seed_exists Z A y
    obtain ⟨V,L,wo,vr,_,sound⟩:=src y U yr su
    obtain ⟨rv,oa,ra⟩:=read yr su vr sound h
    obtain ⟨sv,_,sa⟩:=read yr su vr sound h'
    exact vp_good_true_index_unique Z oa wo.linear rv sv ra sa
  · intro y r a b h h'
    have hh:=h
    obtain ⟨d,hit,_⟩:=hh
    have yr:=(zhu_cert_real_inputs Z real hit).1
    obtain ⟨U,su⟩:=seed_exists Z A y
    obtain ⟨V,L,wo,vr,_,sound⟩:=src y U yr su
    obtain ⟨rv,_,ra⟩:=read yr su vr sound h
    obtain ⟨_,_,rb⟩:=read yr su vr sound h'
    obtain ⟨c,_,uniq⟩:=ZF.wellOrderCollapseValue_existsUnique Z J wo r rv
    exact (uniq a ra).trans (uniq b rb).symm
  · intro y r a b h ba
    have hh:=h
    obtain ⟨d,hit,_⟩:=hh
    have yr:=(zhu_cert_real_inputs Z real hit).1
    obtain ⟨U,su⟩:=seed_exists Z A y
    obtain ⟨V,L,wo,vr,cover,sound⟩:=src y U yr su
    obtain ⟨rv,_,P,G,pr,g,ran⟩:=read yr su vr sound h
    obtain ⟨s,sb⟩:=(ran b).mp ba
    have sp: M.mem s P:=(g.2.1 s).mpr ⟨b,sb⟩
    have sv:=((pr s).mp sp).1
    have vb:=g.collapseValue_of_pairMember Z J wo sp sb
    obtain ⟨c,hc⟩:=cover s sv
    obtain ⟨_,_,vc⟩:=read yr su vr sound hc
    obtain ⟨q,_,uniq⟩:=ZF.wellOrderCollapseValue_existsUnique Z J wo s sv
    have eq: c=b:=(uniq c vc).trans (uniq b vb).symm
    exact ⟨s,eq▸hc⟩

#print axioms zhu_good_order_properties
end UltimateL.RouteCol
