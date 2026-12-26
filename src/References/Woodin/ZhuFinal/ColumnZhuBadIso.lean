import ColumnZhuRankSpecificForward
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

/-- The target is the entire active diagram if full=one, otherwise
the strict initial segment below marker. -/
set_predicate ZhuBadTarget / zhuBadTarget_m (NP one e full marker i) in M using Z,J,Z.1 :=
  ⟪ZhuDiagActive(NP,one,e,i)∧(full=one∨ZhuDiagEdge(NP,one,e,i,marker))⟫

set_predicate ZhuBadIso / zhuBadIso_m (NP one d e full marker f g) in M using Z,J,Z.1 :=
  ⟪(∀i,ZhuDiagActive(NP,one,d,i)→∃j,ZhuBadTarget(NP,one,e,full,marker,j)∧
          rd_entry0_sat_l(i,j,f)∧rd_entry0_sat_l(j,i,g))∧
    (∀j,ZhuBadTarget(NP,one,e,full,marker,j)→∃i,ZhuDiagActive(NP,one,d,i)∧
          rd_entry0_sat_l(j,i,g)∧rd_entry0_sat_l(i,j,f))∧
    (∀i j a b,ZhuDiagActive(NP,one,d,i)→ZhuDiagActive(NP,one,d,j)→
       rd_entry0_sat_l(i,a,f)→rd_entry0_sat_l(j,b,f)→
       (ZhuDiagEdge(NP,one,d,i,j)↔ZhuDiagEdge(NP,one,e,a,b)))⟫

include Z in
theorem zhu_bad_rank_target {w NP one d b D h full marker c j v:M.Domain}
    (_np:Npair_d J w NP)(ob:M.IsOrdinal b)(dr:ZhuDiagCarrier Z w NP one d D)
    (hb:M.IsSetBijectionFromTo J h D b)
    (hr:∀i j u v,Rd_entry_d i u h→Rd_entry_d j v h→(ZhuDiagEdge Z NP one d i j↔M.mem u v))
    (cut:(full=one∧c=b)∨(full≠one∧Rd_entry_d marker c h))
    (jv:Rd_entry_d j v h):
    ZhuBadTarget Z NP one d full marker j↔M.mem v c:=by
  have jd:=hb.1.1.input_mem_of_pairMember jv
  have ja:=((dr j).mp jd).2
  rcases cut with ⟨eq,rfl⟩|⟨ne,mc⟩
  · exact ⟨fun _=>hb.1.1.output_mem_of_pairMember jv,fun _=>⟨ja,.inl (fun s=>by rw [eq])⟩⟩
  · refine ⟨fun h=>h.2.elim (fun eq=>(ne (Z.1.eq_of_same_members _ _ eq)).elim)
      (fun h=>(hr j marker v c jv mc).mp h),?_⟩
    exact fun vc=>⟨ja,.inr ((hr j marker v c jv mc).mpr vc)⟩

include Z in
/-- A true arithmetic order-isomorphism witness identifies actual
ordinal types, including the proper initial segment in strict mode. -/
theorem zhu_bad_iso_rank {w NP one d e full marker f g a b:M.Domain}
    (np:Npair_d J w NP)(ff:M.IsSetFunctionFromTo J f w w)(gf:M.IsSetFunctionFromTo J g w w)
    (rd:ZhuDiagramRank Z w NP one d a)(re:ZhuDiagramRank Z w NP one e b)
    (iso:ZhuBadIso Z NP one d e full marker f g)
    (mk:full=one∨ZhuDiagActive Z NP one e marker):
    (full=one∧a=b)∨(full≠one∧M.mem a b):=by
  obtain ⟨oa,D,k,dr,kb,kr⟩:=rd
  obtain ⟨ob,B,h,br,hb,hr⟩:=re
  have cutoff:∃c,M.IsOrdinal c∧M.MemberSubset c b∧
      ((full=one∧c=b)∨(full≠one∧Rd_entry_d marker c h)):=by
    by_cases eq:full=one
    · exact ⟨b,ob,fun _=>id,.inl ⟨eq,rfl⟩⟩
    · have ma:=mk.resolve_left eq
      obtain ⟨l,ml,lone⟩:=ma
      have mw: M.mem marker w:=(np_type_l J np ml).1
      obtain ⟨c,cb,mc⟩:=hb.1.1.2.2 marker ((br marker).mpr ⟨mw,l,ml,lone⟩)
      exact ⟨c,ob.mem cb,ob.transitive.memberSubset cb,.inr ⟨eq,mc⟩⟩
  obtain ⟨c,oc,sub,cut⟩:=cutoff
  have target {j v}(jv:Rd_entry_d j v h):ZhuBadTarget Z NP one e full marker j↔M.mem v c:=
    zhu_bad_rank_target Z np ob br hb hr cut jv
  obtainₛ (point) F,Ff,Fr:=⟪i∈D ↦ v∈c | ∃j,rd_entry0_sat_l(i,j,f)∧rd_entry0_sat_l(j,v,h)⟫ using J
  case value =>
    intro i id
    obtain ⟨j,jt,ij,ji⟩:=iso.1 i ((dr i).mp id).2
    have jB: M.mem j B:=(br j).mpr ⟨ff.output_mem_of_pairMember ij,jt.1⟩
    obtain ⟨v,vb,jv⟩:=hb.1.1.2.2 j jB
    refine ⟨v,(target jv).mp jt,⟨j,ij,jv⟩,?_⟩
    rintro u ⟨l,il,lu⟩
    obtain rfl:=ff.1.2 i j l ij il
    exact hb.1.1.1.2 j v u jv lu
  have Fb:M.IsSetBijectionFromTo J F D c:=by
    refine ⟨⟨Ff,?_⟩,?_⟩
    · intro i l v iv lv
      obtain ⟨id,j,ij,jv⟩:=(Fr i v).mp iv
      obtain ⟨ld,m,lm,mv⟩:=(Fr l v).mp lv
      have jm:=hb.1.2 j m v jv mv
      obtain ⟨p,pt,ip,pi⟩:=iso.1 i ((dr i).mp id).2
      obtain ⟨q,qt,lq,ql⟩:=iso.1 l ((dr l).mp ld).2
      have pj:=ff.1.2 i p j ip ij
      have qm:=ff.1.2 l q m lq lm
      exact gf.1.2 j i l (pj▸pi) ((qm.trans jm.symm)▸ql)
    · intro v vc
      obtain ⟨j,jB,jv⟩:=hb.2 v (sub v vc)
      have jt:ZhuBadTarget Z NP one e full marker j:=(target jv).mpr vc
      obtain ⟨i,ia,ji,ij⟩:=iso.2.1 j jt
      have id: M.mem i D:=(dr i).mpr ⟨gf.output_mem_of_pairMember ji,ia⟩
      exact ⟨i,id,(Fr i v).mpr ⟨id,j,ij,jv⟩⟩
  have newRank:ZhuDiagramRank Z w NP one d c:=by
    refine ⟨oc,D,F,dr,Fb,?_⟩
    intro i j u v iu jv
    obtain ⟨id,p,ip,pu⟩:=(Fr i u).mp iu
    obtain ⟨jd,q,jq,qv⟩:=(Fr j v).mp jv
    exact (iso.2.2 i j p q ((dr i).mp id).2 ((dr j).mp jd).2 ip jq).trans
      (hr p q u v pu qv)
  have same:a=c:=zhu_diagram_rank_unique Z ⟨oa,D,k,dr,kb,kr⟩ newRank
  rcases cut with ⟨eq,rfl⟩|⟨ne,mc⟩
  · exact .inl ⟨eq,same⟩
  · exact .inr ⟨ne,same.symm▸hb.1.1.output_mem_of_pairMember mc⟩

#print axioms zhu_bad_rank_target
#print axioms zhu_bad_iso_rank
end UltimateL.RouteCol
