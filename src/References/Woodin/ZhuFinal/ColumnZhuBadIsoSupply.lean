import ColumnZhuBadIso
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
theorem zhu_bad_iso_supply {w NP one d e full marker z a b B h:M.Domain}
    (np:Npair_d J w NP)(zw:M.mem z w)
    (rd:ZhuDiagramRank Z w NP one d a)
    (ob:M.IsOrdinal b)(br:ZhuDiagCarrier Z w NP one e B)
    (hb:M.IsSetBijectionFromTo J h B b)
    (hr:∀i j u v,Rd_entry_d i u h→Rd_entry_d j v h→(ZhuDiagEdge Z NP one e i j↔M.mem u v))
    (cut:(full=one∧a=b)∨(full≠one∧Rd_entry_d marker a h)):
    ∃f g,M.IsSetFunctionFromTo J f w w∧M.IsSetFunctionFromTo J g w w∧
      ZhuBadIso Z NP one d e full marker f g∧(full=one∨ZhuDiagActive Z NP one e marker):=by
  obtain ⟨oa,D,k,dr,kb,kr⟩:=rd
  have sub:M.MemberSubset a b:=by
    rcases cut with ⟨_,eq⟩|⟨_,ma⟩
    · exact fun v va=>eq▸va
    · exact ob.transitive.memberSubset (hb.1.1.output_mem_of_pairMember ma)
  have target {j v}(jv:Rd_entry_d j v h):ZhuBadTarget Z NP one e full marker j↔M.mem v a:=
    zhu_bad_rank_target Z np ob br hb hr cut jv
  have sourceActive {i}(ia:ZhuDiagActive Z NP one d i):M.mem i D:=by
    obtain ⟨m,im,mi⟩:=ia
    exact (dr i).mpr ⟨(np_type_l J np im).1,m,im,mi⟩
  have targetActive {j}(jt:ZhuBadTarget Z NP one e full marker j):M.mem j B:=by
    obtain ⟨m,jm,mi⟩:=jt.1
    exact (br j).mpr ⟨(np_type_l J np jm).1,jt.1⟩
  obtainₛ (point) f,ff,fr:=⟪i∈w ↦ j∈w | (∃v,rd_entry0_sat_l(i,v,k)∧rd_entry0_sat_l(j,v,h))∨(i∉D∧j=z)⟫ using J
  case value =>
    intro i iw
    by_cases id:M.mem i D
    · obtain ⟨v,va,iv⟩:=kb.1.1.2.2 i id
      obtain ⟨j,jB,jv⟩:=hb.2 v (sub v va)
      refine ⟨j,((br j).mp jB).1,.inl ⟨v,iv,jv⟩,?_⟩
      rintro l (⟨u,iu,lu⟩|⟨no,_⟩)
      · obtain rfl:=kb.1.1.1.2 i v u iv iu
        exact hb.1.2 j l v jv lu
      · exact (no id).elim
    · refine ⟨z,zw,.inr ⟨id,rfl⟩,?_⟩
      rintro l (⟨u,iu,lu⟩|⟨_,eq⟩)
      · exact (id (kb.1.1.input_mem_of_pairMember iu)).elim
      · exact eq.symm
  obtainₛ (point) g,gf,gr:=⟪j∈w ↦ i∈w | (∃v,rd_entry0_sat_l(i,v,k)∧rd_entry0_sat_l(j,v,h))∨
    ((¬ZhuBadTarget(NP,one,e,full,marker,j))∧i=z)⟫ using J
  case value =>
    intro j jw
    by_cases jt:ZhuBadTarget Z NP one e full marker j
    · obtain ⟨v,vb,jv⟩:=hb.1.1.2.2 j (targetActive jt)
      obtain ⟨i,id,iv⟩:=kb.2 v ((target jv).mp jt)
      refine ⟨i,((dr i).mp id).1,.inl ⟨v,iv,jv⟩,?_⟩
      rintro l (⟨u,lu,ju⟩|⟨no,_⟩)
      · obtain rfl:=hb.1.1.1.2 j v u jv ju
        exact kb.1.2 i l v iv lu
      · exact (no jt).elim
    · refine ⟨z,zw,.inr ⟨jt,rfl⟩,?_⟩
      rintro l (⟨u,lu,ju⟩|⟨_,eq⟩)
      · exact (jt ((target ju).mpr (kb.1.1.output_mem_of_pairMember lu))).elim
      · exact eq.symm
  refine ⟨f,g,ff,gf,⟨?_,?_,?_⟩,?_⟩
  · intro i ia
    have id:=sourceActive ia
    obtain ⟨v,va,iv⟩:=kb.1.1.2.2 i id
    obtain ⟨j,jB,jv⟩:=hb.2 v (sub v va)
    have jt:ZhuBadTarget Z NP one e full marker j:=(target jv).mpr va
    exact ⟨j,jt,(fr i j).mpr ⟨((dr i).mp id).1,.inl ⟨v,iv,jv⟩⟩,
      (gr j i).mpr ⟨((br j).mp jB).1,.inl ⟨v,iv,jv⟩⟩⟩
  · intro j jt
    have jB:=targetActive jt
    obtain ⟨v,vb,jv⟩:=hb.1.1.2.2 j jB
    obtain ⟨i,id,iv⟩:=kb.2 v ((target jv).mp jt)
    exact ⟨i,((dr i).mp id).2,(gr j i).mpr ⟨((br j).mp jB).1,.inl ⟨v,iv,jv⟩⟩,
      (fr i j).mpr ⟨((dr i).mp id).1,.inl ⟨v,iv,jv⟩⟩⟩
  · intro i j p q ia ja ip jq
    have id:=sourceActive ia
    have jd:=sourceActive ja
    have h1:∃v,Rd_entry_d i v k∧Rd_entry_d p v h:=(((fr i p).mp ip).2).elim (fun x=>x)
      (fun x=>(x.1 id).elim)
    have h2:∃v,Rd_entry_d j v k∧Rd_entry_d q v h:=(((fr j q).mp jq).2).elim (fun x=>x)
      (fun x=>(x.1 jd).elim)
    obtain ⟨u,iu,pu⟩:=h1
    obtain ⟨v,jv,qv⟩:=h2
    exact (kr i j u v iu jv).trans (hr p q u v pu qv).symm
  · rcases cut with ⟨eq,_⟩|⟨_,ma⟩
    · exact .inl eq
    · exact .inr ((br marker).mp (hb.1.1.input_mem_of_pairMember ma)).2

include Z in
theorem zhu_bad_iso_equal_supply {w NP one z d e a:M.Domain}
    (np:Npair_d J w NP)(zw:M.mem z w)
    (rd:ZhuDiagramRank Z w NP one d a)(re:ZhuDiagramRank Z w NP one e a):
    ∃f g,M.IsSetFunctionFromTo J f w w∧M.IsSetFunctionFromTo J g w w∧
      ZhuBadIso Z NP one d e one z f g:=by
  obtain ⟨ob,B,h,br,hb,hr⟩:=re
  obtain ⟨f,g,ff,gf,iso,_⟩:=zhu_bad_iso_supply Z np zw rd ob br hb hr
    (full:=one) (marker:=z) (.inl ⟨rfl,rfl⟩)
  exact ⟨f,g,ff,gf,iso⟩

include Z in
theorem zhu_bad_iso_strict_supply {w NP one z d e a b:M.Domain}
    (np:Npair_d J w NP)(zw:M.mem z w)(ne:z≠one)
    (rd:ZhuDiagramRank Z w NP one d a)(re:ZhuDiagramRank Z w NP one e b)(ab:M.mem a b):
    ∃marker f g,M.mem marker w∧M.IsSetFunctionFromTo J f w w∧M.IsSetFunctionFromTo J g w w∧
      ZhuBadIso Z NP one d e z marker f g∧ZhuDiagActive Z NP one e marker:=by
  obtain ⟨ob,B,h,br,hb,hr⟩:=re
  obtain ⟨marker,mB,ma⟩:=hb.2 a ab
  obtain ⟨f,g,ff,gf,iso,act⟩:=zhu_bad_iso_supply Z np zw rd ob br hb hr
    (full:=z) (.inr ⟨ne,ma⟩)
  exact ⟨marker,f,g,((br marker).mp mB).1,ff,gf,iso,act.resolve_left ne⟩

#print axioms zhu_bad_iso_supply
#print axioms zhu_bad_iso_equal_supply
#print axioms zhu_bad_iso_strict_supply
end UltimateL.RouteCol
