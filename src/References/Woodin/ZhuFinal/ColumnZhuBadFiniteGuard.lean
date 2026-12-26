import ColumnZhuBadIsoSupply
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

set_predicate ZhuBadActiveForward / zhuBadActiveForward_m (NP one d e f) in M using Z,J,Z.1 :=
  ⟪∀i j k c,ZhuDiagActive(NP,one,d,i)→rd_entry0_sat_l(i,j,f)→Np_d(NP,j,j,k)→
    rd_entry0_sat_l(k,c,e)→c=one⟫
set_predicate ZhuBadCutForward / zhuBadCutForward_m (NP one d e full marker f) in M using Z,J,Z.1 :=
  ⟪∀i j k c,ZhuDiagActive(NP,one,d,i)→rd_entry0_sat_l(i,j,f)→Np_d(NP,j,marker,k)→
    rd_entry0_sat_l(k,c,e)→full≠one→(j≠marker∧c=one)⟫
set_predicate ZhuBadLeftInverse / zhuBadLeftInverse_m (NP one d f g) in M using Z,J,Z.1 :=
  ⟪∀i j k,ZhuDiagActive(NP,one,d,i)→rd_entry0_sat_l(i,j,f)→rd_entry0_sat_l(j,k,g)→k=i⟫
set_predicate ZhuBadRightActive / zhuBadRightActive_m (NP one d e full marker g) in M using Z,J,Z.1 :=
  ⟪∀j i k c,ZhuBadTarget(NP,one,e,full,marker,j)→rd_entry0_sat_l(j,i,g)→
    Np_d(NP,i,i,k)→rd_entry0_sat_l(k,c,d)→c=one⟫
set_predicate ZhuBadRightInverse / zhuBadRightInverse_m (NP one e full marker f g) in M using Z,J,Z.1 :=
  ⟪∀j i k,ZhuBadTarget(NP,one,e,full,marker,j)→rd_entry0_sat_l(j,i,g)→rd_entry0_sat_l(i,k,f)→k=j⟫
set_predicate ZhuBadOrder / zhuBadOrder_m (NP one d e f) in M using Z,J,Z.1 :=
  ⟪∀i j p q k l c v,ZhuDiagActive(NP,one,d,i)→ZhuDiagActive(NP,one,d,j)→
    rd_entry0_sat_l(i,p,f)→rd_entry0_sat_l(j,q,f)→Np_d(NP,i,j,k)→Np_d(NP,p,q,l)→
    rd_entry0_sat_l(k,c,d)→rd_entry0_sat_l(l,v,e)→i≠j→(c=one↔v=one)⟫
set_predicate ZhuBadMarker / zhuBadMarker_m (NP one e full marker) in M using Z,J,Z.1 :=
  ⟪∀k c,Np_d(NP,marker,marker,k)→rd_entry0_sat_l(k,c,e)→full≠one→c=one⟫
set_predicate ZhuBadRoot / zhuBadRoot_m (one full marker r s) in M :=
  ⟪∀i c v,rd_entry0_sat_l(i,c,r)→rd_entry0_sat_l(i,v,s)→
    ((full=one∧i=marker→c≠v)∧(full≠one→c=v))⟫

set_predicate ZhuBadFiniteGuard / zhuBadFiniteGuard_m (NP one d e full marker f g r s) in M using Z,J,Z.1 :=
  ⟪ZhuBadActiveForward(NP,one,d,e,f)∧ZhuBadCutForward(NP,one,d,e,full,marker,f)∧
    ZhuBadLeftInverse(NP,one,d,f,g)∧ZhuBadRightActive(NP,one,d,e,full,marker,g)∧
    ZhuBadRightInverse(NP,one,e,full,marker,f,g)∧ZhuBadOrder(NP,one,d,e,f)∧
    ZhuBadMarker(NP,one,e,full,marker)∧ZhuBadRoot(one,full,marker,r,s)⟫

include Z in
/-- Exact full arithmetic guard; the two BAD modes are the distinct
root/equal-rank mode and the equal-root/proper-initial-segment mode. -/
theorem zhu_bad_full_guard_read {w NP one d e full marker f g r s:M.Domain}
    (np:Npair_d J w NP)(mw:M.mem marker w)
    (df:M.IsSetFunctionFromTo J d w w)(ef:M.IsSetFunctionFromTo J e w w)
    (ff:M.IsSetFunctionFromTo J f w w)(gf:M.IsSetFunctionFromTo J g w w)
    (rf:M.IsSetFunctionFromTo J r w w)(sf:M.IsSetFunctionFromTo J s w w)
    (guard:ZhuBadFiniteGuard Z NP one d e full marker f g r s):
    ZhuBadIso Z NP one d e full marker f g∧
      (full=one∨ZhuDiagActive Z NP one e marker)∧
      ((full=one→r≠s)∧(full≠one→r=s)):=by
  obtain ⟨act,cut,linv,ract,rinv,order,mark,root⟩:=guard
  have aw {i d}(ia:ZhuDiagActive Z NP one d i):M.mem i w:=by
    obtain ⟨k,ik,ko⟩:=ia
    exact (np_type_l J np ik).1
  have forward i j (ia:ZhuDiagActive Z NP one d i)(ij:Rd_entry_d i j f):
      ZhuBadTarget Z NP one e full marker j:=by
    have jw:=ff.output_mem_of_pairMember ij
    obtain ⟨k,kw,jk⟩:=np_total_l J np jw jw
    obtain ⟨c,cw,kc⟩:=ef.2.2 k kw
    have ja:ZhuDiagActive Z NP one e j:=⟨k,jk,(Z.1.eq_of_same_members _ _ (act i j k c ia ij jk kc))▸kc⟩
    refine ⟨ja,?_⟩
    by_cases eq:full=one
    · exact .inl (fun q=>by rw [eq])
    · obtain ⟨l,lw,jm⟩:=np_total_l J np jw mw
      obtain ⟨v,vw,lv⟩:=ef.2.2 l lw
      obtain ⟨ne,vo⟩:=cut i j l v ia ij jm lv (fun h=>eq (Z.1.eq_of_same_members _ _ h))
      exact .inr ⟨ne,l,jm,(Z.1.eq_of_same_members _ _ vo)▸lv⟩
  have backward j i (jt:ZhuBadTarget Z NP one e full marker j)(ji:Rd_entry_d j i g):
      ZhuDiagActive Z NP one d i:=by
    have iw:=gf.output_mem_of_pairMember ji
    obtain ⟨k,kw,ik⟩:=np_total_l J np iw iw
    obtain ⟨c,cw,kc⟩:=df.2.2 k kw
    exact ⟨k,ik,(Z.1.eq_of_same_members _ _ (ract j i k c jt ji ik kc))▸kc⟩
  have inverse i j (ia:ZhuDiagActive Z NP one d i)(ij:Rd_entry_d i j f):Rd_entry_d j i g:=by
    obtain ⟨k,kw,jk⟩:=gf.2.2 j (ff.output_mem_of_pairMember ij)
    exact Z.1.eq_of_same_members _ _ (linv i j k ia ij jk)▸jk
  have inverse' j i (jt:ZhuBadTarget Z NP one e full marker j)(ji:Rd_entry_d j i g):Rd_entry_d i j f:=by
    obtain ⟨k,kw,ik⟩:=ff.2.2 i (gf.output_mem_of_pairMember ji)
    exact Z.1.eq_of_same_members _ _ (rinv j i k jt ji ik)▸ik
  have comp i j p q (ia:ZhuDiagActive Z NP one d i)(ja:ZhuDiagActive Z NP one d j)
      (ip:Rd_entry_d i p f)(jq:Rd_entry_d j q f):ZhuDiagEdge Z NP one d i j↔ZhuDiagEdge Z NP one e p q:=by
    have iw:=aw ia
    have jw:=aw ja
    obtain ⟨k,kw,ijk⟩:=np_total_l J np iw jw
    obtain ⟨l,lw,pql⟩:=np_total_l J np (ff.output_mem_of_pairMember ip) (ff.output_mem_of_pairMember jq)
    obtain ⟨c,cw,kc⟩:=df.2.2 k kw
    obtain ⟨v,vw,lv⟩:=ef.2.2 l lw
    have eq:(i=j↔p=q):=⟨fun eq=>ff.1.2 i p q ip (eq.symm▸jq),
      fun eq=>gf.1.2 p i j (inverse i p ia ip) (eq.symm▸inverse j q ja jq)⟩
    constructor
    · rintro ⟨ne,k',ijk',ko⟩
      obtain rfl:=np_unique_l J np ijk ijk'
      have ceq:=df.1.2 k c one kc ko
      have v1:= (order i j p q k l c v ia ja ip jq ijk pql kc lv ne).mp (fun t=>by rw [ceq])
      exact ⟨fun same=>ne (fun t=>by rw [eq.mpr (Z.1.eq_of_same_members _ _ same)]),
        l,pql,(Z.1.eq_of_same_members _ _ v1)▸lv⟩
    · rintro ⟨ne,l',pql',lo⟩
      obtain rfl:=np_unique_l J np pql pql'
      have veq:=ef.1.2 l v one lv lo
      have ne':¬∀t,M.mem t i↔M.mem t j:=fun h=>ne (fun t=>by rw [eq.mp (Z.1.eq_of_same_members _ _ h)])
      have c1:=(order i j p q k l c v ia ja ip jq ijk pql kc lv ne').mpr (fun t=>by rw [veq])
      exact ⟨ne',k,ijk,(Z.1.eq_of_same_members _ _ c1)▸kc⟩
  refine ⟨⟨?_,?_,comp⟩,?_,?_⟩
  · intro i ia
    obtain ⟨j,jw,ij⟩:=ff.2.2 i (aw ia)
    exact ⟨j,forward i j ia ij,ij,inverse i j ia ij⟩
  · intro j jt
    obtain ⟨i,iw,ji⟩:=gf.2.2 j (aw jt.1)
    exact ⟨i,backward j i jt ji,ji,inverse' j i jt ji⟩
  · by_cases eq:full=one
    · exact .inl eq
    · obtain ⟨k,kw,mk⟩:=np_total_l J np mw mw
      obtain ⟨c,cw,kc⟩:=ef.2.2 k kw
      exact .inr ⟨k,mk,(Z.1.eq_of_same_members _ _ (mark k c mk kc (fun h=>eq (Z.1.eq_of_same_members _ _ h))))▸kc⟩
  · constructor
    · intro eq rs
      obtain ⟨c,cw,mc⟩:=rf.2.2 marker mw
      have eqm:∀x,M.mem x full↔M.mem x one:=fun x=>by rw [eq]
      exact ((root marker c c mc (rs▸mc)).1 ⟨eqm,fun _=>Iff.rfl⟩) (fun _=>Iff.rfl)
    · intro ne
      apply rf.1.1.eq_of_pairMember_iff Z.1 sf.1.1
      intro i c
      constructor
      · intro ic
        obtain ⟨v,vw,iv⟩:=sf.2.2 i (rf.input_mem_of_pairMember ic)
        exact (Z.1.eq_of_same_members _ _ ((root i c v ic iv).2 (fun h=>ne (Z.1.eq_of_same_members _ _ h)))).symm▸iv
      · intro ic
        obtain ⟨v,vw,iv⟩:=rf.2.2 i (sf.input_mem_of_pairMember ic)
        exact (Z.1.eq_of_same_members _ _ ((root i v c iv ic).2 (fun h=>ne (Z.1.eq_of_same_members _ _ h))))▸iv

#print axioms zhu_bad_full_guard_read
end UltimateL.RouteCol
