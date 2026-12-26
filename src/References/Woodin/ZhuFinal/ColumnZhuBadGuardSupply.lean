import ColumnZhuBadFiniteGuard
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4200000

include Z in
theorem zhu_bad_full_guard_supply {w NP one d e full marker f g r s:M.Domain}
    (np:Npair_d J w NP)
    (df:M.IsSetFunctionFromTo J d w w)(ef:M.IsSetFunctionFromTo J e w w)
    (ff:M.IsSetFunctionFromTo J f w w)(gf:M.IsSetFunctionFromTo J g w w)
    (iso:ZhuBadIso Z NP one d e full marker f g)
    (mk:full=one∨ZhuDiagActive Z NP one e marker)
    (root:ZhuBadRoot one full marker r s):
    ZhuBadFiniteGuard Z NP one d e full marker f g r s:=by
  have forward {i j}(ia:ZhuDiagActive Z NP one d i)(ij:Rd_entry_d i j f):
      ZhuBadTarget Z NP one e full marker j∧Rd_entry_d j i g:=by
    obtain ⟨k,kt,ik,ki⟩:=iso.1 i ia
    exact ff.1.2 i k j ik ij▸⟨kt,ki⟩
  have backward {j i}(jt:ZhuBadTarget Z NP one e full marker j)(ji:Rd_entry_d j i g):
      ZhuDiagActive Z NP one d i∧Rd_entry_d i j f:=by
    obtain ⟨k,ka,jk,kj⟩:=iso.2.1 j jt
    exact gf.1.2 j k i jk ji▸⟨ka,kj⟩
  have bit {d' i j k c}(f':M.IsSetFunction J d')
      (ijk:Np_d J NP i j k)(kc:Rd_entry_d k c d')
      (onebit:∃l,Np_d J NP i j l∧Rd_entry_d l one d'):∀x,M.mem x c↔M.mem x one:=by
    obtain ⟨l,ijl,lo⟩:=onebit
    have eq:=np_unique_l J np ijk ijl
    have ceq:=f'.2 k c one kc (eq.symm▸lo)
    exact fun x=>by rw [ceq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,root⟩
  · intro i j k c ia ij jk kc
    exact bit ef.1 jk kc (forward ia ij).1.1
  · intro i j k c ia ij jm kc ne
    obtain ⟨neq,l,jml,lo⟩:=((forward ia ij).1.2).resolve_left ne
    exact ⟨neq,bit ef.1 jm kc ⟨l,jml,lo⟩⟩
  · intro i j k ia ij jk
    have eq:=gf.1.2 j k i jk (forward ia ij).2
    exact fun x=>by rw [eq]
  · intro j i k c jt ji ik kc
    exact bit df.1 ik kc (backward jt ji).1
  · intro j i k jt ji ik
    have eq:=ff.1.2 i k j ik (backward jt ji).2
    exact fun x=>by rw [eq]
  · intro i j p q k l c v ia ja ip jq ijk pql kc lv ne
    have neq:¬∀x,M.mem x p↔M.mem x q:=by
      intro eq
      have pq:=Z.1.eq_of_same_members _ _ eq
      have ij:=gf.1.2 p i j (forward ia ip).2 (pq.symm▸(forward ja jq).2)
      exact ne (fun x=>by rw [ij])
    refine ⟨?_,?_⟩
    · intro co
      have edge:ZhuDiagEdge Z NP one d i j:=⟨ne,k,ijk,(Z.1.eq_of_same_members _ _ co)▸kc⟩
      obtain ⟨_,m,pqm,mo⟩:=(iso.2.2 i j p q ia ja ip jq).mp edge
      exact bit ef.1 pql lv ⟨m,pqm,mo⟩
    · intro vo
      have edge:ZhuDiagEdge Z NP one e p q:=⟨neq,l,pql,(Z.1.eq_of_same_members _ _ vo)▸lv⟩
      obtain ⟨_,m,ijm,mo⟩:=(iso.2.2 i j p q ia ja ip jq).mpr edge
      exact bit df.1 ijk kc ⟨m,ijm,mo⟩
  · intro k c mk' kc ne
    have ma:=mk.resolve_left (fun eq=>ne (fun x=>by rw [eq]))
    exact bit ef.1 mk' kc ma

include Z in
theorem zhu_bad_root_equal {w one full r s:M.Domain}
    (rf:M.IsSetFunctionFromTo J r w w)(sf:M.IsSetFunctionFromTo J s w w)
    (fe:full=one)(ne:r≠s):
    ∃i,M.mem i w∧ZhuBadRoot one full i r s:=by
  obtain ⟨i,c,v,iw,ic,iv,cv⟩:=ds_differ_l J Z.1 rf sf ne
  refine ⟨i,iw,?_⟩
  intro j a b ja jb
  refine ⟨?_,?_⟩
  · rintro ⟨_,same⟩ eq
    have ji:=Z.1.eq_of_same_members _ _ same
    subst j
    exact cv ((rf.1.2 i a c ja ic).symm.trans ((Z.1.eq_of_same_members _ _ eq).trans (sf.1.2 i b v jb iv)))
  · intro no
    exact (no (fun x=>by rw [fe])).elim

include Z in
theorem zhu_bad_root_strict {w one full marker r s:M.Domain}
    (rf:M.IsSetFunctionFromTo J r w w)(_sf:M.IsSetFunctionFromTo J s w w)
    (ne:full≠one)(rs:r=s):ZhuBadRoot one full marker r s:=by
  intro i a b ia ib
  refine ⟨fun h=>(ne (Z.1.eq_of_same_members _ _ h.1)).elim,?_⟩
  intro _
  exact fun x=>by rw [rf.1.2 i a b ia (rs.symm▸ib)]

#print axioms zhu_bad_full_guard_supply
#print axioms zhu_bad_root_equal
#print axioms zhu_bad_root_strict
end UltimateL.RouteCol
