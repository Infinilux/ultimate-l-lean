import ColumnZhuBadTreeForward
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
theorem zhu_bad_conflict_branch {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap NP one full F W T B y r s d e f g marker:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (np:Npair_d J w NP)(mw:M.mem marker w)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Y W)
    (br:∀v,M.mem v B↔M.mem v W∧ZhuBadNode Z w NP one full lmap rmap fmap gmap mmap cr cd T v)
    (left:ZhuGlobalCertAt Z w C F T cr cd y r d)
    (right:ZhuGlobalCertAt Z w C F T cr cd y s e)
    (ff:M.IsSetFunctionFromTo J f w w)(gf:M.IsSetFunctionFromTo J g w w)
    (iso:ZhuBadIso Z NP one d e full marker f g)
    (mk:full=one∨ZhuDiagActive Z NP one e marker)
    (root:ZhuBadRoot one full marker r s):
    ∃v,M.IsSetFunctionFromTo J v w Y∧Branch_d W B v:=by
  obtain ⟨a,af,aT,ay,rf,df,ar,ad⟩:=left
  obtain ⟨b,bfn,bT,by',sf,ef,bs,be⟩:=right
  have guard:=zhu_bad_full_guard_supply Z np df ef ff gf iso mk root
  obtainₛ (point) m,mf,mr:=⟪i∈w ↦ j∈w | j=marker⟫ using J
  have constant:ZhuBadConstant m marker:=fun i j ij=>fun q=>by rw [((mr i j).mp ij).2]
  obtain ⟨v,vf,va,vb,vf',vg,vm⟩:=zhu_bad_branch_join Z bf af bfn ff gf mf ay by'
  obtain ⟨p⟩:=zhu_bad_recode_deck Z cf bf vf
  have ae:a=p.a:=va.unique_l J Z.1 p.read.1
  subst a
  have beq:b=p.b:=vb.unique_l J Z.1 p.read.2.1
  subst b
  have de:d=p.d:=ad.unique_l J Z.1 p.read.2.2.1
  subst d
  have ee:e=p.e:=be.unique_l J Z.1 p.read.2.2.2.1
  subst e
  have fe:f=p.f:=vf'.unique_l J Z.1 p.read.2.2.2.2.1
  subst f
  have ge:g=p.g:=vg.unique_l J Z.1 p.read.2.2.2.2.2.1
  subst g
  have re:r=p.r:=ar.unique_l J Z.1 p.read.2.2.2.2.2.2.1
  subst r
  have se:s=p.s:=bs.unique_l J Z.1 p.read.2.2.2.2.2.2.2.1
  subst s
  have me:m=p.m:=vm.unique_l J Z.1 p.read.2.2.2.2.2.2.2.2
  subst m
  exact ⟨v,vf,zhu_bad_tree_branch_back Z cf bf fs ws br p aT bT mw constant guard⟩

include Z in
theorem zhu_bad_tree_excludes_equal {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap NP one F W T B y r s a:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (hw:M.IsOmega w)(np:Npair_d J w NP)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Y W)
    (br:∀v,M.mem v B↔M.mem v W∧ZhuBadNode Z w NP one one lmap rmap fmap gmap mmap cr cd T v)
    (no:∀v,M.IsSetFunctionFromTo J v w Y→¬Branch_d W B v)
    (left:ZhuGlobalCertRank Z w NP one C F T cr cd y r a)
    (right:ZhuGlobalCertRank Z w NP one C F T cr cd y s a):r=s:=by
  apply Classical.byContradiction
  intro ne
  obtain ⟨d,left,rd⟩:=left
  obtain ⟨e,right,re⟩:=right
  obtain ⟨z,ze,zw⟩:=hw.1.1
  obtain ⟨f,g,ff,gf,iso⟩:=zhu_bad_iso_equal_supply Z np zw rd re
  obtain ⟨a',af,aT,ay,rf,df,ar,ad⟩:=left
  obtain ⟨b,bfn,bT,by',sf,ef,bs,be⟩:=right
  obtain ⟨i,iw,root⟩:=zhu_bad_root_equal Z rf sf (full:=one) rfl ne
  -- Full mode ignores the marker in its isomorphism relation.
  have change:ZhuBadIso Z NP one d e one i f g:=by
    have targ j:ZhuBadTarget Z NP one e one z j↔ZhuBadTarget Z NP one e one i j:=
      ⟨fun h=>⟨h.1,.inl (fun _=>Iff.rfl)⟩,fun h=>⟨h.1,.inl (fun _=>Iff.rfl)⟩⟩
    exact ⟨fun j ja=>let ⟨k,kt,jk,kj⟩:=iso.1 j ja; ⟨k,(targ k).mp kt,jk,kj⟩,
      fun k kt=>iso.2.1 k ((targ k).mpr kt),iso.2.2⟩
  obtain ⟨v,vf,bt⟩:=zhu_bad_conflict_branch Z cf bf np iw fs ws br
    ⟨a',af,aT,ay,rf,df,ar,ad⟩ ⟨b,bfn,bT,by',sf,ef,bs,be⟩ ff gf change (.inl rfl) root
  exact no v vf bt

include Z in
theorem zhu_bad_tree_excludes_strict {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap NP one z F W T B y r a b:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (np:Npair_d J w NP)(zw:M.mem z w)(ne:z≠one)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Y W)
    (br:∀v,M.mem v B↔M.mem v W∧ZhuBadNode Z w NP one z lmap rmap fmap gmap mmap cr cd T v)
    (no:∀v,M.IsSetFunctionFromTo J v w Y→¬Branch_d W B v)
    (left:ZhuGlobalCertRank Z w NP one C F T cr cd y r a)
    (right:ZhuGlobalCertRank Z w NP one C F T cr cd y r b):a=b:=by
  have directed {a b}(l:ZhuGlobalCertRank Z w NP one C F T cr cd y r a)
      (r':ZhuGlobalCertRank Z w NP one C F T cr cd y r b)(ab:M.mem a b):False:=by
    obtain ⟨d,left,rd⟩:=l
    obtain ⟨e,right,re⟩:=r'
    obtain ⟨marker,f,g,mw,ff,gf,iso,act⟩:=zhu_bad_iso_strict_supply Z np zw ne rd re ab
    obtain ⟨a',af,aT,ay,rf,df,ar,ad⟩:=left
    obtain ⟨b',bfn,bT,by',sf,ef,bs,be⟩:=right
    have root:=zhu_bad_root_strict Z rf sf (marker:=marker) ne rfl
    obtain ⟨v,vf,bt⟩:=zhu_bad_conflict_branch Z cf bf np mw fs ws br
      ⟨a',af,aT,ay,rf,df,ar,ad⟩ ⟨b',bfn,bT,by',sf,ef,bs,be⟩ ff gf iso (.inr act) root
    exact no v vf bt
  have oa:M.IsOrdinal a:=by obtain ⟨d,cert,rank⟩:=left; exact rank.1
  have ob:M.IsOrdinal b:=by obtain ⟨d,cert,rank⟩:=right; exact rank.1
  rcases KP.ordinal_trichotomy_l K oa ob with eq|ab|ba
  · exact eq
  · exact (directed left right ab).elim
  · exact (directed right left ba).elim

#print axioms zhu_bad_conflict_branch
#print axioms zhu_bad_tree_excludes_equal
#print axioms zhu_bad_tree_excludes_strict
end UltimateL.RouteCol
