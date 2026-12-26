import ColumnZhuBadBranchJoin
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

set_predicate ZhuBadConstant / zhuBadConstant_m (m marker) in M :=
  ⟪∀i j,rd_entry0_sat_l(i,j,m)→j=marker⟫

set_predicate ZhuBadRecodes / zhuBadRecodes_m (lmap rmap fmap gmap mmap cr cd v a b d e f g r s m) in M using J :=
  ⟪Fseq_recode_d(lmap,v,a)∧Fseq_recode_d(rmap,v,b)∧
      Fseq_recode_d(cd,a,d)∧Fseq_recode_d(cd,b,e)∧
      Fseq_recode_d(fmap,v,f)∧Fseq_recode_d(gmap,v,g)∧
      Fseq_recode_d(cr,a,r)∧Fseq_recode_d(cr,b,s)∧Fseq_recode_d(mmap,v,m)⟫

set_predicate ZhuBadNode / zhuBadNode_m (w NP one full lmap rmap fmap gmap mmap cr cd T v) in M using Z,J,Z.1 :=
  ⟪∃a∈T,∃b∈T,∃d e f g r s m,∃marker∈w,
    ZhuBadRecodes(lmap,rmap,fmap,gmap,mmap,cr,cd,v,a,b,d,e,f,g,r,s,m)∧
      ZhuBadConstant(m,marker)∧ZhuBadFiniteGuard(NP,one,d,e,full,marker,f,g,r,s)⟫

structure ZhuBadRecodeDeck (w C n lmap rmap fmap gmap mmap cr cd v:M.Domain) where
  a:M.Domain
  b:M.Domain
  d:M.Domain
  e:M.Domain
  f:M.Domain
  g:M.Domain
  r:M.Domain
  s:M.Domain
  m:M.Domain
  af:M.IsSetFunctionFromTo J a n C
  bf:M.IsSetFunctionFromTo J b n C
  df:M.IsSetFunctionFromTo J d n w
  ef:M.IsSetFunctionFromTo J e n w
  ff:M.IsSetFunctionFromTo J f n w
  gf:M.IsSetFunctionFromTo J g n w
  rf:M.IsSetFunctionFromTo J r n w
  sf:M.IsSetFunctionFromTo J s n w
  mf:M.IsSetFunctionFromTo J m n w
  read:ZhuBadRecodes Z lmap rmap fmap gmap mmap cr cd v a b d e f g r s m

include Z in
theorem zhu_bad_recode_deck {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap n v:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (vf:M.IsSetFunctionFromTo J v n Y):
    Nonempty (ZhuBadRecodeDeck Z w C n lmap rmap fmap gmap mmap cr cd v):=by
  obtain ⟨a,af,va⟩:=ZF.fseq_compose_l J Z bf.lFn vf
  obtain ⟨b,bf',vb⟩:=ZF.fseq_compose_l J Z bf.rFn vf
  obtain ⟨d,df,ad⟩:=ZF.fseq_compose_l J Z cf.dFn af
  obtain ⟨e,ef,be⟩:=ZF.fseq_compose_l J Z cf.dFn bf'
  obtain ⟨f,ff,vf'⟩:=ZF.fseq_compose_l J Z bf.fFn vf
  obtain ⟨g,gf,vg⟩:=ZF.fseq_compose_l J Z bf.gFn vf
  obtain ⟨r,rf,ar⟩:=ZF.fseq_compose_l J Z cf.rFn af
  obtain ⟨s,sf,bs⟩:=ZF.fseq_compose_l J Z cf.rFn bf'
  obtain ⟨m,mf,vm⟩:=ZF.fseq_compose_l J Z bf.mFn vf
  exact ⟨⟨a,b,d,e,f,g,r,s,m,af,bf',df,ef,ff,gf,rf,sf,mf,va,vb,ad,be,vf',vg,ar,bs,vm⟩⟩

include Z in
theorem zhu_bad_node_read_deck {w NP one full C n lmap rmap fmap gmap mmap cr cd T v:M.Domain}
    (p:ZhuBadRecodeDeck Z w C n lmap rmap fmap gmap mmap cr cd v):
    ZhuBadNode Z w NP one full lmap rmap fmap gmap mmap cr cd T v↔
      M.mem p.a T∧M.mem p.b T∧∃marker,M.mem marker w∧ZhuBadConstant p.m marker∧
        ZhuBadFiniteGuard Z NP one p.d p.e full marker p.f p.g p.r p.s:=by
  constructor
  · rintro ⟨a,aT,b,bt,d,e,f,g,r,s,m,marker,mw,rec,constant,guard⟩
    obtain ⟨la,lb,ad,be,vf,vg,ar,bs,vm⟩:=rec
    have ae:=la.unique_l J Z.1 p.read.1
    subst a
    have beq:=lb.unique_l J Z.1 p.read.2.1
    subst b
    have de:=ad.unique_l J Z.1 p.read.2.2.1
    subst d
    have ee:=be.unique_l J Z.1 p.read.2.2.2.1
    subst e
    have fe:=vf.unique_l J Z.1 p.read.2.2.2.2.1
    subst f
    have ge:=vg.unique_l J Z.1 p.read.2.2.2.2.2.1
    subst g
    have re:=ar.unique_l J Z.1 p.read.2.2.2.2.2.2.1
    subst r
    have se:=bs.unique_l J Z.1 p.read.2.2.2.2.2.2.2.1
    subst s
    have me:=vm.unique_l J Z.1 p.read.2.2.2.2.2.2.2.2
    subst m
    exact ⟨aT,bt,marker,mw,constant,guard⟩
  · rintro ⟨aT,bt,marker,mw,constant,guard⟩
    exact ⟨p.a,aT,p.b,bt,p.d,p.e,p.f,p.g,p.r,p.s,p.m,marker,mw,p.read,constant,guard⟩

include Z in
theorem zhu_bad_deck_sub {w C n n' lmap rmap fmap gmap mmap cr cd u v:M.Domain}
    (p:ZhuBadRecodeDeck Z w C n lmap rmap fmap gmap mmap cr cd u)
    (q:ZhuBadRecodeDeck Z w C n' lmap rmap fmap gmap mmap cr cd v)
    (uv:M.MemberSubset u v):
    M.MemberSubset p.a q.a∧M.MemberSubset p.b q.b∧M.MemberSubset p.d q.d∧
      M.MemberSubset p.e q.e∧M.MemberSubset p.f q.f∧M.MemberSubset p.g q.g∧
      M.MemberSubset p.r q.r∧M.MemberSubset p.s q.s∧M.MemberSubset p.m q.m:=by
  obtain ⟨pa,pb,pd,pe,pf,pg,pr,ps,pm⟩:=p.read
  obtain ⟨qa,qb,qd,qe,qf,qg,qr,qs,qm⟩:=q.read
  have aa:=pa.mono_l J qa uv
  have bb:=pb.mono_l J qb uv
  exact ⟨aa,bb,pd.mono_l J qd aa,pe.mono_l J qe bb,pf.mono_l J qf uv,pg.mono_l J qg uv,
    pr.mono_l J qr aa,ps.mono_l J qs bb,pm.mono_l J qm uv⟩

#print axioms zhu_bad_recode_deck
#print axioms zhu_bad_node_read_deck
#print axioms zhu_bad_deck_sub
end UltimateL.RouteCol
