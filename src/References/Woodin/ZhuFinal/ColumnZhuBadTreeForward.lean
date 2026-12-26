import ColumnZhuBadTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
theorem zhu_bad_tree_branch_forward {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap NP one full F W T B v:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (hw:M.IsOmega w)(fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Y W)
    (br:∀v,M.mem v B↔M.mem v W∧ZhuBadNode Z w NP one full lmap rmap fmap gmap mmap cr cd T v)
    (vf:M.IsSetFunctionFromTo J v w Y)(vb:Branch_d W B v):
    ∃p:ZhuBadRecodeDeck Z w C w lmap rmap fmap gmap mmap cr cd v,
      Branch_d F T p.a∧Branch_d F T p.b∧
      ∃marker,M.mem marker w∧ZhuBadConstant p.m marker∧
        ZhuBadFiniteGuard Z NP one p.d p.e full marker p.f p.g p.r p.s:=by
  obtain ⟨p⟩:=zhu_bad_recode_deck Z cf bf vf
  have pref n (nw:M.mem n w):∃u,M.MemberSubset u v∧
      ∃q:ZhuBadRecodeDeck Z w C n lmap rmap fmap gmap mmap cr cd u,
        M.mem q.a T∧M.mem q.b T∧∃marker,M.mem marker w∧ZhuBadConstant q.m marker∧
          ZhuBadFiniteGuard Z NP one q.d q.e full marker q.f q.g q.r q.s:=by
    obtain ⟨u,uf,ur,_⟩:=ds_prefix_l J Z hw vf nw
    obtain ⟨q⟩:=zhu_bad_recode_deck Z cf bf uf
    have uv:M.MemberSubset u v:=(ds_restrict_iff_l J uf vf.1).mp ur
    exact ⟨u,uv,q,(zhu_bad_node_read_deck Z q).mp ((br u).mp (vb u ((ws u).mpr ⟨n,nw,uf⟩) uv)).2⟩
  refine ⟨p,?_,?_,?_⟩
  · intro t tf ta
    obtain ⟨n,nw,tn⟩:=(fs t).mp tf
    obtain ⟨u,uv,q,aT,bT,_⟩:=pref n nw
    have sub: M.MemberSubset q.a p.a:=(zhu_bad_deck_sub Z q p uv).1
    have eq:t=q.a:=Z.1.eq_of_same_members _ _ (fun s=>⟨
      zhu_word_prefix Z tn q.af p.af.1 ta sub (fun _=>id) s,
      zhu_word_prefix Z q.af tn p.af.1 sub ta (fun _=>id) s⟩)
    exact eq.symm▸aT
  · intro t tf tb
    obtain ⟨n,nw,tn⟩:=(fs t).mp tf
    obtain ⟨u,uv,q,aT,bT,_⟩:=pref n nw
    have sub: M.MemberSubset q.b p.b:=(zhu_bad_deck_sub Z q p uv).2.1
    have eq:t=q.b:=Z.1.eq_of_same_members _ _ (fun s=>⟨
      zhu_word_prefix Z tn q.bf p.bf.1 tb sub (fun _=>id) s,
      zhu_word_prefix Z q.bf tn p.bf.1 sub tb (fun _=>id) s⟩)
    exact eq.symm▸bT
  obtain ⟨o,oe,ow⟩:=hw.1.1
  obtain ⟨marker,mw,om⟩:=p.mf.2.2 o ow
  have markerRead {n u marker'} (q:ZhuBadRecodeDeck Z w C n lmap rmap fmap gmap mmap cr cd u)
      (uv:M.MemberSubset u v)(on:M.mem o n)(constant:ZhuBadConstant q.m marker'):
      marker=marker':=by
    have sub:= (zhu_bad_deck_sub Z q p uv).2.2.2.2.2.2.2.2
    exact Z.1.eq_of_same_members _ _ (constant o marker (zhu_subfunction_entry Z q.mf p.mf sub on om))
  have constant:ZhuBadConstant p.m marker:=by
    intro i j ij
    obtain ⟨n,nw,on,in'⟩:=zhu_omega_pair_upper Z hw ow (p.mf.input_mem_of_pairMember ij)
    obtain ⟨u,uv,q,aT,bT,marker',m'w,c,g⟩:=pref n nw
    have eq:=markerRead q uv on c
    have sub: M.MemberSubset q.m p.m:=(zhu_bad_deck_sub Z q p uv).2.2.2.2.2.2.2.2
    exact eq.symm▸c i j (zhu_subfunction_entry Z q.mf p.mf sub in' ij)
  refine ⟨marker,mw,constant,zhu_bad_guard_limit Z hw p.df p.ef p.ff p.gf p.rf p.sf ?_⟩
  intro n nw
  obtain ⟨m,mw',nm,om'⟩:=zhu_omega_pair_upper Z hw nw ow
  obtain ⟨u,uv,q,aT,bT,marker',m'w,c,g⟩:=pref m mw'
  have eq:=markerRead q uv om' c
  have guard:ZhuBadFiniteGuard Z NP one q.d q.e full marker q.f q.g q.r q.s:=eq.symm▸g
  obtain ⟨aa,bb,dd,ee,ff,gg,rr,ss,mm⟩:=zhu_bad_deck_sub Z q p uv
  obtain ⟨d',df',dr,_⟩:=ds_prefix_l J Z hw p.df nw
  obtain ⟨e',ef',er,_⟩:=ds_prefix_l J Z hw p.ef nw
  obtain ⟨f',ff',fr,_⟩:=ds_prefix_l J Z hw p.ff nw
  obtain ⟨g',gf',gr,_⟩:=ds_prefix_l J Z hw p.gf nw
  obtain ⟨r',rf',rr',_⟩:=ds_prefix_l J Z hw p.rf nw
  obtain ⟨s',sf',sr,_⟩:=ds_prefix_l J Z hw p.sf nw
  have ds:= (ds_restrict_iff_l J df' p.df.1).mp dr
  have es:= (ds_restrict_iff_l J ef' p.ef.1).mp er
  have fsub:= (ds_restrict_iff_l J ff' p.ff.1).mp fr
  have gs:= (ds_restrict_iff_l J gf' p.gf.1).mp gr
  have rs:= (ds_restrict_iff_l J rf' p.rf.1).mp rr'
  have ssub:= (ds_restrict_iff_l J sf' p.sf.1).mp sr
  have le:=((hw.isOrdinal K).mem mw').transitive.memberSubset nm
  exact ⟨⟨d',e',f',g',r',s',df',ef',ff',gf',rf',sf',ds,es,fsub,gs,rs,ssub,
    zhu_bad_guard_down Z (zhu_word_prefix Z df' q.df p.df.1 ds dd le)
      (zhu_word_prefix Z ef' q.ef p.ef.1 es ee le) (zhu_word_prefix Z ff' q.ff p.ff.1 fsub ff le)
      (zhu_word_prefix Z gf' q.gf p.gf.1 gs gg le) (zhu_word_prefix Z rf' q.rf p.rf.1 rs rr le)
      (zhu_word_prefix Z sf' q.sf p.sf.1 ssub ss le) guard⟩⟩

#print axioms zhu_bad_tree_branch_forward
end UltimateL.RouteCol
