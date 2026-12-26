import ColumnZhuBadTreeNode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem zhu_bad_tree {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap NP one full F W T:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Y W)(tree:Tree_d F T):
    ∃B,Tree_d W B∧∀v,M.mem v B↔M.mem v W∧
      ZhuBadNode Z w NP one full lmap rmap fmap gmap mmap cr cd T v:=by
  obtainₛ B,br:=⟪v∈W | ZhuBadNode(w,NP,one,full,lmap,rmap,fmap,gmap,mmap,cr,cd,T,v)⟫ using J
  refine ⟨B,⟨fun v vb=>((br v).mp vb).1,?_⟩,br⟩
  intro v vb u uw uv
  obtain ⟨n,nw,vf⟩:=(ws v).mp ((br v).mp vb).1
  obtain ⟨m,mw,uf⟩:=(ws u).mp uw
  obtain ⟨p⟩:=zhu_bad_recode_deck Z cf bf uf
  obtain ⟨q⟩:=zhu_bad_recode_deck Z cf bf vf
  obtain ⟨at',bt,marker,mkw,constant,guard⟩:=(zhu_bad_node_read_deck Z q).mp ((br v).mp vb).2
  obtain ⟨aa,bb,dd,ee,ff,gg,rr,ss,mm⟩:=zhu_bad_deck_sub Z p q uv
  exact (br u).mpr ⟨uw,(zhu_bad_node_read_deck Z p).mpr ⟨
    tree.2 q.a at' p.a ((fs p.a).mpr ⟨m,mw,p.af⟩) aa,
    tree.2 q.b bt p.b ((fs p.b).mpr ⟨m,mw,p.bf⟩) bb,
    marker,mkw,fun i j ij=>constant i j (zhu_entry_mono mm ij),
    zhu_bad_guard_down Z dd ee ff gg rr ss guard⟩⟩

include Z in
theorem zhu_bad_tree_branch_back {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap NP one full F W T B v:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Y W)
    (br:∀v,M.mem v B↔M.mem v W∧ZhuBadNode Z w NP one full lmap rmap fmap gmap mmap cr cd T v)
    (p:ZhuBadRecodeDeck Z w C w lmap rmap fmap gmap mmap cr cd v)
    (pa:Branch_d F T p.a)(pb:Branch_d F T p.b)
    {marker:M.Domain}(mw:M.mem marker w)(constant:ZhuBadConstant p.m marker)
    (guard:ZhuBadFiniteGuard Z NP one p.d p.e full marker p.f p.g p.r p.s):
    Branch_d W B v:=by
  intro u uw uv
  obtain ⟨n,nw,uf⟩:=(ws u).mp uw
  obtain ⟨q⟩:=zhu_bad_recode_deck Z cf bf uf
  obtain ⟨aa,bb,dd,ee,ff,gg,rr,ss,mm⟩:=zhu_bad_deck_sub Z q p uv
  exact (br u).mpr ⟨uw,(zhu_bad_node_read_deck Z q).mpr ⟨
    pa q.a ((fs q.a).mpr ⟨n,nw,q.af⟩) aa,pb q.b ((fs q.b).mpr ⟨n,nw,q.bf⟩) bb,
    marker,mw,fun i j ij=>constant i j (zhu_entry_mono mm ij),zhu_bad_guard_down Z dd ee ff gg rr ss guard⟩⟩

#print axioms zhu_bad_tree
#print axioms zhu_bad_tree_branch_back
end UltimateL.RouteCol
