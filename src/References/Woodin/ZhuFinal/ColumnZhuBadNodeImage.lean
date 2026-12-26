import ColumnZhuBadFrameImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
local_alias "ent" => image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) ZE.1
local_alias "fnImage" => image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full
local_alias "recImage" => image_fseq_recode_l Z ZE j.map j.inj j.full
set_option maxHeartbeats 4500000

include Z ZE in
noncomputable def zhu_bad_deck_image {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap n v:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (vf:M.IsSetFunctionFromTo J v n Y)
    (p:ZhuBadRecodeDeck Z w C n lmap rmap fmap gmap mmap cr cd v):
    ZhuBadRecodeDeck ZE (j.map w) (j.map C) (j.map n) (j.map lmap) (j.map rmap)
      (j.map fmap) (j.map gmap) (j.map mmap) (j.map cr) (j.map cd) (j.map v):=
  ⟨j.map p.a,j.map p.b,j.map p.d,j.map p.e,j.map p.f,j.map p.g,j.map p.r,j.map p.s,j.map p.m,
    fnImage p.af,fnImage p.bf,fnImage p.df,fnImage p.ef,fnImage p.ff,fnImage p.gf,fnImage p.rf,fnImage p.sf,fnImage p.mf,
    recImage bf.lFn vf p.read.1,recImage bf.rFn vf p.read.2.1,
    recImage cf.dFn p.af p.read.2.2.1,recImage cf.dFn p.bf p.read.2.2.2.1,
    recImage bf.fFn vf p.read.2.2.2.2.1,recImage bf.gFn vf p.read.2.2.2.2.2.1,
    recImage cf.rFn p.af p.read.2.2.2.2.2.2.1,recImage cf.rFn p.bf p.read.2.2.2.2.2.2.2.1,
    recImage bf.mFn vf p.read.2.2.2.2.2.2.2.2⟩

include Z ZE in
theorem zhu_bad_constant_image (m marker:M.Domain):
    ZhuBadConstant m marker↔ZhuBadConstant (j.map m) (j.map marker):=by
  constructor
  · intro h i v iv
    obtain ⟨i₀,v₀,iv₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full iv
    exact (zhu_same_members_image Z j ..).mp (h i₀ v₀ iv₀)
  · intro h i v iv
    exact (zhu_same_members_image Z j ..).mpr (h (j.map i) (j.map v) ((ent i v m).mp iv))

include Z ZE in
theorem zhu_bad_node_image {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap n v NP one full T:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (vf:M.IsSetFunctionFromTo J v n Y):
    ZhuBadNode Z w NP one full lmap rmap fmap gmap mmap cr cd T v↔
      ZhuBadNode ZE (j.map w) (j.map NP) (j.map one) (j.map full) (j.map lmap) (j.map rmap)
        (j.map fmap) (j.map gmap) (j.map mmap) (j.map cr) (j.map cd) (j.map T) (j.map v):=by
  obtain ⟨p⟩:=zhu_bad_recode_deck Z cf bf vf
  let p':=zhu_bad_deck_image Z ZE j cf bf vf p
  refine (zhu_bad_node_read_deck Z p).trans (Iff.trans ?_ (zhu_bad_node_read_deck ZE p').symm)
  change (M.mem p.a T∧M.mem p.b T∧∃marker,M.mem marker w∧ZhuBadConstant p.m marker∧
       ZhuBadFiniteGuard Z NP one p.d p.e full marker p.f p.g p.r p.s)↔
    (E.mem (j.map p.a) (j.map T)∧E.mem (j.map p.b) (j.map T)∧∃marker,E.mem marker (j.map w)∧
      ZhuBadConstant (j.map p.m) marker∧ZhuBadFiniteGuard ZE (j.map NP) (j.map one) (j.map p.d) (j.map p.e)
        (j.map full) marker (j.map p.f) (j.map p.g) (j.map p.r) (j.map p.s))
  constructor
  · rintro ⟨pa,pb,marker,mw,constant,guard⟩
    exact ⟨j.mem.mpr pa,j.mem.mpr pb,j.map marker,j.mem.mpr mw,(zhu_bad_constant_image Z ZE j ..).mp constant,
      (zhu_bad_guard_image Z ZE j ..).mp guard⟩
  · rintro ⟨pa,pb,marker,mw,constant,guard⟩
    obtain ⟨marker₀,mw₀,rfl⟩:=(j.full w marker).mp mw
    exact ⟨j.mem.mp pa,j.mem.mp pb,marker₀,mw₀,(zhu_bad_constant_image Z ZE j ..).mpr constant,
      (zhu_bad_guard_image Z ZE j ..).mpr guard⟩

include Z ZE in
theorem zhu_bad_tree_read_image {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap NP one full W T B:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (ws:Fseq_space_d J w Y W)
    (br:∀v,M.mem v B↔M.mem v W∧ZhuBadNode Z w NP one full lmap rmap fmap gmap mmap cr cd T v):
    ∀v,E.mem v (j.map B)↔E.mem v (j.map W)∧
      ZhuBadNode ZE (j.map w) (j.map NP) (j.map one) (j.map full) (j.map lmap) (j.map rmap)
        (j.map fmap) (j.map gmap) (j.map mmap) (j.map cr) (j.map cd) (j.map T) v:=by
  intro v
  constructor
  · intro vb
    obtain ⟨v₀,vb₀,rfl⟩:=(j.full B v).mp vb
    obtain ⟨vw,node⟩:=(br v₀).mp vb₀
    obtain ⟨n,nw,vf⟩:=(ws v₀).mp vw
    exact ⟨j.mem.mpr vw,(zhu_bad_node_image Z ZE j cf bf vf).mp node⟩
  · rintro ⟨vw,node⟩
    obtain ⟨v₀,vw₀,rfl⟩:=(j.full W v).mp vw
    obtain ⟨n,nw,vf⟩:=(ws v₀).mp vw₀
    exact j.mem.mpr ((br v₀).mpr ⟨vw₀,(zhu_bad_node_image Z ZE j cf bf vf).mpr node⟩)

#print axioms zhu_bad_deck_image
#print axioms zhu_bad_node_image
#print axioms zhu_bad_tree_read_image
end UltimateL.RouteCol
