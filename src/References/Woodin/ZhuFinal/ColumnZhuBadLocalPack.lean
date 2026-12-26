import ColumnZhuBadDirectRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing.Measure UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

structure ZhuBadRankPack (w Λ P Q C NP one full F T:M.Domain) where
  cr:M.Domain
  cd:M.Domain
  P0:M.Domain
  G:M.Domain
  H:M.Domain
  A:M.Domain
  Y:M.Domain
  lmap:M.Domain
  rmap:M.Domain
  fmap:M.Domain
  gmap:M.Domain
  mmap:M.Domain
  W:M.Domain
  B:M.Domain
  α:M.Domain
  k:M.Domain
  certFrame:ZhuGlobalCertFrame Z w Λ P Q C cr cd
  badFrame:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap
  words:Fseq_space_d J w Y W
  tree:Tree_d W B
  read:∀v,M.mem v B↔M.mem v W∧ZhuBadNode Z w NP one full lmap rmap fmap gmap mmap cr cd T v
  rank:Cg_rank_d w Y B α k

include Z ZE in
/-- The local factor constructs its own BAD set/rank. Its full image
has the very same finite node law. The genuine OLD global canonical
certificate source, not a choice of old ranks in the local factor,
proves branchlessness. -/
theorem zhu_bad_local_rank_pack
    {w Λ P Q C NP one full F T:M.Domain}{cr cd:E.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal Λ)
    (pp:M.IsCartesianProduct J P w Λ)(qp:M.IsCartesianProduct J Q w P)(cp:M.IsCartesianProduct J C w Q)
    (np:Npair_d J w NP)(fs:Fseq_space_d J w C F)(tree:Tree_d F T)
    (source:ZhuGlobalCertFrame ZE (j.map w) (j.map Λ) (j.map P) (j.map Q) (j.map C) cr cd)
    (allrank:∀y r d,ZhuGlobalCertAt ZE (j.map w) (j.map C) (j.map F) (j.map T) cr cd y r d→
      ∃a,ZhuDiagramRank ZE (j.map w) (j.map NP) (j.map one) d a)
    (badEq:∀y r s a,ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F) (j.map T) cr cd y r a→
      ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F) (j.map T) cr cd y s a→r=s)
    (badStrict:∀y r a b,ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F) (j.map T) cr cd y r a→
      ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F) (j.map T) cr cd y r b→a=b):
    Nonempty (ZhuBadRankPack Z w Λ P Q C NP one full F T):=by
  obtain ⟨r,d,cf⟩:=zhu_global_cert_frame Z pp qp cp
  obtain ⟨P0,G,H,A,Y,bs⟩:=zhu_bad_letter_space Z cp
  obtain ⟨lmap,rmap,fmap,gmap,mmap,bf⟩:=zhu_bad_letter_maps Z bs
  obtain ⟨W,ws⟩:=ZF.fseq_space_exists_l J Z hw Y
  obtain ⟨B,bt,br⟩:=zhu_bad_tree Z cf bf (NP:=NP) (one:=one) (full:=full) fs ws tree
  have cfE:=zhu_global_cert_frame_image Z ZE j cf
  have bfE:=zhu_bad_letter_frame_image Z ZE j bf
  have brE:=zhu_bad_tree_read_image Z ZE j cf bf ws br
  obtain ⟨re,de⟩:=zhu_global_cert_maps_unique ZE cfE source
  have allrank' := re.symm▸de.symm▸allrank
  have badEq' := re.symm▸de.symm▸badEq
  have badStrict' := re.symm▸de.symm▸badStrict
  have he:=image_omega_kp_l j.map j.inj j.full Z KE hw
  have fsE:=image_fseq_l Z ZE j.map j.inj j.full hw he fs
  have wsE:=image_fseq_l Z ZE j.map j.inj j.full hw he ws
  have noE:=zhu_bad_source_branchless ZE cfE bfE he (zhu_npair_image Z ZE j np) fsE wsE brE
    allrank' badEq' badStrict'
  have no b (bf':M.IsSetFunctionFromTo J b w Y) (bt':Branch_d W B b):False:=
    noE (j.map b) (image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full bf')
      ((vp_literal_branch_image j).mp bt')
  obtain ⟨α,k,rk⟩:=zhu_bad_direct_rank Z cf bf hw ol ws bt no
  exact ⟨⟨r,d,P0,G,H,A,Y,lmap,rmap,fmap,gmap,mmap,W,B,α,k,cf,bf,ws,bt,br,rk⟩⟩

include Z ZE in
theorem zhu_bad_rank_pack_outer_equal
    {w Λ P Q C NP one F T:M.Domain}
    (pack:ZhuBadRankPack Z w Λ P Q C NP one one F T)
    (hw:M.IsOmega w)(np:Npair_d J w NP)(fs:Fseq_space_d J w C F)
    {y r s a:E.Domain}
    (left:ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F) (j.map T)
      (j.map pack.cr) (j.map pack.cd) y r a)
    (right:ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F) (j.map T)
      (j.map pack.cr) (j.map pack.cd) y s a):r=s:=by
  have he:=image_omega_kp_l j.map j.inj j.full Z KE hw
  have wsE:=image_fseq_l Z ZE j.map j.inj j.full hw he pack.words
  have noE:=zhu_ranked_tree_branchless Z ZE j hw wsE (image_tree_l j.map j.inj j.full pack.tree) pack.rank
  exact zhu_bad_tree_excludes_equal ZE (zhu_global_cert_frame_image Z ZE j pack.certFrame)
    (zhu_bad_letter_frame_image Z ZE j pack.badFrame) he (zhu_npair_image Z ZE j np)
    (image_fseq_l Z ZE j.map j.inj j.full hw he fs) wsE
    (zhu_bad_tree_read_image Z ZE j pack.certFrame pack.badFrame pack.words pack.read) noE left right

include Z ZE in
theorem zhu_bad_rank_pack_outer_strict
    {w Λ P Q C NP one z F T:M.Domain}
    (pack:ZhuBadRankPack Z w Λ P Q C NP one z F T)
    (hw:M.IsOmega w)(np:Npair_d J w NP)(fs:Fseq_space_d J w C F)(zw:M.mem z w)(ne:z≠one)
    {y r a b:E.Domain}
    (left:ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F) (j.map T)
      (j.map pack.cr) (j.map pack.cd) y r a)
    (right:ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F) (j.map T)
      (j.map pack.cr) (j.map pack.cd) y r b):a=b:=by
  have he:=image_omega_kp_l j.map j.inj j.full Z KE hw
  have wsE:=image_fseq_l Z ZE j.map j.inj j.full hw he pack.words
  have noE:=zhu_ranked_tree_branchless Z ZE j hw wsE (image_tree_l j.map j.inj j.full pack.tree) pack.rank
  exact zhu_bad_tree_excludes_strict ZE (zhu_global_cert_frame_image Z ZE j pack.certFrame)
    (zhu_bad_letter_frame_image Z ZE j pack.badFrame) (zhu_npair_image Z ZE j np) (j.mem.mpr zw)
    (fun eq=>ne (j.inj eq)) (image_fseq_l Z ZE j.map j.inj j.full hw he fs) wsE
    (zhu_bad_tree_read_image Z ZE j pack.certFrame pack.badFrame pack.words pack.read) noE left right

#print axioms zhu_bad_local_rank_pack
#print axioms zhu_bad_rank_pack_outer_equal
#print axioms zhu_bad_rank_pack_outer_strict
end UltimateL.RouteCol
