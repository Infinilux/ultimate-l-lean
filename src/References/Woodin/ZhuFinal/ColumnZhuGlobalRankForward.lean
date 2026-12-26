import ColumnZhuCertSectionImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

include Z ZE in
/-- The exact fixed-y p12 forward theorem. Two true BAD rank packs
supply the outer arithmetic exclusions; a counted rank bound then
gives the SAME literal marked real at the SAME ordinal index in
the actual lower model. The higher ordinal branch may be new. -/
theorem zhu_global_rank_forward {w Λ P Q C cr cd F T NP one β o a₀ y:M.Domain}
    {R γ H r z:E.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (hw:M.IsOmega w)(np:Npair_d J w NP)(ol:M.IsOrdinal Λ)
    (ob:M.IsOrdinal β)(oβ:M.mem o β)(aβ:M.MemberSubset a₀ β)
    (fs:Fseq_space_d J w C F)(tree:Tree_d F T)(yf:M.IsSetFunctionFromTo J y w w)
    (real:Baire_d JE (j.map w) R)(dc:Dc_d JE (j.map w))
    (oγ:E.IsOrdinal γ)(βγ:E.mem (j.map β) γ)
    (hf:E.IsSetFunctionFromTo JE H (j.map w) γ)(ho:E.IsSetSurjectiveOnto JE H (j.map w) γ)
    (zw:E.mem z (j.map w))(ne:z≠j.map one)
    (eqPack:ZhuBadRankPack ZE (j.map w) (j.map Λ) (j.map P) (j.map Q) (j.map C) (j.map NP)
      (j.map one) (j.map one) (j.map F) (j.map T))
    (strictPack:ZhuBadRankPack ZE (j.map w) (j.map Λ) (j.map P) (j.map Q) (j.map C) (j.map NP)
      (j.map one) z (j.map F) (j.map T))
    (hit:ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F)
      (j.map T) (j.map cr) (j.map cd) (j.map y) r (j.map a₀)):
    ∃s,j.map s=r∧ZhuGlobalCertRank Z w NP one C F T cr cd y s a₀:=by
  obtain ⟨lmap,rmap,maps⟩:=zhu_cert_section_maps Z cf.pairC
  obtain ⟨W,ws⟩:=ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨T',tt,tr⟩:=zhu_cert_section_tree Z maps fs ws tree (y:=y)
  obtain ⟨A,Y,drop,hmap,dmap,frame⟩:=zhu_rank_track_frame Z cf.pairP cf.pairQ (β:=β)
  have he:=real.1
  have cfE:=zhu_global_cert_frame_image Z ZE j cf
  have mapsE:=zhu_cert_section_maps_image Z ZE j maps
  have frameE:=zhu_rank_track_frame_image Z ZE j frame
  have fsE:=image_fseq_l Z ZE j.map j.inj j.full hw he fs
  have wsE:=image_fseq_l Z ZE j.map j.inj j.full hw he ws
  have treeE:=image_tree_l j.map j.inj j.full tree
  have trE:=zhu_cert_section_tree_read_image Z ZE j maps fs tree tr
  have yfE:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full yf
  have npE:=zhu_npair_image Z ZE j np
  have eqE:=zhu_bad_pack_equal ZE cfE eqPack he npE fsE (j.map y)
  have strictE:=zhu_bad_pack_strict ZE cfE strictPack he npE fsE zw ne (j.map y)
  have sectionE r a:ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C)
      (j.map F) (j.map T) (j.map cr) (j.map cd) (j.map y) r a↔
      ZhuCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map Q) (j.map W) (j.map T') (j.map dmap) r a:=
    zhu_cert_section_rank ZE cfE mapsE frameE fsE wsE treeE trE yfE
  have eqSec r s a (hr:ZhuCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map Q)
      (j.map W) (j.map T') (j.map dmap) r a)
      (hs:ZhuCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map Q) (j.map W) (j.map T') (j.map dmap) s a):r=s:=
    eqE r s a ((sectionE r a).mpr hr) ((sectionE s a).mpr hs)
  have strictSec r a b (hr:ZhuCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map Q)
      (j.map W) (j.map T') (j.map dmap) r a)
      (hs:ZhuCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map Q) (j.map W) (j.map T') (j.map dmap) r b):a=b:=
    strictE r a b ((sectionE r a).mpr hr) ((sectionE r b).mpr hs)
  obtain ⟨s,same,cert⟩:=zhu_rank_specific_forward Z ZE j frame hw np ol ob oβ aβ ws tt real dc oγ βγ hf ho
    eqSec strictSec ((sectionE r (j.map a₀)).mp hit)
  exact ⟨s,same,(zhu_cert_section_rank Z cf maps frame fs ws tree tr yf).mpr cert⟩

#print axioms zhu_global_rank_forward
end UltimateL.RouteCol
