import ColumnZhuBadLocalTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 4500000

include Z ZE in
noncomputable def zhu_bad_rank_pack_image {w Λ P Q C NP one full F T:M.Domain}
    (hw:M.IsOmega w)(p:ZhuBadRankPack Z w Λ P Q C NP one full F T):
    ZhuBadRankPack ZE (j.map w) (j.map Λ) (j.map P) (j.map Q) (j.map C) (j.map NP) (j.map one)
      (j.map full) (j.map F) (j.map T) :=
  ⟨j.map p.cr,j.map p.cd,j.map p.P0,j.map p.G,j.map p.H,j.map p.A,j.map p.Y,
    j.map p.lmap,j.map p.rmap,j.map p.fmap,j.map p.gmap,j.map p.mmap,
    j.map p.W,j.map p.B,j.map p.α,j.map p.k,
    zhu_global_cert_frame_image Z ZE j p.certFrame,zhu_bad_letter_frame_image Z ZE j p.badFrame,
    image_fseq_l Z ZE j.map j.inj j.full hw (image_omega_kp_l j.map j.inj j.full Z KE hw) p.words,
    image_tree_l j.map j.inj j.full p.tree,
    zhu_bad_tree_read_image Z ZE j p.certFrame p.badFrame p.words p.read,
    zhu_tree_rank_full_image Z ZE j p.rank⟩

#print axioms zhu_bad_rank_pack_image
end UltimateL.RouteCol
