import ColumnZhuActualBadPack
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem zhu_bad_pack_equal {w Λ P Q C cr cd NP one F T:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (p:ZhuBadRankPack Z w Λ P Q C NP one one F T)
    (hw:M.IsOmega w)(np:Npair_d J w NP)(fs:Fseq_space_d J w C F):
    ∀y r s a,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→
      ZhuGlobalCertRank Z w NP one C F T cr cd y s a→r=s:=by
  obtain ⟨ce,de⟩:=zhu_global_cert_maps_unique Z cf p.certFrame
  intro y r s a left right
  exact zhu_bad_tree_excludes_equal Z p.certFrame p.badFrame hw np fs p.words p.read
    (fun v vf=>Cg_rank_d.no_branch_l Z hw p.words p.tree p.rank vf)
    (ce▸de▸left) (ce▸de▸right)

include Z in
theorem zhu_bad_pack_strict {w Λ P Q C cr cd NP one z F T:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (p:ZhuBadRankPack Z w Λ P Q C NP one z F T)
    (hw:M.IsOmega w)(np:Npair_d J w NP)(fs:Fseq_space_d J w C F)(zw:M.mem z w)(ne:z≠one):
    ∀y r a b,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→
      ZhuGlobalCertRank Z w NP one C F T cr cd y r b→a=b:=by
  obtain ⟨ce,de⟩:=zhu_global_cert_maps_unique Z cf p.certFrame
  intro y r a b left right
  exact zhu_bad_tree_excludes_strict Z p.certFrame p.badFrame np zw ne fs p.words p.read
    (fun v vf=>Cg_rank_d.no_branch_l Z hw p.words p.tree p.rank vf)
    (ce▸de▸left) (ce▸de▸right)

#print axioms zhu_bad_pack_equal
#print axioms zhu_bad_pack_strict
end UltimateL.RouteCol
