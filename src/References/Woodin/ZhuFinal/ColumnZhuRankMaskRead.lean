import ColumnZhuRankMaskForward
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem zhu_rank_mask_projection {w Λ P Q β A Y drop hmap dmap NP one o F W T U r:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (hw:M.IsOmega w)(np:Npair_d J w NP)(ord:M.IsOrdinal β)(oβ:M.mem o β)
    (fs:Fseq_space_d J w Q F)(ws:Fseq_space_d J w Y W)
    (ur:∀v,M.mem v U↔M.mem v W∧ZhuMaskNode Z NP one drop hmap dmap T v):
    Tp_projection_d J w w Y W U r↔
      ∃a,M.MemberSubset a β∧ZhuCertRank Z w NP one Q F T dmap r a:=by
  constructor
  · rintro ⟨b,bf,bt,rp⟩
    obtain ⟨q,d,h,qf,df,hf,qt,bq,qd,bh,guard⟩:=
      zhu_rank_mask_branch_forward Z frame hw np fs ws ur bf bt
    obtain ⟨a,sub,rank⟩:=zhu_guard_actual_rank Z np df hf ord guard
    have qp: M.IsLeftFunctionProjection J r q w w:=
      (avg_sync_left_iff Z frame.dropFn bf bq (fun v p vp=>zhu_rank_mask_drop_keep Z frame vp)).mp rp
    exact ⟨a,sub,d,⟨q,qf,qt,qp,df,qd⟩,rank⟩
  · rintro ⟨a,sub,d,cert,rank⟩
    obtain ⟨q,qf,qt,qp,df,qd⟩:=cert
    obtain ⟨h,hf,guard⟩:=zhu_diagram_rank_guard Z np df rank sub oβ
    obtain ⟨b,bf,bq,bh⟩:=zhu_rank_track_join Z frame qf hf
    have rp: M.IsLeftFunctionProjection J r b w w:=
      (avg_sync_left_iff Z frame.dropFn bf bq (fun v p vp=>zhu_rank_mask_drop_keep Z frame vp)).mpr qp
    exact ⟨b,bf,zhu_rank_mask_branch_back Z frame fs ws ur bf qt bq qd bh guard,rp⟩

#print axioms zhu_rank_mask_projection
end UltimateL.RouteCol
