import ColumnZhuRankTrackMaps
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

set_predicate ZhuMaskNode / zhuMaskNode_m (NP one drop hmap dmap T v) in M using Z,J,Z.1 :=
  ⟪∃q∈T,∃d h,Fseq_recode_d(drop,v,q)∧Fseq_recode_d(dmap,q,d)∧
    Fseq_recode_d(hmap,v,h)∧ZhuDiagramGuard(NP,one,d,h)⟫

include Z in
theorem zhu_rank_mask_tree {w Λ P Q β A Y drop hmap dmap NP one F W T:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (fs:Fseq_space_d J w Q F)(ws:Fseq_space_d J w Y W)(tree:Tree_d F T):
    ∃U,Tree_d W U∧∀v,M.mem v U↔M.mem v W∧ZhuMaskNode Z NP one drop hmap dmap T v:=by
  obtainₛ U,ur:=⟪v∈W | ZhuMaskNode(NP,one,drop,hmap,dmap,T,v)⟫ using J
  refine ⟨U,⟨fun v vu=>((ur v).mp vu).1,?_⟩,ur⟩
  intro v vu p pw pv
  obtain ⟨vw,q,qt,d,h,vq,qd,vh,guard⟩:=(ur v).mp vu
  obtain ⟨n,nw,pf⟩:=(ws p).mp pw
  obtain ⟨q',qf',pq'⟩:=ZF.fseq_compose_l J Z frame.dropFn pf
  obtain ⟨d',df',qd'⟩:=ZF.fseq_compose_l J Z frame.diagFn qf'
  obtain ⟨h',hf',ph'⟩:=ZF.fseq_compose_l J Z frame.rankFn pf
  have subq:=pq'.mono_l J vq pv
  have subd:=qd'.mono_l J qd subq
  have subh:=ph'.mono_l J vh pv
  exact (ur p).mpr ⟨pw,q',tree.2 q qt q' ((fs q').mpr ⟨n,nw,qf'⟩) subq,d',h',pq',qd',ph',
    zhu_diagram_guard_down Z subd subh guard⟩

include Z in
theorem zhu_rank_mask_branch_back {w Λ P Q β A Y drop hmap dmap NP one F W T U b q d h:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (fs:Fseq_space_d J w Q F)(ws:Fseq_space_d J w Y W)
    (ur:∀v,M.mem v U↔M.mem v W∧ZhuMaskNode Z NP one drop hmap dmap T v)
    (_bf:M.IsSetFunctionFromTo J b w Y)(qt:Branch_d F T q)
    (bq:Fseq_recode_d J drop b q)(qd:Fseq_recode_d J dmap q d)
    (bh:Fseq_recode_d J hmap b h)(guard:ZhuDiagramGuard Z NP one d h):
    Branch_d W U b:=by
  intro v vw vb
  obtain ⟨n,nw,vf⟩:=(ws v).mp vw
  obtain ⟨p,pf,vp⟩:=ZF.fseq_compose_l J Z frame.dropFn vf
  obtain ⟨d',df',pd⟩:=ZF.fseq_compose_l J Z frame.diagFn pf
  obtain ⟨h',hf',vh⟩:=ZF.fseq_compose_l J Z frame.rankFn vf
  have subq:=vp.mono_l J bq vb
  have subd:=pd.mono_l J qd subq
  have subh:=vh.mono_l J bh vb
  exact (ur v).mpr ⟨vw,p,qt p ((fs p).mpr ⟨n,nw,pf⟩) subq,d',h',vp,pd,vh,
    zhu_diagram_guard_down Z subd subh guard⟩

include Z in
theorem zhu_rank_mask_drop_keep {w Λ P Q β A Y drop hmap dmap v q:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (vq:Rd_entry_d v q drop):
    ∃a k p,KPair_d M v a k∧KPair_d M q a p:=by
  obtain ⟨_,a,p,k,h,vk,kh,qp⟩:=(frame.dropRead v q).mp vq
  exact ⟨a,k,p,vk,qp⟩

#print axioms zhu_rank_mask_tree
#print axioms zhu_rank_mask_branch_back
#print axioms zhu_rank_mask_drop_keep
end UltimateL.RouteCol
